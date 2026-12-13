/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.Evidence.Comparison
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring.Basic
meta import Mathlib.Util.Qq

/-!
# Scalar bounds for DCP

An edge from `x` to `y` records `a * x + b ≤ y` or its strict variant, with
positive rational slope. Propagate bounds from zero in both directions. For
a difference of two unknowns, propagate only translations from its source.
Retain the inequalities and their positive multipliers until a path is used.
-/

public meta section

namespace Morew.Elab.DCP.Evidence.Bounds

open Lean Lean.Meta Qq Comparison

private def zero : Expr := q((0 : ℝ))

-- A normalized operand has the value `factor * key + offset`. Zero is the
-- distinguished vertex for rational constants. Other keys are opaque terms.
private structure Operand where
  key : Expr
  factor : Rat := 1
  offset : Rat := 0

private def Operand.scale (x : Operand) (a : Rat) : Operand :=
  { x with factor := a * x.factor, offset := a * x.offset }

/-- Preserve sums as vertices as well as recording the bounds on their terms. -/
private inductive Term where
  | atom (key : Expr)
  | literal (value : Rat)
  | scale (a : Rat) (arg : Term)
  | add (key : Expr) (operand : Operand) (left right : Term)

private instance : Nonempty Term := ⟨.literal 0⟩

private def Term.operand : Term → Operand
  | .atom x => ⟨x, 1, 0⟩
  | .literal v => ⟨zero, 0, v⟩
  | .scale a x => x.operand.scale a
  | .add _ operand _ _ => operand

-- Compute the operand once when parsing a shared sum.
private def Term.sum (key : Expr) (x y : Term) : Term :=
  let l := x.operand
  let r := y.operand
  let operand : Operand :=
    if l.factor == 0 then { r with offset := l.offset + r.offset }
    else if r.factor == 0 then { l with offset := l.offset + r.offset }
    else if l.factor == r.factor then
      -- Keep the common scale outside a sum. In particular, a budget x + y ≤ b
      -- bounds the remaining slack c - x - y without a new comparison search.
      let a : Q(ℝ) := l.key
      let b : Q(ℝ) := r.key
      ⟨q($a + $b), l.factor, l.offset + r.offset⟩
    else ⟨key, 1, 0⟩
  .add key operand x y

private def Term.mul (a : Rat) (x : Term) : Term :=
  if a == 0 then .literal 0 else
    match x with
    | .literal b => .literal (a * b)
    | _ => .scale a x

private def canonical (e expected : Expr) (n : Nat) : MetaM Bool := do
  return (← Expr.operationPrefixMismatch? e expected n).isNone

-- Numeric casts and scalar actions have already been normalized. Check the
-- actual operations before interpreting any arithmetic on the real scalars.
private partial def parseCached (e : Expr) : MonadCacheT Expr Term MetaM Term :=
  checkCache e fun _ => do
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.getAppArgs[1]!.rawNatLit? then
      if ← isDefEq e (← mkNumeral q(ℝ) n) then return .literal n
  let key := comparisonTermKey e
  let some (op, args) := arithmeticApplication? e | return .atom key
  let a : Q(ℝ) := args[0]!
  if op == ``Neg.neg then
    if ← canonical e q(-$a) 1 then return .mul (-1) (← parseCached a)
    return .atom key
  let b : Q(ℝ) := args[1]!
  let expected : Expr ← match op with
    | ``HAdd.hAdd => pure q($a + $b)
    | ``HSub.hSub => pure q($a - $b)
    | ``HMul.hMul => pure q($a * $b)
    | ``HDiv.hDiv => pure q($a / $b)
    | _ => return .atom key
  unless ← canonical e expected 2 do return .atom key
  let l ← parseCached a
  let r ← parseCached b
  if op == ``HMul.hMul then
    if let .literal k := l then return .mul k r
    if let .literal k := r then return .mul k l
    return .atom key
  if op == ``HDiv.hDiv then
    if let .literal k := r then
      if k != 0 then return .mul k⁻¹ l
    return .atom key
  let r := if op == ``HSub.hSub then r.mul (-1) else r
  if let .literal x := l then
    if let .literal y := r then return .literal (x + y)
  return .sum key l r

-- Endpoints can mention local instances, but arithmetic and generated
-- coefficients always use the standard operations on the reals.
private def parse (e : Expr) : MetaM Term := do
  withLCtx (← getLCtx) #[] (parseCached e).run

private structure Premise extends OrderGoal where
  proof : Expr

-- Each witness proves that its weighted sum of premise differences is
-- nonnegative, or positive if any summand is strict.
private inductive Witness where
  | empty
  | given (fact : Premise)
  | add (left right : Witness) (endpoint? : Option (Expr × Bool))
  | scale (coefficient : Rat) (arg : Witness)

private structure Bound where
  value : Rat := 0
  strict : Bool := false
  witness : Witness := .empty

private def Bound.mul (b : Bound) (a : Rat) : Bound :=
  if a == 1 then b else { b with value := a * b.value, witness := .scale a b.witness }

private def Bound.plus (a b : Bound) (endpoint? : Option (Expr × Bool) := none) : Bound :=
  let witness := match a.witness, b.witness with
    | .empty, w | w, .empty => w
    | l, r => Witness.add l r endpoint?
  ⟨a.value + b.value, a.strict || b.strict, witness⟩

private def Bound.stronger (a b : Bound) : Bool :=
  a.value > b.value || (a.value == b.value && a.strict && !b.strict)

private def strongest (a b : Option Bound) : Option Bound :=
  match a, b with
  | some x, some y => if y.stronger x then some y else some x
  | _, _ => a.or b

-- The destination minus slope times the source is at least the offset.
-- The original comparison difference is `denom` times the residual.
private structure Relation where
  src : Expr
  dst : Expr
  slope : Rat
  offset : Rat
  denom : Rat

private def relation? (x y : Operand) : Option Relation := do
  let a := if x.factor == 0 then y.factor else x.factor
  let b := if y.factor == 0 then x.factor else y.factor
  if a > 0 && b > 0 then
    return ⟨x.key, y.key, a / b, (x.offset - y.offset) / b, b⟩
  guard (a < 0 && b < 0)
  return ⟨y.key, x.key, b / a, (y.offset - x.offset) / a, -a⟩

-- A lower bound on a sum of two terms of opposite sign can also be used
-- as a difference bound on their individual vertices.
private def split? (x y : Term) (lower : Bool) (threshold : Rat := 0) : Option Relation := do
  let a := x.operand.scale (if lower then -1 else 1)
  let b := y.operand.scale (if lower then 1 else -1)
  guard (a.factor != 0 && b.factor != 0)
  relation? { a with offset := a.offset + threshold } b

private structure Edge where
  dst : Expr
  slope : Rat
  bound : Bound

private abbrev Edges := ExprMap (Array Edge)
private abbrev Distances := ExprMap Bound

private structure Network where
  forward : Edges := {}
  backward : Edges := {}

private def Network.insert (g : Network) (rel : Relation) (p : Premise) : Network :=
  if rel.src == rel.dst then g else
  let w := (Bound.mk 0 p.strict (.given p)).mul (1 / rel.denom)
  let bound := { w with value := rel.offset }
  let fwd : Edge := ⟨rel.dst, rel.slope, bound⟩
  -- Apply the same lower-bound algorithm to the negated variables.
  let rev : Edge := ⟨rel.src, 1 / rel.slope, bound.mul (1 / rel.slope)⟩
  ⟨g.forward.insert rel.src ((g.forward.getD rel.src #[]).push fwd),
   g.backward.insert rel.dst ((g.backward.getD rel.dst #[]).push rev)⟩

private def Network.add (g : Network) (x y : Term) (p : Premise) : Network := Id.run do
  let mut g := g
  if let some rel := relation? x.operand y.operand then g := g.insert rel p
  if let .literal v := x then
    if let .add _ _ a b := y then
      if let some rel := split? a b true v then g := g.insert rel p
  if let .literal v := y then
    if let .add _ _ a b := x then
      if let some rel := split? a b false (-v) then g := g.insert rel p
  return g

-- Synchronous relaxation visits only changed vertices. A simple path has
-- at most as many edges as vertices with outgoing edges. Never strengthen
-- the origin by going around a cycle.
private def distances (edges : Edges) (start : Expr) (charge : Nat → MetaM Unit) :
    MetaM Distances := do
  let mut best : Distances := ({} : Distances).insert start {}
  let mut active := #[start]
  for _ in [:edges.size] do
    if active.isEmpty then break
    let previous := best
    let mut next := #[]
    let mut queued : ExprSet := {}
    for key in active do
      let some outgoing := edges[key]? | continue
      charge outgoing.size
      let some path := previous[key]? | continue
      for edge in outgoing do
        if edge.dst == start || (start != zero && edge.slope != 1) then continue
        let candidate := (path.mul edge.slope).plus edge.bound
        if let some old := best[edge.dst]? then
          unless candidate.stronger old do continue
        best := best.insert edge.dst candidate
        if !queued.contains edge.dst then
          next := next.push edge.dst
          queued := queued.insert edge.dst
    active := next
  return best

/-- Fixed graph of real bounds and shared source distances for one evidence context. -/
-- All projections are private, so structureInType cannot inspect their types.
@[nolint structureInType]
structure Graph where
  private edges : Edges
  private lower : Distances
  private upper : Distances
  private cache : IO.Ref (ExprMap Distances)
  private charge : Nat → MetaM Unit

private def eqProofs (x y : Q(ℝ)) (p : Q($x = $y)) : Expr × Expr :=
  (q(Eq.le $p), q(Eq.ge $p))

/-- Index the supplied proofs without opening any additional hypotheses. -/
def build (proofs : Array Expr) (charge : Nat → MetaM Unit := fun _ => pure ()) :
    MetaM Graph := do
  let mut g : Network := {}
  for proof in proofs do
    let type ← inferType proof
    if type.hasMVar then continue
    let some cmp ← realComparison? type | continue
    let proof ← if type == cmp then pure proof else mkAppOptM ``id #[some cmp, some proof]
    let (_, normalized) ← normalizeArithmeticComparisons cmp #[proof]
    let proof := normalized[0]!
    let type ← inferType proof
    let left : Q(ℝ) := type.appFn!.appArg!
    let right : Q(ℝ) := type.appArg!
    let l ← parse left
    let r ← parse right
    if type.isAppOf ``Eq then
      let (le, ge) := eqProofs left right proof
      g := g.add l r ⟨⟨left, right, false⟩, le⟩
      g := g.add r l ⟨⟨right, left, false⟩, ge⟩
    else
      g := g.add l r ⟨⟨left, right, type.isAppOf ``LT.lt⟩, proof⟩
  return ⟨g.forward, ← distances g.forward zero charge, ← distances g.backward zero charge,
    ← IO.mkRef {}, charge⟩

private def lookup (g : Graph) (rel : Relation) : MetaM (Option Bound) := do
  if rel.src == zero then return g.lower[rel.dst]?
  if rel.dst == zero then return g.upper[rel.src]?
  if rel.slope != 1 then
    let mut best := none
    let outgoing := g.edges.getD rel.src #[]
    g.charge outgoing.size
    for edge in outgoing do
      if edge.dst == rel.dst && edge.slope == rel.slope then
        best := strongest best (some edge.bound)
    return best
  let paths ← match (← g.cache.get)[rel.src]? with
    | some found => pure found
    | none => do
      let found ← distances g.edges rel.src g.charge
      g.cache.modify (·.insert rel.src found)
      pure found
  return paths[rel.dst]?

-- Bound a signed sum of two operands by a single graph path.
private def pair? (g : Graph) (x y : Operand) : MetaM (Option Bound) := do
  let some rel := relation? (x.scale (-1)) y | return none
  let some path ← lookup g rel | return none
  let residual := { path with value := path.value - rel.offset }
  return some (residual.mul rel.denom)

-- A sum may be indexed under a common scale and a constant offset.
private def Operand.lowerBound? (x : Operand) (g : Graph) : Option Bound := do
  let source := if x.factor > 0 then g.lower else g.upper
  let bound := (← source[x.key]?).mul |x.factor|
  return { bound with value := bound.value + x.offset }

-- A known endpoint of one summand can supplement a difference bound.
-- For example, y - (x + z) is positive when x ≤ y and z < 0. Only inspect
-- the two immediate summands, without generating new graph edges.
private def pairWithShift? (g : Graph) (lhs rhs : Term) (lower : Bool) :
    MetaM (Option Bound) := do
  let sign : Rat := if lower then 1 else -1
  let x := lhs.operand.scale sign
  let y := rhs.operand.scale sign
  let mut best ← pair? g x y
  if x.factor == 0 || y.factor == 0 then return best
  for (fixed, other) in #[(x, rhs), (y, lhs)] do
    let (a, term) := match other with
      | .scale k term => (sign * k, term)
      | _ => (sign, other)
    let .add _ _ u v := term | continue
    let left := u.operand.scale a
    let right := v.operand.scale a
    if left.factor == 0 || right.factor == 0 then continue
    for (part, shift) in #[(left, right), (right, left)] do
      let some known := shift.lowerBound? g | continue
      let some path ← pair? g fixed part | continue
      best := strongest best (some (path.plus known))
  return best

-- For lower bounds store `value ≤ term`, for upper bounds `value ≤ -term`.
private def endpoint (g : Graph) (lower : Bool) :
    Term → MonadCacheT (Expr × Bool) (Option Bound) MetaM (Option Bound)
  | .literal v => return some { value := if lower then v else -v }
  | .atom key => return (if lower then g.lower else g.upper)[key]?
  | .scale k x => do
    let some b ← endpoint g (if k > 0 then lower else !lower) x | return none
    return some (b.mul |k|)
  | .add key operand x y => checkCache (key, lower) fun _ => do
    let signed := if lower then operand else operand.scale (-1)
    let mut best := signed.lowerBound? g
    best := strongest best (← pairWithShift? g x y lower)
    if let some l ← endpoint g lower x then
      if let some r ← endpoint g lower y then
        best := strongest best (some (l.plus r (some (key, lower))))
    return best

private def span? (g : Graph) (left right : Term) : MetaM (Option Bound) := do
  let mut best ← pairWithShift? g (left.mul (-1)) right true
  if let some l ← (endpoint g false left).run then
    if let some r ← (endpoint g true right).run then best := strongest best (some (l.plus r))
  return best

-- The graph never calls a proof tactic to discover a path. Only materialize
-- the chosen path, using transitivity directly where its endpoints agree.
private def numeric (p : Q(Prop)) : MetaM Expr := do
  if p == q((0 : ℝ) < 1) then return q(zero_lt_one (α := ℝ))
  let ⟨true, h⟩ ← Mathlib.Meta.NormNum.deriveBool p | failure
  return h

private def Premise.plus (a b : Premise) : MetaM Premise := do
  let strict := a.strict || b.strict
  if comparisonTermKey a.right == comparisonTermKey b.left then
    if let some p ← a.transProof b.toOrderGoal a.proof b.proof strict then
      return ⟨⟨a.left, b.right, strict⟩, p⟩
  let rule := match a.strict, b.strict with
    | true, true => ``add_lt_add
    | true, false => ``add_lt_add_of_lt_of_le
    | false, true => ``add_lt_add_of_le_of_lt
    | false, false => ``add_le_add
  let x : Q(ℝ) := a.left
  let y : Q(ℝ) := a.right
  let u : Q(ℝ) := b.left
  let v : Q(ℝ) := b.right
  return ⟨⟨q($x + $u), q($y + $v), strict⟩, ← mkAppM rule #[a.proof, b.proof]⟩

-- An endpoint can occur in several branches. Reuse its proof within this witness.
private def Witness.realize : Witness → MonadCacheT (Expr × Bool) Premise MetaM Premise
  | .empty => return ⟨⟨zero, zero, false⟩, q(le_refl (0 : ℝ))⟩
  | .given p => return p
  | .add a b key? =>
    let combine := do (← a.realize).plus (← b.realize)
    match key? with
    | some key => checkCache key fun _ => combine
    | none => combine
  | .scale k a => do
    let p ← a.realize
    let x : Q(ℝ) := p.left
    let y : Q(ℝ) := p.right
    let c ← mkRatNumeralQ q(ℝ) k
    let positive ← numeric q(0 < $c)
    let proof ← if p.strict then mkAppM ``mul_lt_mul_of_pos_left #[p.proof, positive]
      else mkAppM ``mul_le_mul_of_nonneg_left #[p.proof, ← mkAppM ``le_of_lt #[positive]]
    return ⟨⟨q($c * $x), q($c * $y), p.strict⟩, proof⟩

private def transport (a b x y : Q(ℝ)) (h : Q($b - $a = $y - $x)) (proof : Expr)
    (strict : Bool) : Expr :=
  if strict then
    let hp : Q($a < $b) := proof
    q(sub_pos.mp (lt_of_lt_of_eq (sub_pos.mpr $hp) $h))
  else
    let hp : Q($a ≤ $b) := proof
    q(sub_nonneg.mp (le_of_le_of_eq (sub_nonneg.mpr $hp) $h))

section

open Mathlib.Tactic Mathlib.Tactic.Ring

private def realSemiring := q(inferInstance : CommSemiring ℝ)
private abbrev LinearResult := Common.Result (u := 0) (ExSum realSemiring)
private abbrev CachedResult := Σ e, LinearResult e

private def realRing : Common.Cache realSemiring :=
  { rα := some q(inferInstance : CommRing ℝ)
    dsα := some q(inferInstance : Semifield ℝ)
    czα := some q(inferInstance : CharZero ℝ) }

-- Normalize each distinct node once. Only enter the arithmetic recognized by
-- the parser, so an opaque leaf such as a large power never gets expanded.
private partial def evalLinear (terms : ExprMap Term) (e : Q(ℝ)) :
    MonadCacheT Expr CachedResult AtomM (LinearResult e) := do
  let key : Expr := e
  if let some ⟨_, r⟩ ← MonadCache.findCached? (β := CachedResult) key then
    return ⟨r.expr, r.val, r.proof⟩
  let rc := ringCompute realRing
  let eval := evalLinear terms
  let result : LinearResult e ← do
    if let some (.atom ..) := terms[key]? then return ← Common.evalAtom rc rcℕ e
    have t : Q(ℝ) := e.consumeMData
    have : $e =Q $t := ⟨⟩
    match t with
    | ~q($a + $b) =>
      let ⟨_, va, pa⟩ ← eval a
      let ⟨_, vb, pb⟩ ← eval b
      let ⟨v, w, p⟩ ← Common.evalAdd rc rcℕ va vb
      return ⟨v, w, q(Common.add_congr $pa $pb $p)⟩
    | ~q($a - $b) =>
      let ⟨_, va, pa⟩ ← eval a
      let ⟨_, vb, pb⟩ ← eval b
      let ⟨v, w, p⟩ ← Common.evalSub rc rcℕ q(inferInstance) va vb
      return ⟨v, w, q(Common.sub_congr $pa $pb $p)⟩
    | ~q($a * $b) =>
      let ⟨_, va, pa⟩ ← eval a
      let ⟨_, vb, pb⟩ ← eval b
      let ⟨v, w, p⟩ ← Common.evalMul rc rcℕ va vb
      return ⟨v, w, q(Common.mul_congr $pa $pb $p)⟩
    | ~q($a / $b) =>
      let ⟨_, va, pa⟩ ← eval a
      let ⟨_, vb, pb⟩ ← eval b
      let ⟨v, w, p⟩ ← Common.evalDiv rc rcℕ q(inferInstance) realRing.czα va vb
      return ⟨v, w, q(Common.div_congr $pa $pb $p)⟩
    | ~q(-$a) =>
      let ⟨_, va, pa⟩ ← eval a
      let ⟨v, w, p⟩ ← Common.evalNeg rc q(inferInstance) va
      return ⟨v, w, q(Common.neg_congr $pa $p)⟩
    | _ => return ← rc.derive e
  MonadCache.cache (β := CachedResult) key ⟨e, result⟩
  return result

private def linearIdentity (lhs rhs : Q(ℝ)) : MetaM Expr := do
  let terms ← MonadCacheT.run do
    let _ ← parseCached lhs
    let _ ← parseCached rhs
    MonadHashMapCacheAdapter.getCache
  AtomM.run .instances <| MonadCacheT.run do
    let ⟨a, va, pa⟩ ← evalLinear terms lhs
    let ⟨b, vb, pb⟩ ← evalLinear terms rhs
    unless va.eq rcℕ (ringCompute realRing) vb do failure
    have : $a =Q $b := ⟨⟩
    return q(Ring.of_eq $pa $pb)

end

private def Bound.proof (bound : Bound) (goal : OrderGoal) : MetaM Expr := do
  let mut p ← bound.witness.realize.run
  if bound.value > 0 then
    -- Restrict direct numerical transitivity to numerals. Evaluating a shared
    -- arithmetic expression with norm_num can repeat its subexpressions.
    if p.left == goal.left && p.right.isAppOf ``OfNat.ofNat && goal.right.isAppOf ``OfNat.ofNat then
      if let .literal _ ← parse p.right then
        if let .literal _ ← parse goal.right then
          let suffix : OrderGoal := ⟨p.right, goal.right, true⟩
          if let some h ← p.transProof suffix p.proof (← numeric suffix.expr) goal.strict then
            return h
    let slack ← mkRatNumeralQ q(ℝ) bound.value
    p ← (Premise.mk ⟨zero, slack, true⟩ (← numeric q(0 < $slack))).plus p
  let proof ← if p.strict && !goal.strict then mkAppM ``le_of_lt #[p.proof] else pure p.proof
  if comparisonTermKey p.left == comparisonTermKey goal.left &&
      comparisonTermKey p.right == comparisonTermKey goal.right then return proof
  -- The only ring identity to verify is the telescoping sum plus rational slack.
  let a : Q(ℝ) := p.left
  let b : Q(ℝ) := p.right
  let x : Q(ℝ) := goal.left
  let y : Q(ℝ) := goal.right
  let eq ← linearIdentity q($b - $a) q($y - $x)
  return transport a b x y eq proof goal.strict

private def realize (bound : Bound) (goal : OrderGoal) : MetaM Expr := do
  withLCtx (← getLCtx) #[] <| State.withInstances `_dcpBounds
    [q(inferInstance : Field ℝ), q(inferInstance : LinearOrder ℝ),
      q(inferInstance : Preorder ℝ), q(inferInstance : PartialOrder ℝ),
      q(inferInstance : IsStrictOrderedRing ℝ), q(inferInstance : LE ℝ),
      q(inferInstance : LT ℝ), q(inferInstance : HAdd ℝ ℝ ℝ),
      q(inferInstance : HSub ℝ ℝ ℝ), q(inferInstance : HMul ℝ ℝ ℝ),
      q(inferInstance : Neg ℝ)] (bound.proof goal)

private def proveOrder? (graph : Graph) (goal : OrderGoal) : MetaM (Option Expr) := do
  let some bound ← span? graph (← parse goal.left) (← parse goal.right) | return none
  if bound.value < 0 || (bound.value == 0 && goal.strict && !bound.strict) then return none
  return some (← realize bound goal)

private def antisymm (a b : Q(ℝ)) (le : Q($a ≤ $b)) (ge : Q($b ≤ $a)) : Expr :=
  q(le_antisymm $le $ge)

/-- Prove a canonical real comparison using only the supplied graph and arithmetic. -/
def prove? (graph : Graph) (goal : Expr) : MetaM (Option Expr) := do
  if goal.hasMVar then return none
  let some cmp ← realComparison? goal | return none
  let (result, _) ← normalizeArithmeticComparisons cmp #[]
  let proof ← if let some order := OrderGoal.ofComparison? result.expr then do
      let some proof ← proveOrder? graph order | return none
      pure proof
    else do
      let left := result.expr.appFn!.appArg!
      let right := result.expr.appArg!
      let some le ← proveOrder? graph ⟨left, right, false⟩ | return none
      let some ge ← proveOrder? graph ⟨right, left, false⟩ | return none
      pure (antisymm left right le ge)
  return some (← result.mkEqMPR proof)

end Morew.Elab.DCP.Evidence.Bounds
