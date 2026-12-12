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
  | atom (key original : Expr)
  | literal (value : Rat)
  | scale (a : Rat) (arg : Term)
  | add (key : Expr) (left right : Term)

private instance : Nonempty Term := ⟨.literal 0⟩

private def Term.operand : Term → Operand
  | .atom x _ => ⟨x, 1, 0⟩
  | .literal v => ⟨zero, 0, v⟩
  | .scale a x => x.operand.scale a
  | .add key x y =>
    let l := x.operand
    let r := y.operand
    if l.factor == 0 then { r with offset := l.offset + r.offset }
    else if r.factor == 0 then { l with offset := l.offset + r.offset }
    else if l.factor == r.factor then
      -- Keep the common scale outside a sum. In particular, a budget x + y ≤ b
      -- bounds the remaining slack c - x - y without a new comparison search.
      let a : Q(ℝ) := l.key
      let b : Q(ℝ) := r.key
      ⟨q($a + $b), l.factor, l.offset + r.offset⟩
    else ⟨key, 1, 0⟩

private def Term.mul (a : Rat) (x : Term) : Term :=
  if a == 0 then .literal 0 else
    match x with
    | .literal b => .literal (a * b)
    | _ => .scale a x

private def canonical (e expected : Expr) (n : Nat) : MetaM Bool := do
  return (← Expr.operationPrefixMismatch? e expected n).isNone

-- Numeric casts and scalar actions have already been normalized. Check the
-- actual operations before interpreting any arithmetic on the real scalars.
private partial def parse (e : Expr) : MetaM Term := do
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.getAppArgs[1]!.rawNatLit? then
      if ← isDefEq e (← mkNumeral q(ℝ) n) then return .literal n
  let key := comparisonTermKey e
  let some (op, args) := arithmeticApplication? e | return .atom key e
  let a : Q(ℝ) := args[0]!
  if op == ``Neg.neg then
    if ← canonical e q(-$a) 1 then return .mul (-1) (← parse a)
    return .atom key e
  let b : Q(ℝ) := args[1]!
  let expected : Expr ← match op with
    | ``HAdd.hAdd => pure q($a + $b)
    | ``HSub.hSub => pure q($a - $b)
    | ``HMul.hMul => pure q($a * $b)
    | ``HDiv.hDiv => pure q($a / $b)
    | _ => return .atom key e
  unless ← canonical e expected 2 do return .atom key e
  let l ← parse a
  let r ← parse b
  if op == ``HMul.hMul then
    if let .literal k := l then return .mul k r
    if let .literal k := r then return .mul k l
    return .atom key e
  if op == ``HDiv.hDiv then
    if let .literal k := r then
      if k != 0 then return .mul k⁻¹ l
    return .atom key e
  let r := if op == ``HSub.hSub then r.mul (-1) else r
  if let .literal x := l then
    if let .literal y := r then return .literal (x + y)
  return .add key l r

private structure Premise extends OrderGoal where
  proof : Expr

-- Each witness proves that its weighted sum of premise differences is
-- nonnegative, or positive if any summand is strict.
private inductive Witness where
  | empty
  | given (fact : Premise)
  | add (left right : Witness)
  | scale (coefficient : Rat) (arg : Witness)

private structure Bound where
  value : Rat := 0
  strict : Bool := false
  witness : Witness := .empty

private def Bound.mul (b : Bound) (a : Rat) : Bound :=
  if a == 1 then b else { b with value := a * b.value, witness := .scale a b.witness }

private def Bound.plus (a b : Bound) : Bound :=
  let witness := match a.witness, b.witness with
    | .empty, w | w, .empty => w
    | l, r => Witness.add l r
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
    if let .add _ a b := y then
      if let some rel := split? a b true v then g := g.insert rel p
  if let .literal v := y then
    if let .add _ a b := x then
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
    let .add _ u v := term | continue
    let left := u.operand.scale a
    let right := v.operand.scale a
    if left.factor == 0 || right.factor == 0 then continue
    for (part, shift) in #[(left, right), (right, left)] do
      let source := if shift.factor > 0 then g.lower else g.upper
      let some known := source[shift.key]? | continue
      let some path ← pair? g fixed part | continue
      let b := path.plus (known.mul |shift.factor|)
      best := strongest best (some { b with value := b.value + shift.offset })
  return best

-- For lower bounds store `value ≤ term`, for upper bounds `value ≤ -term`.
private def endpoint (g : Graph) (lower : Bool) : Term → MetaM (Option Bound)
  | .literal v => return some { value := if lower then v else -v }
  | .atom key _ => return (if lower then g.lower else g.upper)[key]?
  | .scale k x => do
    let some b ← endpoint g (if k > 0 then lower else !lower) x | return none
    return some (b.mul |k|)
  | .add key x y => do
    let mut best := (if lower then g.lower else g.upper)[key]?
    best := strongest best (← pairWithShift? g x y lower)
    if let some l ← endpoint g lower x then
      if let some r ← endpoint g lower y then best := strongest best (some (l.plus r))
    return best

private def span? (g : Graph) (left right : Term) : MetaM (Option Bound) := do
  let mut best ← pairWithShift? g (left.mul (-1)) right true
  if let some l ← endpoint g false left then
    if let some r ← endpoint g true right then best := strongest best (some (l.plus r))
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

private def Witness.realize : Witness → MetaM Premise
  | .empty => return ⟨⟨zero, zero, false⟩, q(le_refl (0 : ℝ))⟩
  | .given p => return p
  | .add a b => do (← a.realize).plus (← b.realize)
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

private def Term.atoms (terms : Array (Expr × Expr)) : Term → Array (Expr × Expr)
  | .atom key e => if e.isFVar then terms else terms.push (key, e)
  | .literal _ => terms
  | .scale _ x => x.atoms terms
  | .add _ x y => y.atoms (x.atoms terms)

-- Keep the certificate algebra linear. Ring normalization on the original
-- leaves could expand, for example, an unrelated large power of a sum.
private def linearIdentity (lhs rhs : Q(ℝ)) : MetaM Expr := do
  let mut indices : ExprMap Nat := {}
  let mut keys : ExprMap Nat := {}
  let mut values := #[]
  for (key, e) in (← parse rhs).atoms ((← parse lhs).atoms #[]) do
    let index := keys.getD key values.size
    if index == values.size then
      keys := keys.insert key index
      values := values.push e
    indices := indices.insert e index
  let slots := indices
  let original := values
  withLocalDeclsD (values.map fun _ => (`operand, fun _ => pure q(ℝ))) fun vars => do
    let identity := q($lhs = $rhs)
    let target := identity.replace fun e => slots[e]?.map (vars[·]!)
    let eq ← mkFreshExprMVar target
    Mathlib.Tactic.AtomM.run .instances <| Mathlib.Tactic.Ring.proveEq eq.mvarId!
    return mkAppN (← mkLambdaFVars vars (← instantiateMVars eq)) original

private def Bound.proof (bound : Bound) (goal : OrderGoal) : MetaM Expr := do
  let mut p ← bound.witness.realize
  if bound.value > 0 then
    if p.left == goal.left && !p.right.hasFVar && !goal.right.hasFVar then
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

private def realize (bound : Bound) (goal : OrderGoal) : MetaM Expr :=
  State.withInstances `_dcpBounds
    [q(inferInstance : Field ℝ), q(inferInstance : LinearOrder ℝ),
      q(inferInstance : Preorder ℝ), q(inferInstance : PartialOrder ℝ),
      q(inferInstance : IsStrictOrderedRing ℝ), q(inferInstance : LE ℝ),
      q(inferInstance : LT ℝ), q(inferInstance : HAdd ℝ ℝ ℝ),
      q(inferInstance : HSub ℝ ℝ ℝ), q(inferInstance : HMul ℝ ℝ ℝ),
      q(inferInstance : Neg ℝ)] (bound.proof goal)

/-- An exact rational threshold with its real numeral and proof of application. -/
structure Endpoint where
  /-- The threshold. -/
  value : Rat
  /-- Whether the endpoint is excluded. -/
  strict : Bool
  /-- The real expression for the threshold. -/
  literal : Expr
  /-- A proof of the comparison between the literal and the requested expression. -/
  proof : Expr

/-- Get a proven lower or upper endpoint, combining known bounds on summands. -/
def endpoint? (graph : Graph) (term : Expr) (lower : Bool) : MetaM (Option Endpoint) := do
  if term.hasMVar then return none
  let some bound ← endpoint graph lower (← parse term) | return none
  let value := if lower then bound.value else -bound.value
  let literal ← mkRatNumeralQ q(ℝ) value
  let goal : OrderGoal := if lower then ⟨literal, term, bound.strict⟩
    else ⟨term, literal, bound.strict⟩
  return some ⟨value, bound.strict, literal, ← realize { bound with value := 0 } goal⟩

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
