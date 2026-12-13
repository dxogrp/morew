/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

meta import Mathlib.Tactic.NormNum
public meta import Morew.Elab.DCP.Evidence.Normalization
public meta import Morew.Elab.RealOrder

/-! Recognize and normalize real comparisons and collect terms for DCP evidence search. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Comparison

open Lean Lean.Meta Qq

/-- The four sign conditions used in real evidence search. -/
inductive Sign where
  /-- Greater than or equal to zero. -/
  | nonneg
  /-- Less than or equal to zero. -/
  | nonpos
  /-- Strictly greater than zero. -/
  | positive
  /-- Strictly less than zero. -/
  | negative
  deriving BEq

/-- A strict or non-strict comparison between two real expressions. -/
structure OrderGoal where
  /-- Left endpoint of the comparison. -/
  left : Expr
  /-- Right endpoint of the comparison. -/
  right : Expr
  /-- Whether the order is strict. -/
  strict : Bool

/-- Build the proposition using canonical real order. -/
def OrderGoal.expr (goal : OrderGoal) : Expr :=
  let left : Q(ℝ) := goal.left
  let right : Q(ℝ) := goal.right
  if goal.strict then RealOrder.lt left right else RealOrder.le left right

/-- Read the endpoints of a canonical real inequality. -/
def OrderGoal.ofComparison? (comparison : Expr) : Option OrderGoal := do
  let strict := comparison.isAppOfArity ``LT.lt 4
  guard (strict || comparison.isAppOfArity ``LE.le 4)
  let args := comparison.getAppArgs
  guard (args[0]!.isConstOf ``Real)
  return ⟨args[2]!, args[3]!, strict⟩

/-- Compose adjoining inequalities with the requested strictness. -/
def OrderGoal.transProof (left right : OrderGoal) (first second : Expr) (strict : Bool) :
    MetaM (Option Expr) := do
  if strict then
    let rule ← match left.strict, right.strict with
      | true, true => pure ``lt_trans
      | true, false => pure ``lt_of_lt_of_le
      | false, true => pure ``lt_of_le_of_lt
      | false, false => return none
    return some (← mkAppM rule #[first, second])
  let first ← if left.strict then mkAppM ``le_of_lt #[first] else pure first
  let second ← if right.strict then mkAppM ``le_of_lt #[second] else pure second
  return some (← mkAppM ``le_trans #[first, second])

/-- Replace the selected endpoint while retaining the comparison's strictness. -/
def OrderGoal.replace (goal : OrderGoal) (left : Bool) (value : Expr) : OrderGoal :=
  if left then { goal with left := value } else { goal with right := value }

/-- Express a sign condition as a comparison with zero. -/
def OrderGoal.ofSign (sign : Sign) (value : Expr) : OrderGoal :=
  let zero : Q(ℝ) := q(0)
  match sign with
  | .nonneg => ⟨zero, value, false⟩
  | .nonpos => ⟨value, zero, false⟩
  | .positive => ⟨zero, value, true⟩
  | .negative => ⟨value, zero, true⟩

/-- Build the proposition for a real sign condition. -/
def signGoal (sign : Sign) (value : Expr) : Expr :=
  (OrderGoal.ofSign sign value).expr

/-- Express the sign of a shifted term as a bound on the term. -/
def OrderGoal.ofShiftedSign (sign : Sign) (term offset : Q(ℝ)) : OrderGoal :=
  (OrderGoal.ofSign sign term).replace (sign == .nonneg || sign == .positive) q(-$offset)

/-- Convert a bound on the term into the sign of its sum with the offset. -/
def Sign.proveShifted (sign : Sign) (term offset : Expr) (offsetLeft : Bool) (proof : Expr) :
    MetaM Expr := do
  let (rule, a, b) := match sign, offsetLeft with
    | .nonneg, false => (``neg_le_iff_add_nonneg, offset, term)
    | .nonneg, true => (``neg_le_iff_add_nonneg', offset, term)
    | .positive, false => (``neg_lt_iff_pos_add, offset, term)
    | .positive, true => (``neg_lt_iff_pos_add', offset, term)
    | .nonpos, false => (``le_neg_iff_add_nonpos_right, term, offset)
    | .nonpos, true => (``le_neg_iff_add_nonpos_left, term, offset)
    | .negative, false => (``lt_neg_iff_add_neg, term, offset)
    | .negative, true => (``lt_neg_iff_add_neg', term, offset)
  let relation ← mkAppOptM rule #[some q(ℝ), none, none, none, some a, some b]
  mkAppM ``Iff.mp #[relation, proof]

/-- Recognize a canonical real comparison with a zero endpoint. -/
def signView? (goal : Expr) : MetaM (Option (Sign × Expr)) := do
  let args := goal.getAppArgs
  let strict := goal.isAppOfArity ``LT.lt 4
  unless strict || goal.isAppOfArity ``LE.le 4 do return none
  unless ← isDefEq args[0]! q(ℝ) do return none
  -- Follow named constants, but avoid unfolding real arithmetic to test for
  -- zero. That can expand a shared operand before the sign rules inspect it.
  let isZero (e : Expr) := do
    let e ← whnfHeadPred e fun t => pure t.isConst
    withReducibleAndInstances (isDefEq e q((0 : ℝ)))
  if ← isZero args[2]! then
    let sign := if strict then Sign.positive else Sign.nonneg
    if ← isDefEq goal (signGoal sign args[3]!) then return some (sign, args[3]!)
  if ← isZero args[3]! then
    let sign := if strict then Sign.negative else Sign.nonpos
    if ← isDefEq goal (signGoal sign args[2]!) then return some (sign, args[2]!)
  return none

/-- Recognize real equality or canonical real order, orienting inequalities as `≤` or `<`. -/
def realComparison? (proposition : Expr) : MetaM (Option Expr) := do
  let proposition ← Expr.reduceStructure proposition
  let comparisonHead (expression : Expr) : Bool :=
    #[``Eq, ``GT.gt, ``GE.ge, ``LT.lt, ``LE.le].any expression.isAppOf
  -- Preserve the order operation and its instance when exposing a proposition alias.
  let proposition ← if comparisonHead proposition then pure proposition
    else withReducible <| whnfHeadPred proposition fun expression => pure (!comparisonHead expression)
  let args := proposition.getAppArgs
  if proposition.isAppOfArity ``Eq 3 then
    unless ← isDefEq args[0]! q(ℝ) do return none
    return some proposition
  let greater := proposition.isAppOfArity ``GT.gt 4
  let greaterEqual := proposition.isAppOfArity ``GE.ge 4
  let strict := greater || proposition.isAppOfArity ``LT.lt 4
  unless strict || greaterEqual || proposition.isAppOfArity ``LE.le 4 do return none
  unless ← isDefEq args[0]! q(ℝ) do return none
  let reversed := greater || greaterEqual
  let left : Q(ℝ) := args[if reversed then 3 else 2]!
  let right : Q(ℝ) := args[if reversed then 2 else 3]!
  let expected := if strict then RealOrder.lt left right else RealOrder.le left right
  unless ← isDefEq proposition expected do return none
  return some expected

-- Visit a shared arithmetic expression once, without entering types or instances.
private def anyArithmetic (term : Expr) (operation leaf : Expr → Bool) : Bool := Id.run do
  let mut pending := [term]
  let mut seen : ExprSet := {}
  while let value :: rest := pending do
    pending := rest
    if seen.contains value then continue
    seen := seen.insert value
    if isNumeralCast value then
      if operation value then return true
      pending := value.appArg! :: pending
    else if let some (_, operands) := arithmeticApplication? value then
      if operation value then return true
      pending := operands.toList ++ pending
    else if leaf value then return true
  return false

private def needsArithmeticNormalization (term : Expr) : Bool :=
  anyArithmetic term (fun e => e.isAppOf ``HSMul.hSMul || isNumeralCast e) (fun _ => false)

-- Numeral and scalar-action rewrites can introduce definitionally equal
-- instances through class projections. Restore ordinary real syntax for keys.
private def arithmeticMethods : Simp.Methods where
  pre := fun term => do
    if isNumeralCast term then
      if let .done result ← Mathlib.Meta.NormNum.tryNormNum (e := term) then
        if result.expr != term then return .visit result
      return .done { expr := term }
    if term.isAppOfArity ``OfNat.ofNat 3 && term.getAppArgs[0]!.isConstOf ``Real then
      if let some n := term.getAppArgs[1]!.rawNatLit? then
        let literal ← withLCtx (← getLCtx) #[] (mkNumeral q(ℝ) n)
        if ← withReducibleAndInstances (isDefEq term literal) then return .done { expr := literal }
    if (arithmeticApplication? term).isSome then return .continue
    return .done { expr := term }
  post := fun term => do
    if term.isAppOfArity ``HSMul.hSMul 6 then return ← Simp.postDefault #[] term
    if term.isAppOfArity ``Neg.neg 3 then
      let a : Q(ℝ) := term.appArg!
      if (← withReducibleAndInstances (Expr.operationPrefixMismatch? term q(-$a) 1)).isNone then
        return .done { expr := q(-$a) }
    if term.isAppOfArity ``HMul.hMul 6 || term.isAppOfArity ``HDiv.hDiv 6 then
      let a : Q(ℝ) := term.appFn!.appArg!
      let b : Q(ℝ) := term.appArg!
      let value := if term.isAppOf ``HMul.hMul then q($a * $b) else q($a / $b)
      if (← withReducibleAndInstances (Expr.operationPrefixMismatch? term value 2)).isNone then
        return .done { expr := value }
    return .done { expr := term }

/-- Normalize standard scalar actions and closed numeral casts for arithmetic,
transporting the comparison proofs with the resulting equalities. -/
def normalizeArithmeticComparisons (goal : Expr) (facts : Array Expr) :
    MetaM (Simp.Result × Array Expr) := do
  let types ← facts.mapM inferType
  unless needsArithmeticNormalization goal || types.any needsArithmeticNormalization do
    return ({ expr := goal }, facts)
  let theorems ← ({} : SimpTheorems).addConst ``smul_eq_mul
  let theorems ← theorems.addConst ``nsmul_eq_mul
  let context ← Simp.mkContext (config := { zeta := false }) (simpTheorems := #[theorems])
  let normalize (term : Expr) : MetaM Simp.Result := do
    unless needsArithmeticNormalization term do return { expr := term }
    return (← Simp.main term context (methods := arithmeticMethods)).1
  let goal ← normalize goal
  let facts ← (facts.zip types).mapM fun (fact, type) => do
    let result ← normalize type
    if result.proof?.isSome then return ← result.mkEqMP fact
    if result.expr == type then return fact
    mkAppOptM ``id #[some result.expr, some fact]
  return (goal, facts)

/-- Read the two operands of a recognized comparison. -/
def comparisonEndpoints (comparison : Expr) : Array Expr :=
  let args := comparison.getAppArgs
  #[args[args.size - 2]!, args[args.size - 1]!]

-- A named constant or a fixed application can connect two comparisons.
-- Numerals and casts of numerals must not connect unrelated bounds.
private def hasClosedAnchor (term : Expr) : Bool :=
  anyArithmetic term (fun _ => false) fun e =>
    e.isConst || e.isProj || (e.isApp && !e.isAppOfArity ``OfNat.ofNat 3)

/-- A comparison can supply a typed match through a local value or a
named closed term, including an application at a fixed index. -/
def hasComparisonAnchor (term : Expr) : Bool :=
  term.hasFVar || term.hasMVar || hasClosedAnchor term

/-- Extract terms that link comparisons. Keep nonlinear products, variable
denominators and applications intact, including those at fixed indices. -/
def connectedTerms (comparison : Expr) : MetaM (Array Expr) := do
  let varies := fun (term : Expr) => term.hasFVar || term.hasMVar
  let mut pending := (comparisonEndpoints comparison).toList
  let mut visited : ExprSet := {}
  let mut terms := #[]
  while let value :: rest := pending do
    pending := rest
    if visited.contains value then continue
    visited := visited.insert value
    Core.checkSystem "DCP comparison terms"
    if let some (head, operands) := arithmeticApplication? value then
      let keepTerm := match head with
        | ``HMul.hMul | ``HSMul.hSMul => operands.all varies
        | ``HDiv.hDiv => varies operands[1]!
        | _ => false
      unless keepTerm do
        pending := operands.toList ++ pending
        continue
    let term ← Expr.reduceStructure value (preserveLets := true)
    if varies value || hasClosedAnchor term then
      terms := terms.push term
  return terms

/-- Collect typed endpoints and terms for matching scoped comparison templates. -/
def comparisonTargets (comparisons : Array Expr) : MetaM (Array Expr) := do
  let mut seen : ExprSet := {}
  let mut targets := #[]
  for comparison in comparisons do
    let endpoints := (comparisonEndpoints comparison).filter hasComparisonAnchor
    for term in endpoints ++ (← connectedTerms comparison) do
      unless seen.contains term do
        seen := seen.insert term
        targets := targets.push term
  return targets

end Morew.Elab.DCP.Evidence.Comparison
