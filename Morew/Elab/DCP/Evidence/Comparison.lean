/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.NormNum
public meta import Morew.Elab.Expr
public meta import Morew.Elab.RealOrder

/-! Recognition and normalization of real comparisons for DCP evidence search. -/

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

/-- Select the left endpoint when `left` is true and the right endpoint otherwise. -/
def OrderGoal.endpoint (goal : OrderGoal) (left : Bool) : Expr :=
  if left then goal.left else goal.right

/-- Replace the selected endpoint while retaining the comparison's strictness. -/
def OrderGoal.replace (goal : OrderGoal) (left : Bool) (value : Expr) : OrderGoal :=
  if left then { goal with left := value } else { goal with right := value }

/-- Cancel a positive real factor on the bounded term of an inequality.
`lower` selects which endpoint supplies the threshold. `factorLeft` selects
the position of the factor in the product. -/
def OrderGoal.cancelPositiveFactor (bound : OrderGoal) (proof term factor positive : Expr)
    (lower factorLeft : Bool) : MetaM (OrderGoal × Expr) := do
  let rule := match lower, bound.strict, factorLeft with
    | true, true, true => ``div_lt_iff₀'
    | true, true, false => ``div_lt_iff₀
    | true, false, true => ``div_le_iff₀'
    | true, false, false => ``div_le_iff₀
    | false, true, true => ``lt_div_iff₀'
    | false, true, false => ``lt_div_iff₀
    | false, false, true => ``le_div_iff₀'
    | false, false, false => ``le_div_iff₀
  let threshold : Q(ℝ) := bound.endpoint lower
  let factor : Q(ℝ) := factor
  let relation ← mkAppOptM rule #[some q(ℝ), none, none, none,
    some term, some threshold, some factor, some positive]
  let proof ← mkAppM ``Iff.mpr #[relation, proof]
  let bound := (bound.replace lower q($threshold / $factor)).replace (!lower) term
  return (bound, proof)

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

/-- Recognize a canonical real comparison with an endpoint definitionally equal to zero. -/
def signView? (goal : Expr) : MetaM (Option (Sign × Expr)) := do
  let args := goal.getAppArgs
  let strict := goal.isAppOfArity ``LT.lt 4
  unless strict || goal.isAppOfArity ``LE.le 4 do return none
  unless ← isDefEq args[0]! q(ℝ) do return none
  if ← isDefEq args[2]! q((0 : ℝ)) then
    let sign := if strict then Sign.positive else Sign.nonneg
    if ← isDefEq goal (signGoal sign args[3]!) then return some (sign, args[3]!)
  if ← isDefEq args[3]! q((0 : ℝ)) then
    let sign := if strict then Sign.negative else Sign.nonpos
    if ← isDefEq goal (signGoal sign args[2]!) then return some (sign, args[2]!)
  return none

/-- Expose the vector lookup wrapped by matrix literal notation. -/
def matrixOfLookup? (value : Expr) : Option Expr := do
  guard (value.isAppOf ``DFunLike.coe)
  let args := value.getAppArgs
  guard (args.size ≥ 7 && args[4]!.isAppOfArity ``Matrix.of 3)
  return mkAppN args[5]! (args.extract 6 args.size)

/-- Reduce a literal coordinate of an explicitly constructed vector, preserving
named mathematical operations in the selected coordinate. Symbolic indices and
arbitrary vector functions remain unchanged. -/
partial def reduceCoordinates [Monad m] [MonadLiftT MetaM m]
    (expression : Expr) (charge : m Bool := pure true) : m Expr := do
  let expression ← Expr.reduceStructure expression (preserveLets := true)
  if expression.isAppOfArity ``Matrix.vecCons 5 then
    unless ← charge do return expression
    if let some coordinate ← Expr.literalVectorCoordinate? expression then
      return ← reduceCoordinates coordinate charge
  return expression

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

-- Check the result type before unfolding an index, without reducing unrelated
-- applications in a comparison endpoint.
private def finiteResultType? (env : Environment) (term : Expr) : Option Expr := do
  let type ← if term.isAppOfArity ``OfNat.ofNat 3 then
      some term.getAppArgs[0]!
    else do
      let name ← term.getAppFn.constName?
      let info ← env.find? name
      guard (term.getAppNumArgs == info.type.getNumHeadForalls)
      pure info.type.getForallBody
  if type.isAppOfArity ``Fin 1 then return type
  let name ← type.getAppFn.constName?
  guard (getReducibilityStatusCore env name == .reducible)
  return type

-- Keep the bound proof from the reduced constructor. A reconstructed index with
-- the same type as its source is definitionally equal to that source.
private def reduceFiniteIndex (term : Expr) : MetaM TransformStep := do
  let index ← withTransparency .default (whnf term)
  unless index.isAppOfArity ``Fin.mk 3 do return .continue
  let args := index.getAppArgs
  let value ← withTransparency .default (whnf args[1]!)
  let reduced ← withTransparency .default (Meta.reduce value)
  -- The original bound must still apply after reducing a symbolic computation.
  let value ← if value == reduced then pure value else
    withTransparency .default do
      if ← withoutModifyingState (isDefEq value reduced) then pure reduced else pure value
  if let .proj ``Fin 0 source := value then
    let sourceType ← inferType source
    let indexType := mkApp (mkConst ``Fin) args[0]!
    if sourceType == indexType then return .visit source
    unless sourceType.hasMVar || indexType.hasMVar do
      if ← withReducible (isDefEq sourceType indexType) then
        return .visit source
  return .done (mkApp3 (mkConst ``Fin.mk) args[0]! value args[2]!)

/-- Key a comparison term by the dimension and value of its explicit finite
indices. The key is used for discovery, while the actual terms retain their proofs. -/
def comparisonTermKey (term : Expr) : Expr :=
  term.replace fun index =>
    if index.isAppOfArity ``Fin.mk 3 then some index.appFn! else none

/-- Normalize fixed coordinates and finite indices in comparison endpoints,
including within arithmetic operands. -/
def reduceLinearCoordinates [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (expression : Expr) (charge : m Bool) : m Expr := do
  let expression ← reduceCoordinates expression charge
  let hasVector := (expression.find? (·.isConstOf ``Matrix.vecCons)).isSome
  let env ← (getEnv : MetaM Environment)
  unless hasVector || (expression.find? fun term => (finiteResultType? env term).isSome).isSome do
    return expression
  let (result, _) ← transformWithCache expression {} (skipInstances := true) (pre := fun term => do
    let finiteType? := finiteResultType? env term
    if hasVector || finiteType?.isSome then
      unless ← charge do return .done term
    if let some type := finiteType? then
      if type.isAppOfArity ``Fin 1 then return ← reduceFiniteIndex term
      let actualType ← withReducible (whnf (← inferType term))
      if actualType.isAppOfArity ``Fin 1 then return ← reduceFiniteIndex term
    if term.isAppOf ``Matrix.vecCons then
      let args := term.getAppArgs
      if args.size ≥ 5 then
        let coordinate := mkAppN term.getAppFn (args.extract 0 5)
        let reduced ← reduceCoordinates coordinate charge
        if reduced != coordinate then
          return .visit (← Expr.reduceStructure (mkAppN reduced (args.extract 5 args.size)))
    return .continue)
  return result

/-- Inspect the head and operands of a comparison or elementary arithmetic
application without entering its types or instances. -/
def arithmeticApplication? (term : Expr) : Option (Name × Array Expr) := do
  let head ← term.getAppFn.constName?
  let arity ← match head with
    | ``Eq | ``Neg.neg => some 3
    | ``LE.le | ``LT.lt => some 4
    | ``HAdd.hAdd | ``HSub.hSub | ``HMul.hMul | ``HSMul.hSMul | ``HDiv.hDiv => some 6
    | _ => none
  let args := term.getAppArgs
  guard (args.size == arity)
  let count := if head == ``Neg.neg then 1 else 2
  return (head, args.extract (arity - count) arity)

/-- Recognize scalar casts with a closed argument. -/
def isNumeralCast (term : Expr) : Bool :=
  if term.getAppNumArgs != 3 then false else
    let head := term.getAppFn
    let value := term.appArg!
    (head.isConstOf ``Nat.cast || head.isConstOf ``Int.cast || head.isConstOf ``Rat.cast ||
      head.isConstOf ``NatCast.natCast || head.isConstOf ``IntCast.intCast ||
      head.isConstOf ``RatCast.ratCast) &&
      !(value.hasFVar || value.hasMVar || value.hasLooseBVars)

private def scalarOperands? (term : Expr) : Option (Array Expr) := do
  let (head, operands) ← arithmeticApplication? term
  guard (head != ``Eq && head != ``LE.le && head != ``LT.lt)
  return operands

-- Real scalar multiplication is definitionally ordinary multiplication.
-- Compare the typed expressions before using the same view in relevance search.
private def realScalarProduct (term : Expr) : MetaM Expr := do
  unless term.isAppOfArity ``HSMul.hSMul 6 do return term
  let args := term.getAppArgs
  withReducibleAndInstances <| withoutModifyingState do
    unless ← isDefEq args[0]! q(ℝ) do return term
    unless ← isDefEq args[1]! q(ℝ) do return term
    let a : Q(ℝ) := args[4]!
    let b : Q(ℝ) := args[5]!
    let product : Q(ℝ) := q($a * $b)
    if ← isDefEq term product then return product
    return term

-- Only expose aliases that lead to arithmetic, scalar leaves, or vector lookups.
-- Native operations and class projections retain their original applications.
private def exposeOperandAlias [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (env : Environment) (original : Expr) (charge : m Bool) : m Expr := do
  let mut term := original
  repeat
    if (scalarOperands? term).isSome || term.isFVar || term.isProj ||
        term.isAppOfArity ``OfNat.ofNat 3 || isNumeralCast term ||
        term.isAppOf ``Matrix.vecCons || term.isAppOf ``Matrix.vecEmpty ||
        (matrixOfLookup? term).isSome then
      return term
    let some name := term.getAppFn.constName? | return original
    unless getReducibilityStatusCore env name == .reducible do return original
    if (← (getProjectionFnInfo? name : MetaM _)).isSome then return original
    unless ← charge do return original
    (Core.checkSystem "DCP comparison alias unfolding" : MetaM Unit)
    let some expanded ← (do delta? term : MetaM (Option Expr)) | return original
    if expanded == term then return original
    term ← reduceLinearCoordinates expanded charge

/-- Normalize a scalar comparison operand definitionally, using the caller's
budget for coordinate reduction and alias unfolding. Rebuild only arithmetic
operands so the original types and operation instances are retained. -/
partial def normalizeComparisonOperand [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (operand : Expr) (charge : m Bool) : m Expr := do
  let env ← (getEnv : MetaM Environment)
  let rec visit (operand : Expr) : m Expr := controlAt MetaM fun run => Meta.withIncRecDepth do
    Core.checkSystem "DCP comparison operand normalization"
    run do
      let operand ← exposeOperandAlias env operand charge
      let some operands := scalarOperands? operand | return operand
      let normalized ← operands.mapM visit
      let operand := if normalized == operands then operand else
        let args := operand.getAppArgs
        mkAppN operand.getAppFn (args.extract 0 (args.size - operands.size) ++ normalized)
      realScalarProduct operand
  visit (← reduceLinearCoordinates operand charge)

/-- Normalize both operands of a comparison recognized by `realComparison?`. -/
def normalizeComparisonOperands [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (comparison : Expr) (charge : m Bool) : m Expr := do
  let args := comparison.getAppArgs
  let leftIndex := args.size - 2
  let rightIndex := args.size - 1
  let left ← normalizeComparisonOperand args[leftIndex]! charge
  let right ← normalizeComparisonOperand args[rightIndex]! charge
  return mkAppN comparison.getAppFn ((args.set! leftIndex left).set! rightIndex right)

private partial def needsArithmeticNormalization (term : Expr) : Bool :=
  term.isAppOfArity ``HSMul.hSMul 6 || isNumeralCast term ||
    (arithmeticApplication? term).any (fun (_, operands) => operands.any needsArithmeticNormalization)

private def arithmeticMethods : Simp.Methods where
  pre := fun term => do
    if isNumeralCast term then
      if let .done result ← Mathlib.Meta.NormNum.tryNormNum (e := term) then return .done result
      return .done { expr := term }
    if (arithmeticApplication? term).isSome then return .continue
    return .done { expr := term }
  post := fun term => do
    if term.isAppOfArity ``HSMul.hSMul 6 then return ← Simp.postDefault #[] term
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

end Morew.Elab.DCP.Evidence.Comparison
