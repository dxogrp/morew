/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Fin.VecNotation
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

/-- Select the left endpoint when `left` is true and the right endpoint otherwise. -/
def OrderGoal.endpoint (goal : OrderGoal) (left : Bool) : Expr :=
  if left then goal.left else goal.right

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

private def finiteIndexDimension? (term : Expr) : Option Expr := do
  if term.isAppOfArity ``Fin.mk 3 || term.isAppOfArity ``Fin.ofNat 3 then
    return term.getAppArgs[0]!
  guard (term.isAppOfArity ``OfNat.ofNat 3)
  let type := term.getAppArgs[0]!
  guard (type.isAppOfArity ``Fin 1)
  return type.appArg!

-- Use the index's own bound proof, including when its dimension is symbolic.
private def reduceFiniteIndex (term dimension : Expr) : MetaM TransformStep := do
  let constructor := term.isAppOfArity ``Fin.mk 3
  let args := term.getAppArgs
  let value ← if constructor then pure args[1]!
    else whnf (← mkAppOptM ``Fin.val #[some dimension, some term])
  if constructor && value.isAppOfArity ``Fin.val 2 then
    let valueArgs := value.getAppArgs
    let sourceDimension := valueArgs[0]!
    if dimension == sourceDimension then
      return .visit valueArgs[1]!
    unless dimension.hasMVar || sourceDimension.hasMVar do
      if ← withReducible (isDefEq dimension sourceDimension) then
        return .visit valueArgs[1]!
  let some index ← getNatValue? value | return .done term
  let value := mkNatLit index
  if constructor && args[1]! == value then return .done term
  let bound ← if constructor then pure args[2]!
    else mkAppOptM ``Fin.isLt #[some dimension, some term]
  return .done (mkApp3 (mkConst ``Fin.mk) dimension value bound)

/-- Key a comparison term by the dimension and value of its explicit finite
indices. The key is used for discovery, while the actual terms retain their proofs. -/
def comparisonTermKey (term : Expr) : Expr :=
  term.replace fun index =>
    if index.isAppOfArity ``Fin.mk 3 then some index.appFn! else none

/-- Reduce fixed coordinates and normalize explicit finite indices in comparison
endpoints, including within arithmetic operands and repeated matrix indexing. -/
def reduceLinearCoordinates [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (expression : Expr) (charge : m Bool) : m Expr := do
  let expression ← reduceCoordinates expression charge
  let hasVector := (expression.find? (·.isConstOf ``Matrix.vecCons)).isSome
  unless hasVector || (expression.find? (finiteIndexDimension? · |>.isSome)).isSome do
    return expression
  let (result, _) ← transformWithCache expression {} (skipInstances := true) (pre := fun term => do
    let dimension? := finiteIndexDimension? term
    if hasVector || dimension?.isSome then
      unless ← charge do return .done term
    if let some dimension := dimension? then
      return ← reduceFiniteIndex term dimension
    if term.isAppOf ``Matrix.vecCons then
      let args := term.getAppArgs
      if args.size ≥ 5 then
        let coordinate := mkAppN term.getAppFn (args.extract 0 5)
        let reduced ← reduceCoordinates coordinate charge
        if reduced != coordinate then
          return .visit (← Expr.reduceStructure (mkAppN reduced (args.extract 5 args.size)))
    return .continue)
  return result

/-- Normalize coordinates and indices in both operands of a comparison recognized by
`realComparison?`, using the caller's budget during traversal. -/
def reduceComparisonCoordinates [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (comparison : Expr) (charge : m Bool) : m Expr := do
  let args := comparison.getAppArgs
  let leftIndex := args.size - 2
  let rightIndex := args.size - 1
  let left ← reduceLinearCoordinates args[leftIndex]! charge
  let right ← reduceLinearCoordinates args[rightIndex]! charge
  return mkAppN comparison.getAppFn ((args.set! leftIndex left).set! rightIndex right)

end Morew.Elab.DCP.Evidence.Comparison
