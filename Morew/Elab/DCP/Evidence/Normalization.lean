/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Diagonal
public meta import Morew.Elab.Expr

/-! Definitional normalization shared by scalar guards, domain goals and comparison templates. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Comparison

open Lean Lean.Meta Qq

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
  -- Fin.last n and a numeral can spell the same dimension as n + 1 and n.succ.
  let size ← withTransparency .default (whnf args[0]!)
  let size := if size.isRawNatLit then size else args[0]!
  return .done (mkApp3 (mkConst ``Fin.mk) size value args[2]!)

/-- Ignore proof arguments in explicit finite indices and standard numeral
instances. Keep dimensions, values and cast instances in the discovery key. -/
def comparisonTermKey (term : Expr) : Expr :=
  term.replace fun e =>
    if e.isAppOfArity ``Fin.mk 3 || e.isAppOfArity ``instOfNatAtLeastTwo 4 then some e.appFn!
    else none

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

private def isScalarCast (term : Expr) : Bool :=
  let head := term.getAppFn
  term.getAppNumArgs == 3 &&
    (head.isConstOf ``Nat.cast || head.isConstOf ``Int.cast || head.isConstOf ``Rat.cast ||
     head.isConstOf ``NatCast.natCast || head.isConstOf ``IntCast.intCast ||
     head.isConstOf ``RatCast.ratCast)

/-- Closed scalar casts can be offered to numerical normalization. -/
def isNumeralCast (term : Expr) : Bool :=
  isScalarCast term && !(term.appArg!.hasFVar || term.appArg!.hasMVar || term.appArg!.hasLooseBVars)

/-- Affine maps can project the standard real operations through different
instances. Check the entire operation prefix before using ordinary real syntax. -/
def normalizeRealOperation (term : Expr) : MetaM Expr := do
  let some (head, operands) := arithmeticApplication? term | return term
  let a : Q(ℝ) := operands[0]!
  let b : Q(ℝ) := operands.back!
  let expected ← match head with
    | ``Neg.neg => pure q(-$a)
    | ``HAdd.hAdd => pure q($a + $b)
    | ``HSub.hSub => pure q($a - $b)
    | ``HMul.hMul => pure q($a * $b)
    | ``HDiv.hDiv => pure q($a / $b)
    | ``HSMul.hSMul => pure q($a • $b)
    | _ => return term
  if term != expected then
    let mismatch ← withReducibleAndInstances <| withoutModifyingState <|
      Expr.operationPrefixMismatch? term expected operands.size
    if mismatch.isSome then return term
  -- The standard action of ℝ on itself is multiplication by definition.
  return if head == ``HSMul.hSMul then q($a * $b) else expected

-- Coordinate simplification is shared with pointwise constraint expansion.
-- Keep the compiled theorems local to their environment and export scope.
private initialize coordinateExtension : EnvExtension (Option SimpTheorems × Option SimpTheorems) ←
  registerEnvExtension (pure (none, none)) (asyncMode := .local)

/-- Definitional rules for pointwise operations and standard coordinate maps. -/
private def coordinateTheorems : MetaM SimpTheorems := do
  let env ← getEnv
  let (internal, exported) := coordinateExtension.getState env
  if let some rules := (if env.isExporting then exported else internal) then return rules
  let mut rules : SimpTheorems := {}
  for name in #[``Pi.zero_apply, ``Pi.one_apply, ``Pi.ofNat_apply, ``Pi.natCast_apply, ``Pi.intCast_apply,
      ``Pi.neg_apply, ``Pi.inv_apply, ``Pi.add_apply, ``Pi.sub_apply, ``Pi.mul_apply, ``Pi.div_apply,
      ``Pi.pow_apply, ``Pi.smul_apply, ``Pi.smul_apply', ``Function.comp_apply, ``id_eq,
      ``Prod.fst_add, ``Prod.snd_add, ``Prod.fst_sub, ``Prod.snd_sub, ``Prod.fst_neg, ``Prod.snd_neg,
      ``Prod.fst_mul, ``Prod.snd_mul, ``Prod.fst_div, ``Prod.snd_div, ``Prod.smul_fst, ``Prod.smul_snd,
      ``Matrix.transpose_apply, ``Matrix.diag_apply, ``Matrix.zero_apply, ``Matrix.add_apply,
      ``Matrix.sub_apply, ``Matrix.neg_apply, ``Matrix.smul_apply] do
    rules ← rules.addConst name
  let updated := if env.isExporting then (internal, some rules) else (some rules, exported)
  modifyEnv fun env => coordinateExtension.setState env updated
  return rules

/-- Expose scalar coordinates only when the operation instances agree. -/
def exposeCoordinate (term : Expr) : MetaM Expr := do
  -- The identity uses a decidable equality of indices. Only reduce entries
  -- whose value computes definitionally with the actual matrix instance.
  if term.isAppOfArity ``OfNat.ofNat 5 && !term.hasMVar then
    let args := term.getAppArgs
    if args[0]!.isAppOf ``Matrix && args[1]!.rawNatLit? == some 1 then
      return ← withTransparency .default <| withoutModifyingState do
        let value : Q(ℝ) := if ← isDefEq args[3]! args[4]! then q(1) else q(0)
        if ← isDefEq term value then return value
        return term
  -- Restrict projection simplification to the selected coordinate rules.
  -- Reducing a class projection can hide a nonstandard operation instance.
  let context ← Simp.mkContext (config := { zeta := false, proj := false })
    (simpTheorems := #[← coordinateTheorems])
  let (scalar, _) ← dsimp term context
  if scalar != term && (← withoutModifyingState <| isDefEq term scalar) then return scalar
  return term

/-- A scalar operation is already in normal form. Only an additional application
to an index can expose a pointwise operation. -/
def isCoordinate (term : Expr) : Bool := Id.run do
  let some name := term.getAppFn.constName? | return false
  let n := term.getAppNumArgs
  match name with
  | ``Matrix.transpose | ``Matrix.diag | ``Function.comp | ``id => return true
  | ``HAdd.hAdd | ``HSub.hSub | ``HMul.hMul | ``HSMul.hSMul | ``HDiv.hDiv | ``HPow.hPow => return n > 6
  | ``Neg.neg | ``Inv.inv | ``OfNat.ofNat | ``Nat.cast | ``Int.cast => return n > 3
  | ``Zero.zero | ``One.one => return n > 2
  | _ => return false

-- Keep named operations opaque, but normalize the coordinates in their
-- arguments. A single traversal also covers the base of product projections.
private def normalizeCoordinates [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (expression : Expr) (charge : m Bool) (operands : Bool) : m Expr := do
  let env ← (getEnv : MetaM Environment)
  let pre (term : Expr) : m TransformStep := do
    if term.isMData then return .visit term.consumeMData
    if operands then
      if let .letE _ _ value body false := term then
        unless ← charge do return .done term
        return .visit (body.instantiate1 value)
    if term.isAppOf ``Matrix.vecCons && term.getAppNumArgs ≥ 5 then
      unless ← charge do return .done term
      if let some entry ← Expr.literalVectorCoordinate? term then return .visit entry
    if let some lookup := matrixOfLookup? term then
      unless ← charge do return .done term
      if ← (withoutModifyingState (isDefEq lookup term) : MetaM Bool) then return .visit lookup
    if let some type := finiteResultType? env term then
      unless ← charge do return .done term
      if type.isAppOfArity ``Fin 1 then return ← reduceFiniteIndex term
      let actualType ← withReducible (whnf (← inferType term))
      if actualType.isAppOfArity ``Fin 1 then return ← reduceFiniteIndex term
    if !operands then return .continue
    if isCoordinate term then
      unless ← charge do return .done term
      let scalar ← exposeCoordinate term
      if scalar != term then return .visit scalar
      return .continue
    let some name := term.getAppFn.constName? | return .continue
    unless getReducibilityStatusCore env name == .reducible do return .continue
    if name == ``Matrix.vecCons || name == ``Matrix.vecEmpty || isScalarCast term ||
        (← (getProjectionFnInfo? name : MetaM _)).isSome || (← isType term) then
      return .continue
    unless ← charge do return .done term
    if let some expanded ← (do delta? term : MetaM (Option Expr)) then
      if expanded != term then return .visit expanded
    return .continue
  let post (term : Expr) : m TransformStep := do
    -- A supported family can use both i and i.val. Restore the original
    -- subtype index after specializing the latter with its membership.
    if operands && term.isAppOfArity ``Subtype.mk 4 then
      if let .proj ``Subtype 0 i := term.appFn!.appArg! then
        if ← liftM (m := MetaM) (withReducible (withoutModifyingState (isDefEq term i))) then
          return .visit i
    if let .proj ``Prod i base := term then
      if operands && (arithmeticApplication? base).isSome then
        unless ← charge do return .done term
        let projection ← mkAppM (if i == 0 then ``Prod.fst else ``Prod.snd) #[base]
        let scalar ← exposeCoordinate projection
        if scalar != projection && scalar != term then return .visit scalar
    if term.isApp || term.isProj || term.isFVar then
      -- Leave named problem fields opaque during comparison indexing.
      let reduced ← Expr.reduceStructure term (preserveLets := true) (unfoldProblems := false)
        (reduceSubtypes := true)
      if reduced != term then return .visit reduced
    if operands then return .done (← normalizeRealOperation term)
    return .done term
  let (result, _) ← transformWithCache expression {} (skipInstances := true)
    (skipConstInApp := true) (pre := pre) (post := post)
  return result

/-- Normalize fixed coordinates and finite indices in comparison endpoints,
including within arithmetic operands. -/
def reduceLinearCoordinates [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (expression : Expr) (charge : m Bool) : m Expr := do
  let expression ← reduceCoordinates expression charge
  let env ← (getEnv : MetaM Environment)
  if (expression.find? fun term => term.isConstOf ``Matrix.vecCons ||
      (finiteResultType? env term).isSome).isNone then return expression
  normalizeCoordinates expression charge false

/-- Normalize a comparison operand definitionally, preserving instances and
charging the caller for coordinate reductions and alias unfolding. -/
def normalizeComparisonOperand [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (operand : Expr) (charge : m Bool) : m Expr :=
  normalizeCoordinates operand charge true

/-- Normalize both operands of a comparison recognized by `realComparison?`. -/
def normalizeComparisonOperands [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (comparison : Expr) (charge : m Bool) : m Expr := do
  let args := comparison.getAppArgs
  let leftIndex := args.size - 2
  let rightIndex := args.size - 1
  let left ← normalizeComparisonOperand args[leftIndex]! charge
  let right ← normalizeComparisonOperand args[rightIndex]! charge
  return mkAppN comparison.getAppFn ((args.set! leftIndex left).set! rightIndex right)

end Morew.Elab.DCP.Evidence.Comparison
