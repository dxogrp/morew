/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Affine
public import Morew.Affine.Matrix
public import Morew.Affine.SymmMatrix
public meta import Morew.Elab.Expr
public import Morew.Elab.Evidence
public meta import Morew.Elab.RealOrder
public import Morew.Elab.Affine.Space
public meta import Morew.Elab.State
public import Morew.Elab.Affine.Expansion
public import Morew.Core
public import Mathlib.Tactic.NormNum
public import Lean.Meta.Check
public import Lean.Meta.Match.MatcherInfo

/-! Construct affine maps and prove pointwise agreement with the source expressions.

Transparent, nonrecursive `def` and `abbrev` helpers expand for certification;
source expressions and printing retain their names.

Expansion limits apply per source expression, including evidence discovery:
* `morew.affine.maxExpansionDepth`: 32 nested expansions.
* `morew.affine.maxExpansionSteps`: 1024 unfoldings across branches.
* `morew.affine.maxExpansionNodes`: 100000 expanded nodes, including duplication.

A zero limit leaves only direct recognition. Opaque, irreducible, and recursive
helpers and custom predicates remain unexpanded. Standard operations require canonical
instances and domain evidence. -/

public meta section

namespace Morew.Elab.Affine

open Lean Lean.Meta Qq

/-- Optional nonzero evidence for division. -/
structure EvidenceProvider where
  /-- Supply a proof of `c ≠ 0`. The certifier checks its type, independence, and completeness.
Returning `none` allows bounded numeral/rational evaluation. -/
  nonzeroEvidence? : Option (Expr → MetaM (Option Expr)) := none

/-- Source-value reductions used while recognizing a single subtree. -/
structure SourceReduction where
  /-- Reduce a source expression relative to the decision point, optionally retaining lets. -/
  reduce : Expr → Expr → Bool → MetaM Expr :=
    fun _ expression preserveLets => Expr.reduceStructure expression preserveLets
  /-- Substitute one decision-dependent let, given the point, type, value, and body. -/
  substituteLet : Expr → Expr → Expr → Expr → MetaM Expr :=
    fun _ _ value body => pure (body.instantiate1 value)

/-- Source-value reduction and finite-instance discovery supplied by the caller.
Type, proof, and operation-instance checks use the certifier's own normalization. -/
structure ReductionPolicy extends SourceReduction where
  /-- Discover finite instances used in the source function. -/
  finiteInstances : Expr → MetaM (Array Expr) := Expr.sourceFiniteInstances
  /-- Optionally open one helper after direct recognition has failed at its head.
The caller supplies accounting and may retain consumed resources across failed attempts. -/
  unfold? : Option (Expr → Expr → Nat → MetaM (Option Expr)) := none
  /-- Open a helper and select the source reductions for its expanded subtree. -/
  unfoldScoped? : Option (Expr → Expr → Nat → MetaM (Option (Expr × SourceReduction))) := none
  /-- Reuse successful direct recognition within a binder scope. Enable only when
reductions and evidence are stable for repeated terms. Helper expansion remains uncached. -/
  memoize : Bool := false
  /-- Inspect operands of unsupported operations for a more specific diagnostic. -/
  diagnoseOperands : Bool := true
  /-- Lexical helper depth inherited from the caller; native operations do not increase it. -/
  expansionDepth : Nat := 0
  /-- Prepare a body for finite-instance discovery when direct recognition requests it.
Called only when the original input space lacks finite-index support. -/
  prepare? : Option (Expr → Expr → Nat → MetaM Expr) := none

private structure RecognitionPolicy extends ReductionPolicy where
  preparationRequested? : Option (IO.Ref Bool) := none
  cache? : Option (IO.Ref (Std.HashMap (Option FVarId × Expr) Expr)) := none

/-- A real affine map and its pointwise agreement with the supplied function. -/
structure AffineResult where
  /-- An expression of type `X →ᵃ[ℝ] Y`. -/
  map : Expr
  /-- A proof of `∀ x, map x = source x`. -/
  pointwiseEquality : Expr

private abbrev ReifyM := ExceptT Expr.Error MetaM

private def reject (expression : Expr) (reason : MessageData) : ReifyM α := do
  throwThe Expr.Error {
    expression
    reason := ← addMessageContext
      m!"cannot certify affine expression {expression}: {reason}"
  }

/-- Discover finite-index evidence in transparent helpers after direct certification fails. -/
def helperFiniteInstances (source : Expr) : MetaM (Array Expr) := do
  unless ← Expansion.enabled do return #[]
  let prepared ← Expansion.prepare source
    (fun expression preserve => Expr.reduceStructure expression preserve)
  if prepared.expansions == 0 then return #[]
  let original ← Expr.sourceFiniteInstances source
  return (← Expr.sourceFiniteInstances prepared.expression).filter (!original.contains ·)

private def withFiniteInstances (instances : List Expr) (action : ReifyM Expr) :
    ReifyM Expr := do
  match instances with
  | [] => action
  | inst :: rest =>
    mapLetDeclZeta `_sourceFinite (← inferType inst) inst fun _ =>
      withFiniteInstances rest action

private def certifiedFunction (certificate : Expr) : MetaM Expr := do
  let type ← instantiateMVars (← inferType certificate)
  unless type.isAppOf ``Morew.Affine.Certified do
    throwError "internal affine constructor returned an unexpected type"
  return type.getAppArgs.back!

-- Check operation instances independently of their operands.
private def checkPrefix (source expected : Expr) (operandCount : Nat) : ReifyM Unit := do
  let source := source.consumeMData
  let expected ← Expr.reduceStructure expected
  match ← Expr.operationPrefixMismatch? source expected operandCount with
  | none => pure ()
  | some .shape => reject source "unsupported operation or arithmetic instance"
  | some .argument =>
    reject source "unsupported arithmetic instance; expected the canonical real operation"

private def finish (point source certificate : Expr)
    (operandCount? : Option Nat := none) : ReifyM Expr := do
  let function ← certifiedFunction certificate
  if let some count := operandCount? then
    checkPrefix source (function.beta #[point]) count
  unless ← isDefEq function (← mkLambdaFVars #[point] source) do
    reject source "the supported affine construction does not match this typed expression"
  return certificate

private def withIndexInstance (point inst : Expr) (action : ReifyM Expr) : ReifyM Expr := do
  if ← Expr.depends point inst then
    reject inst "the finite indexing instance depends on an optimization variable"
  mapLetDeclZeta `_affineIndex (← inferType inst) inst fun _ => action

-- Expose finite enumeration through `HMul` instance aliases, then check the canonical prefix.
private partial def matrixIndexInstance? (instanceExpr : Expr) (fuel : Nat := 32) :
    MetaM (Option Expr) := do
  if fuel == 0 then return none
  let instanceExpr ← Expr.reduceStructure instanceExpr
  if instanceExpr.isAppOfArity ``Matrix.instHMulOfFintypeOfMulOfAddCommMonoid 7 then
    return some instanceExpr.getAppArgs[4]!
  -- Square multiplication can arrive through the ordinary `Mul`-to-`HMul` bridge.
  if instanceExpr.isAppOfArity ``instHMul 2 then
    return ← matrixIndexInstance? instanceExpr.getAppArgs[1]! (fuel - 1)
  if instanceExpr.isAppOfArity ``Matrix.instMulOfFintypeOfAddCommMonoid 5 then
    return some instanceExpr.getAppArgs[2]!
  if let some expanded ← unfoldDefinition? instanceExpr then
    return ← matrixIndexInstance? expanded (fuel - 1)
  return none

private def construct (point source : Expr) (name : Name) (args : Array Expr)
    (operandCount? : Option Nat := none) : ReifyM Expr := do
  let certificate ← try
    let spaces := #[← inferType point, ← inferType source]
    Space.withCanonicalSpaces spaces do
      let mut term ← mkAppM name args
      repeat
        let type ← whnf (← inferType term)
        if let .forallE _ domain _ .instImplicit := type then
          term := mkApp term (← synthInstance domain)
        else break
      pure term
  catch exception =>
    reject source m!"unsupported types or instances: {exception.toMessageData}"
  finish point source certificate operandCount?

private def nonzeroProof (point divisor : Expr) (provider : EvidenceProvider) : ReifyM Expr := do
  if ← Expr.depends point divisor then
    reject divisor "the divisor depends on an optimization variable"
  let zero : Expr := q((0 : ℝ))
  let obligation ← mkAppM ``Ne #[divisor, zero]
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail do
      if ← isDefEq declaration.type obligation then
        let (dependent, unresolved) ← Expr.inspectLocals declaration.toExpr (some point.fvarId!)
        if dependent then
          reject divisor "nonzero evidence depends on the decision point"
        if unresolved then
          reject divisor "nonzero evidence contains unresolved metavariables"
        return declaration.toExpr
  if let some provide := provider.nonzeroEvidence? then
    if let some proof ← provide obligation then
      unless ← isDefEq (← inferType proof) obligation do
        reject divisor "supplied evidence does not prove that the divisor is nonzero"
      let (dependent, unresolved) ← Expr.inspectLocals proof (some point.fvarId!)
      if dependent then
        reject divisor "nonzero evidence depends on the decision point"
      if unresolved then
        reject divisor "nonzero evidence contains unresolved metavariables"
      return proof
  try
    return ← RealOrder.withInstances do
      -- Bound numeral/rational evidence search, preserving tighter caller limits and heartbeat origin.
      let context ← readThe Core.Context
      let localLimit := (← IO.getNumHeartbeats) - context.initHeartbeats + 2_000_000
      let limit := if context.maxHeartbeats == 0 then localLimit
        else min context.maxHeartbeats localLimit
      let result ← withTheReader Core.Context
        (fun context => { context with maxHeartbeats := limit }) <|
        Mathlib.Meta.NormNum.deriveBool obligation
      match result with
      | ⟨true, proof⟩ => return proof
      | ⟨false, _⟩ => throwError "the divisor is zero"
  catch _ => pure ()
  reject divisor m!"missing nonzero evidence; required {obligation}"

mutual

private partial def reifyBody (point expression : Expr) (policy : RecognitionPolicy)
    (provider : EvidenceProvider) : ReifyM Expr := do
  let expression ← policy.reduce point expression true
  let some cache := policy.cache? | return ← reifyReduced point expression policy provider
  -- Recognition only extends the local context. Its last declaration identifies
  -- each scope, including temporary lets, index instances and local proofs.
  let key := ((← getLCtx).lastDecl.map (·.fvarId), expression)
  if let some proof := (← cache.get)[key]? then return proof
  let proof ← reifyReduced point expression policy provider
  unless expression.hasMVar || proof.hasMVar do cache.modify (·.insert key proof)
  return proof

private partial def reifyReduced (point expression : Expr) (policy : RecognitionPolicy)
    (provider : EvidenceProvider) : ReifyM Expr := do
  let expand (value : Expr) (rebuild : Expr → Expr) : ReifyM (Option Expr) := do
    if let some requested := policy.preparationRequested? then
      if ← Expansion.canUnfold value then requested.set true
      return none
    let unfolded? ← if let some unfold := policy.unfoldScoped? then
        unfold point value policy.expansionDepth
      else if let some unfold := policy.unfold? then
        pure ((← unfold point value policy.expansionDepth).map (·, policy.toSourceReduction))
      else pure none
    let some (expanded, reduction) := unfolded? | return none
    let expanded := rebuild expanded
    let instances ← (← policy.finiteInstances expanded).filterM fun inst => do
      return !(← Expr.depends point inst)
    let certificate ← withFiniteInstances instances.toList do
      reifyBody point expanded { policy with
        toSourceReduction := reduction, expansionDepth := policy.expansionDepth + 1 } provider
    return some (← finish point expression certificate)
  if let .letE name type value body nondep := expression then
    -- Substitute decision-dependent aliases before abstraction; retain independent proof and instance lets.
    if (← Expr.depends point type) || (← Expr.depends point value) then
      return ← reifyBody point (← policy.substituteLet point type value body) policy provider
    return ← mapLetDeclZeta name type value (nondep := nondep) fun binding =>
      reifyBody point (body.instantiate1 binding) policy provider
  let type ← inferType expression
  unless ← Expr.isSupportedSpace type do
    if let some requested := policy.preparationRequested? then requested.set true
    if let some certificate ← expand expression id then return certificate
    reject expression m!"unsupported affine value type {type}"
  let domain ← inferType point
  if !(← Expr.depends point expression) then
    return ← construct point expression ``Morew.Affine.Certified.const #[domain, expression]
  if expression == point then
    return ← construct point expression ``Morew.Affine.Certified.id #[domain]
  if let .proj ``Subtype 0 value := expression then
    if (← Expr.symmetricMatrixDimension? (← inferType value)).isSome then
      let value ← reifyBody point value policy provider
      return ← construct point expression ``Morew.Affine.Certified.ofSymmMatrix #[value]
  if let .proj ``WithLp 0 value := expression then
    if (← Expr.euclideanDimension? (← inferType value)).isSome then
      let value ← reifyBody point value policy provider
      return ← construct point expression ``Morew.Affine.Certified.ofEuclidean #[value]
  if let .proj ``Prod index value := expression then
    let value ← reifyBody point value policy provider
    let constructor := if index == 0 then
      ``Morew.Affine.Certified.fst else ``Morew.Affine.Certified.snd
    return ← construct point expression constructor #[value]
  if let .lam name index body info := expression then
    let family ← withLocalDecl name info index fun i => do
      let certificate ← reifyBody point (body.instantiate1 i) policy provider
      mkLambdaFVars #[i] certificate
    return ← construct point expression ``Morew.Affine.Certified.pi #[family]
  let head := expression.getAppFn
  let args := expression.getAppArgs
  let name := head.constName?
  if name == some ``Morew.SymmMatrix.toMatrix && args.size == 2 then
    let value ← reifyBody point args[1]! policy provider
    return ← construct point expression ``Morew.Affine.Certified.ofSymmMatrix #[value] (some 1)
  if name == some ``Subtype.val && args.size == 3 then
    if (← Expr.symmetricMatrixDimension? (← inferType args[2]!)).isSome then
      let value ← reifyBody point args[2]! policy provider
      return ← construct point expression ``Morew.Affine.Certified.ofSymmMatrix #[value]
  if name == some ``Morew.SymmMatrix.ofMatrix && args.size == 3 then
    let value ← reifyBody point args[1]! policy provider
    let proof ← mkLambdaFVars #[point] args[2]!
    unless ← Evidence.complete proof do
      reject args[2]! "the symmetry proof contains unresolved metavariables or placeholders"
    return ← construct point expression ``Morew.Affine.Certified.toSymmMatrix #[value, proof]
  if name == some ``Matrix.fromBlocksFin && args.size == 6 then
    let mut blocks := #[]
    for block in args[2:] do
      blocks := blocks.push (← reifyBody point block policy provider)
    return ← construct point expression ``Morew.Affine.Certified.fromBlocksFin blocks (some 4)
  if name == some ``DFunLike.coe && args.size == 6 then
    let operation ← policy.reduce point args[4]! false
    if operation.isAppOfArity ``Matrix.of 3 then
      let value ← reifyBody point args[5]! policy provider
      return ← construct point expression ``Morew.Affine.Certified.matrixOf #[value] (some 1)
    if operation.isAppOfArity ``Matrix.reindex 7 then
      let opArgs := operation.getAppArgs
      for index in #[opArgs[5]!, opArgs[6]!] do
        if ← Expr.depends point index then
          reject index "the matrix reindexing depends on an optimization variable"
      let value ← reifyBody point args[5]! policy provider
      return ← construct point expression ``Morew.Affine.Certified.reindex
        #[opArgs[5]!, opArgs[6]!, value] (some 1)
    if let some certificate ← expand operation (fun expanded => mkAppN head (args.set! 4 expanded)) then
      return certificate
  if name == some ``Matrix.transpose && args.size == 4 then
    let value ← reifyBody point args[3]! policy provider
    return ← construct point expression ``Morew.Affine.Certified.transpose #[value] (some 1)
  if name == some ``Matrix.diagonal && args.size == 5 then
    return ← withIndexInstance point args[2]! do
      let value ← reifyBody point args[4]! policy provider
      return ← construct point expression ``Morew.Affine.Certified.diagonal #[value] (some 1)
  if name == some ``Matrix.trace && args.size == 5 then
    return ← withIndexInstance point args[2]! do
      let value ← reifyBody point args[4]! policy provider
      return ← construct point expression ``Morew.Affine.Certified.trace #[value] (some 1)
  if name == some ``Morew.LowerTriangularEntries.toMatrix && args.size == 2 then
    let value ← reifyBody point args[1]! policy provider
    return ← construct point expression ``Morew.Affine.Certified.lowerTriangularMatrix
      #[value] (some 1)
  if name == some ``Matrix.submatrix && args.size == 8 then
    for index in #[args[6]!, args[7]!] do
      if ← Expr.depends point index then
        reject index "the matrix index map depends on an optimization variable"
    let value ← reifyBody point args[5]! policy provider
    return ← construct point expression ``Morew.Affine.Certified.submatrix
      #[value, args[6]!, args[7]!] (some 3)
  if name == some ``Matrix.fromBlocks && args.size == 9 then
    let mut blocks := #[]
    for block in args[5:] do
      blocks := blocks.push (← reifyBody point block policy provider)
    return ← construct point expression ``Morew.Affine.Certified.fromBlocks blocks (some 4)
  if name == some ``WithLp.toLp && args.size == 3 then
    if (← Expr.euclideanDimension? type).isSome then
      let value ← reifyBody point args[2]! policy provider
      return ← construct point expression ``Morew.Affine.Certified.toEuclidean #[value]
  if name == some ``WithLp.ofLp && args.size == 3 then
    if (← Expr.euclideanDimension? (← inferType args[2]!)).isSome then
      let value ← reifyBody point args[2]! policy provider
      return ← construct point expression ``Morew.Affine.Certified.ofEuclidean #[value]
  if name == some ``HAdd.hAdd && args.size == 6 then
    let left ← reifyBody point args[4]! policy provider
    let right ← reifyBody point args[5]! policy provider
    return ← construct point expression ``Morew.Affine.Certified.add #[left, right] (some 2)
  if name == some ``HSub.hSub && args.size == 6 then
    let left ← reifyBody point args[4]! policy provider
    let right ← reifyBody point args[5]! policy provider
    return ← construct point expression ``Morew.Affine.Certified.sub #[left, right] (some 2)
  if name == some ``Neg.neg && args.size == 3 then
    let value ← reifyBody point args[2]! policy provider
    return ← construct point expression ``Morew.Affine.Certified.neg #[value] (some 1)
  if name == some ``HMul.hMul && args.size == 6 then
    let left := args[4]!
    let right := args[5]!
    if let some index ← matrixIndexInstance? args[3]! then
      return ← withIndexInstance point index do
        if !(← Expr.depends point left) then
          let rightMap ← reifyBody point right policy provider
          return ← construct point expression ``Morew.Affine.Certified.matrixMulConstLeft
            #[left, rightMap] (some 2)
        if !(← Expr.depends point right) then
          let leftMap ← reifyBody point left policy provider
          return ← construct point expression ``Morew.Affine.Certified.matrixMulConstRight
            #[leftMap, right] (some 2)
        discard <| reifyBody point left policy provider
        discard <| reifyBody point right policy provider
        reject expression "both matrix factors of multiplication depend on optimization variables"
    if !(← Expr.depends point left) then
      let rightMap ← reifyBody point right policy provider
      return ← construct point expression ``Morew.Affine.Certified.mulConstLeft
        #[left, rightMap] (some 2)
    if !(← Expr.depends point right) then
      let leftMap ← reifyBody point left policy provider
      return ← construct point expression ``Morew.Affine.Certified.mulConstRight
        #[leftMap, right] (some 2)
    discard <| reifyBody point left policy provider
    discard <| reifyBody point right policy provider
    reject expression "both factors of multiplication depend on optimization variables"
  if name == some ``HSMul.hSMul && args.size == 6 then
    let coefficient := args[4]!
    if ← Expr.depends point coefficient then
      if !(← Expr.depends point args[5]!) &&
          (← isDefEq (← inferType coefficient) (mkConst ``Real)) then
        let scalar ← reifyBody point coefficient policy provider
        return ← construct point expression ``Morew.Affine.Certified.smulConst
          #[scalar, args[5]!] (some 2)
      reject coefficient "the scalar coefficient depends on an optimization variable"
    let value ← reifyBody point args[5]! policy provider
    let scalarType ← inferType coefficient
    let constructor ← if ← isDefEq scalarType (mkConst ``Real) then
        pure ``Morew.Affine.Certified.realSMul
      else if ← isDefEq scalarType (mkConst ``Nat) then
        pure ``Morew.Affine.Certified.natSMul
      else reject coefficient "only real and natural scalar coefficients are supported"
    return ← construct point expression constructor #[coefficient, value] (some 2)
  if name == some ``HDiv.hDiv && args.size == 6 then
    let numerator ← reifyBody point args[4]! policy provider
    let proof ← nonzeroProof point args[5]! provider
    return ← construct point expression ``Morew.Affine.Certified.divConst
      #[numerator, args[5]!, proof] (some 2)
  if name == some ``Real.rpow && args.size == 2 then
    let exponent ← policy.reduce point args[1]! false
    unless ← Expr.depends point exponent do
      if ← isDefEq exponent q((0 : ℝ)) then
        let source ← mkLambdaFVars #[point] args[0]!
        return ← construct point expression ``Morew.Affine.Certified.rpowZeroSource
          #[source] (some 2)
      if ← isDefEq exponent q((1 : ℝ)) then
        let base ← reifyBody point args[0]! policy provider
        return ← construct point expression ``Morew.Affine.Certified.rpowOne #[base] (some 2)
    reject expression "a decision-dependent real power is supported only with exponent 0 or 1"
  if name == some ``HPow.hPow && args.size == 6 then
    let exponent ← policy.reduce point args[5]! false
    if ← isDefEq (← inferType exponent) q(ℝ) then
      unless ← Expr.depends point exponent do
        if ← isDefEq exponent q((0 : ℝ)) then
          let source ← mkLambdaFVars #[point] args[4]!
          return ← construct point expression ``Morew.Affine.Certified.rpowNotationZeroSource
            #[source] (some 2)
        if ← isDefEq exponent q((1 : ℝ)) then
          let base ← reifyBody point args[4]! policy provider
          return ← construct point expression ``Morew.Affine.Certified.rpowNotationOne #[base] (some 2)
      reject expression "a decision-dependent real power is supported only with exponent 0 or 1"
    if ← isDefEq (← inferType exponent) (mkConst ``Nat) then
      if (← getNatValue? exponent) == some 0 then
        let source ← mkLambdaFVars #[point] args[4]!
        return ← construct point expression ``Morew.Affine.Certified.powZeroSource
          #[source] (some 2)
      if (← getNatValue? exponent) == some 1 then
        let base ← reifyBody point args[4]! policy provider
        return ← construct point expression ``Morew.Affine.Certified.powOne #[base] (some 2)
    reject expression "a decision-dependent power is supported only with natural exponent 0 or 1"
  if name == some ``Prod.mk && args.size == 4 then
    let left ← reifyBody point args[2]! policy provider
    let right ← reifyBody point args[3]! policy provider
    return ← construct point expression ``Morew.Affine.Certified.pair #[left, right]
  if name == some ``Matrix.vecCons && args.size == 4 then
    let first ← reifyBody point args[2]! policy provider
    let rest ← reifyBody point args[3]! policy provider
    return ← construct point expression ``Morew.Affine.Certified.vecCons #[first, rest]
  if name == some ``Finset.sum && args.size == 5 then
    let set := args[3]!
    if ← Expr.depends point set then
      reject set "the finite sum's index set depends on an optimization variable"
    let family ← withLocalDeclD `i args[0]! fun i => do
      let certificate ← reifyBody point (mkApp args[4]! i) policy provider
      mkLambdaFVars #[i] certificate
    return ← construct point expression ``Morew.Affine.Certified.sum #[set, family] (some 2)
  if name == some ``dotProduct && args.size == 7 then
    return ← withIndexInstance point args[2]! do
      let left := args[5]!
      let right := args[6]!
      if !(← Expr.depends point left) then
        let rightMap ← reifyBody point right policy provider
        return ← construct point expression ``Morew.Affine.Certified.dotConstLeft
          #[left, rightMap] (some 2)
      if !(← Expr.depends point right) then
        let leftMap ← reifyBody point left policy provider
        return ← construct point expression ``Morew.Affine.Certified.dotConstRight
          #[leftMap, right] (some 2)
      discard <| reifyBody point left policy provider
      discard <| reifyBody point right policy provider
      reject expression "both dot-product factors depend on optimization variables"
  if (name == some ``Matrix.mulVec || name == some ``Matrix.vecMul) && args.size == 7 then
    return ← withIndexInstance point args[4]! do
      let matrix := if name == some ``Matrix.mulVec then args[5]! else args[6]!
      let vector := if name == some ``Matrix.mulVec then args[6]! else args[5]!
      if ← Expr.depends point matrix then
        -- Diagnose an unsupported entry first, then the coefficient's dependence.
        discard <| reifyBody point matrix policy provider
        reject matrix "the coefficient matrix depends on an optimization variable"
      let vectorMap ← reifyBody point vector policy provider
      if name == some ``Matrix.mulVec then
        return ← construct point expression ``Morew.Affine.Certified.mulVec
          #[matrix, vectorMap] (some 2)
      return ← construct point expression ``Morew.Affine.Certified.vecMul
        #[vectorMap, matrix] (some 2)
  -- Recognize fixed vector indices after operation heads.
  if let .app vector index := expression then
    let vectorType ← whnf (← inferType vector)
    if vectorType.isForall && ((← Expr.isSupportedSpace vectorType) ||
        (policy.preparationRequested?.isSome && (← Expr.depends point vector))) then
      if ← Expr.depends point index then
        reject index "the vector index depends on an optimization variable"
      let vectorMap ← reifyBody point vector policy provider
      return ← construct point expression ``Morew.Affine.Certified.eval #[vectorMap, index]
  if let some certificate ← expand expression id then return certificate
  -- Diagnose inner operands without spending helper resources on an unsupported outer operation.
  if policy.diagnoseOperands then
    let diagnosticPolicy := { policy with
      unfold? := none, unfoldScoped? := none, preparationRequested? := none }
    for argument in args do
      if (← Expr.depends point argument) && (← Expr.isSupportedSpace (← inferType argument)) then
        discard <| reifyBody point argument diagnosticPolicy provider
  reject expression "unsupported function, coercion, or nonlinear operation"

end

private structure PreparationProbe where
  result : Except Expr.Error Expr
  requested : Bool

-- Run the full probe; requesting preparation does not stop recognition or diagnostics.
private def probePreparation (point body : Expr) (policy : ReductionPolicy)
    (provider : EvidenceProvider) : MetaM PreparationProbe := do
  let requested ← IO.mkRef false
  let result ← State.withIsolatedMVars <| (reifyBody point body
    { toReductionPolicy := policy, preparationRequested? := some requested } provider).run
  return { result, requested := ← requested.get }

private def reifyCore (source : Expr) (policy : ReductionPolicy) (provider : EvidenceProvider)
    (original? : Option Expr := none) : ReifyM AffineResult := do
  let source ← instantiateMVars source
  if (← Expr.inspectLocals source none).2 then
    reject source "unresolved metavariables are not supported"
  if ← Evidence.hasPlaceholders source then
    reject source "proof placeholders are not supported"
  let type ← whnf (← inferType source)
  let .forallE _ domain codomain _ := type
    | reject source "expected a function from a decision space"
  if codomain.hasLooseBVars then
    reject source "dependent result types are not supported"
  let original := original?.getD source
  let instances ← policy.finiteInstances source
  let originalInstances ← if original?.isSome then policy.finiteInstances original else pure #[]
  let certificate ← withFiniteInstances (instances ++ originalInstances).toList do
    let supported ← Expr.isSupportedSpace domain
    unless supported || policy.prepare?.isSome do
      reject source m!"unsupported decision space {domain}"
    withLocalDeclD `point domain fun point => do
      let body := match source.consumeMData with
        | .lam _ _ body _ => body.instantiate1 point
        | _ => mkApp source point
      if supported then
        let cache? ← if policy.memoize && policy.unfold?.isNone && policy.unfoldScoped?.isNone then
            pure (some (← IO.mkRef {}))
          else pure none
        return ← reifyBody point body { toReductionPolicy := policy, cache? } provider
      let some prepare := policy.prepare? | reject source m!"unsupported decision space {domain}"
      let probe ← probePreparation point body policy provider
      if let .error error := probe.result then
        unless probe.requested do throwThe Expr.Error error
      let prepared ← prepare point body policy.expansionDepth
      let preparedSource ← mkLambdaFVars #[point] prepared
      let instances ← policy.finiteInstances preparedSource
      withFiniteInstances instances.toList do
        unless ← Expr.isSupportedSpace domain do
          reject source m!"unsupported decision space {domain}"
        let direct := { policy with unfold? := none, unfoldScoped? := none, prepare? := none }
        reifyBody point prepared { toReductionPolicy := direct } provider
  let map ← mkProjection certificate `map
  let equality ← mkProjection certificate `correct
  let map ← instantiateMVars map
  let equality ← instantiateMVars equality
  if map.hasMVar || equality.hasMVar then
    reject source "affine construction left unresolved metavariables"
  let expected ← withLocalDeclD `point domain fun point => do
    let value := mkApp (← mkProjection map `toFun) point
    mkForallFVars #[point] (← mkEq value (mkApp original point))
  unless ← isDefEq (← inferType equality) expected do
    reject source "affine certificate does not establish equality to the original function"
  checkWithKernel map
  checkWithKernel equality
  return { map, pointwiseEquality := equality }

/-- Recognize a typed affine function using the caller's source reduction policy.
Helpers remain closed unless the caller supplies an unfolding or preparation policy.
Certificates refer to the supplied function and recognition isolates its metavariable state. -/
def reifyAffineWith (source : Expr) (policy : ReductionPolicy)
    (provider : EvidenceProvider := {}) : MetaM (Except Expr.Error AffineResult) :=
  State.withIsolatedMVars do
    try
      (reifyCore source policy provider).run
    catch exception =>
      return .error {
        expression := source
        reason := ← addMessageContext exception.toMessageData
      }

/-- Construct an affine map for a typed function in an isolated metavariable context.
Try direct recognition before bounded helper expansion. Nonzero evidence uses local
hypotheses, then the optional provider, then bounded numeral/rational evaluation. -/
def reifyAffine (source : Expr) (provider : EvidenceProvider := {}) :
    MetaM (Except Expr.Error AffineResult) := State.withIsolatedMVars do
  try
    let direct ← State.withIsolatedMVars <| (reifyCore source {} provider).run
    if let .ok result := direct then return .ok result
    unless ← Expansion.enabled do return direct
    -- Reject unresolved inputs before expansion can discard their arguments.
    unless ← Evidence.complete source do return direct
    let prepared ← Expansion.prepare source
      (fun expression preserve => Expr.reduceStructure expression preserve)
    if prepared.expansions == 0 then return direct
    match ← (reifyCore prepared.expression {} provider (some source)).run with
    | .ok result => return .ok result
    | .error error => return .error { error with
        reason := ← addMessageContext
          m!"while expanding affine helpers in {source}: {error.reason}" }
  catch exception =>
    return .error {
      expression := source
      reason := ← addMessageContext exception.toMessageData
    }

end Morew.Elab.Affine
