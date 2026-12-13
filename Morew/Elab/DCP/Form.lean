/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Basic
public meta import Morew.Elab.Affine.DecisionSpace
public meta import Morew.Elab.DCP.Domain
public meta import Morew.Elab.Reformulation.Presentation
public meta import Morew.Elab.Rewrite.Decomposition
public meta import Morew.Elab.State

/-! Assemble a DCP form for an exact typed presentation. Named constraints remain
whole rows; auxiliary domain guards neither replace nor add original constraints. -/

public section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Reformulation Rewrite

/-- Optional certificates for the evaluation domain, objective, and named predicates. -/
meta structure ManualCertificates where
  /-- A `CertifiedDomain` for the current problem's feasible predicate. -/
  domain? : Option Expr := none
  /-- A `CertifiedMin` or `CertifiedMax`, according to the presentation sense. -/
  objective? : Option Expr := none
  /-- One optional `CertifiedConstraint` per named entry; empty means all automatic. -/
  constraints : Array (Option Expr) := #[]

/-- An empty row table imposes no constraint. -/
theorem emptyRows {X : Type u} [AddCommGroup X] [Module ℝ X]
    (domain : Set X) (x : X) :
    (∀ i : Fin 0, (Fin.elim0 i : Morew.DCP.Row X domain).Holds x) ↔ True :=
  Fin.forall_fin_zero

/-- Prepending a row conjoins its complete predicate with the remaining rows. -/
theorem consRows {X : Type u} [AddCommGroup X] [Module ℝ X]
    {domain : Set X} {n : Nat} (row : Morew.DCP.Row X domain)
    (rest : Fin n → Morew.DCP.Row X domain) (x : X) :
    (∀ i, (Fin.cons (α := fun _ => Morew.DCP.Row X domain) row rest i).Holds x) ↔
      row.Holds x ∧ ∀ i, (rest i).Holds x :=
  Fin.forall_fin_succ

private meta structure Block where
  decomposition : Constraint.Guards
  start : Nat
  manualGuard? : Option Nat := none

private meta abbrev FormM := ExceptT Expr.Error MetaM

private meta def constraintDescription (entry : ConstraintEntry) : MessageData :=
  m!"constraint `{entry.name}` ({entry.predicate})"

private meta def checkAt {α : Type} (expression : Expr) (description : MessageData)
    (action : MetaM α) : FormM α :=
  ExceptT.mk do
    try return .ok (← action)
    catch error =>
      if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
      return .error {
        expression
        reason := ← addMessageContext m!"{description}: {error.toMessageData}" }

private meta def inConstraint {α : Type} (entry : ConstraintEntry) (action : MetaM α) : FormM α :=
  checkAt entry.predicate (constraintDescription entry) action

private meta def objectiveCertificateKind : ObjectiveSense → Name
  | .minimize => ``Morew.DCP.CertifiedMin
  | .maximize => ``Morew.DCP.CertifiedMax

private meta def presentationFiniteInstances (presentation : PresentationState) :
    MetaM (List Expr) := do
  let sources := #[presentation.objective] ++ presentation.constraints.map (·.predicate)
  return (← sources.flatMapM (m := MetaM) Expr.sourceFiniteInstancesSyntax).toList.eraseDups

-- Build on the original domain. Expose aliases consistently in both the domain and
-- its instances for inline certificates and field notation on the stored form.
private meta def selectFormDataTypes (domain : Expr) : MetaM (Expr × Expr) := do
  let canonical := fun input => Affine.DecisionSpace.withCanonicalDomain input <|
    mkAppOptM ``Morew.DCP.Data #[some input, none, none, none]
  let (dataType, structuralDomain?) ← try
      pure (← canonical domain, some (← Affine.DecisionSpace.structuralDomain domain))
    catch error =>
      if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
      pure (← mkAppOptM ``Morew.DCP.Data #[some domain, none, none, none], none)
  let dataType ← whnf dataType
  unless dataType.isAppOfArity ``Morew.DCP.Data 4 do
    throwError "could not recover the selected finite-dimensional decision algebra"
  let input := structuralDomain?.getD domain
  if input == domain then return (dataType, dataType)
  return (dataType, ← canonical input)

/-- Expected types for the evaluation domain, objective, and selected rows in the form's algebra. -/
meta def manualCertificateTypes (presentation : PresentationState)
    (predicates : Array Expr) : MetaM (Expr × Expr × Array Expr) := do
  unless ← isDefEq presentation.valueType q(ℝ) do
    throwError "DCP forms require a real-valued objective"
  let instances ← presentationFiniteInstances presentation
  let dataType ← State.withInstances `_dcpFinite instances do
    return (← selectFormDataTypes presentation.domainType).2
  let args := dataType.getAppArgs
  let certificateType (kind : Name) (source : Expr) :=
    mkAppOptM kind #[some args[0]!, some args[1]!, some args[2]!, some source]
  let feasible ← mkFeasibleFunction presentation.domainType (presentation.constraints.map (·.predicate))
  let domain ← certificateType ``Morew.DCP.CertifiedDomain feasible
  let objective ← certificateType (objectiveCertificateKind presentation.sense)
    presentation.objectiveFunction
  let constraints ← predicates.mapM (certificateType ``Morew.DCP.CertifiedConstraint)
  return (domain, objective, constraints)

-- Keep the source type on proof projections. Domain discovery still needs
-- the original certificate to expose its affine operations and intersections.
private meta def checkCertificate (input source certificate : Expr) (kind : Name) :
    MetaM (DomainContext × Expr) := do
  unless ← Morew.Elab.Evidence.complete certificate do
    throwError "explicit certificate contains unresolved terms or placeholders"
  let expected ← mkAppM kind #[source]
  let checked ← mkExpectedTypeHint certificate expected
  try
    checkWithKernel checked
  catch error =>
    if error.isInterrupt || error.isMaxHeartbeat || error.isMaxRecDepth then throw error
    throwError "explicit certificate does not match the exact source, objective sense, or decision algebra; expected {expected}"
  let domain ← mkAppM (kind ++ `domain) #[certificate]
  let convexity ← mkAppM (kind ++ `domain_convex) #[certificate]
  unless ← isDefEq (← inferType domain) (← mkAppM ``Set #[input]) do
    throwError "explicit domain has the wrong decision space"
  return ({ domain, convexity }, checked)

-- Only expose certificate projections and standard affine operations. In particular,
-- a named certificate and its inline value yield the same coordinate predicates.
private meta def exposeDomain (domain : Expr) : MetaM Expr := do
  let (projected, _) ← Meta.transformWithCache domain {} (skipInstances := true) (pre := fun term => do
    if term.getAppNumArgs == 5 && #[``Morew.DCP.CertifiedDomain.domain, ``Morew.DCP.CertifiedMin.domain,
        ``Morew.DCP.CertifiedMax.domain, ``Morew.DCP.CertifiedConstraint.domain].any term.isAppOf then
      let value ← whnf term.appArg!
      if value.isAppOf (term.getAppFn.constName!.getPrefix ++ `mk) then
        return .visit value.getAppArgs[4]!
      -- Keep the parameters of an opaque certificate, even inside an intersection.
      return .done (← mkProjection value `domain)
    -- Reduce the map before application to preserve the input's operation instances.
    unless term.isAppOf ``DFunLike.coe && term.getAppNumArgs ≥ 5 do return .continue
    let args := term.getAppArgs
    unless args[0]!.isAppOf ``AffineMap do return .continue
    let supported := fun (e : Expr) => #[``AffineMap.fst, ``AffineMap.snd, ``AffineMap.proj,
        ``AffineMap.comp, ``AffineMap.id, ``AffineMap.const, ``AffineMap.mk,
        ``HAdd.hAdd, ``HSub.hSub, ``HSMul.hSMul, ``Neg.neg].any e.isAppOf
    let map ← withReducible <| whnfHeadPred args[4]! fun e => pure (!supported e)
    unless supported map do return .continue
    let f := mkAppN term.getAppFn (args.extract 0 5)
    let reduced ← whnf f
    if reduced == f then return .continue
    return .visit (reduced.beta (args.extract 5 args.size)))
  return projected

private meta def checkManual (input source certificate : Expr) (kind : Name)
    (label : MessageData) : MetaM Domain.Manual := do
  let (domain, certificate) ← checkCertificate input source certificate kind
  let domain := { domain with domain := ← exposeDomain domain.domain }
  let derivation ← mkAppM (kind ++ `derivation) #[certificate]
  return { domain, derivation, source, label }

private meta def assembleRows (input domain : Expr) (predicates proofs : Array Expr) :
    MetaM (Expr × Expr) := do
  let rowType ← mkAppM ``Morew.DCP.Row #[input, domain]
  let empty ← withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit 0]) fun i => do
    mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[some rowType, some i])
  withLocalDeclD `point input fun point => do
    let mut table := empty
    let mut proof ← mkAppM ``emptyRows #[domain, point]
    let mut size := 0
    for (predicate, derivation) in (predicates.zip proofs).toList.reverse do
      let row ← mkAppM ``Morew.DCP.Row.mk #[predicate, derivation]
      let head := mkApp predicate point
      let split ← mkAppM ``consRows #[row, table, point]
      let paired ← mkAppM ``and_congr #[mkApp (mkConst ``Iff.rfl) head, proof]
      let joined ← if size == 0 then
          mkAppM ``Iff.trans #[paired, ← Decomposition.appendIff [head] []]
        else pure paired
      proof ← mkAppM ``Iff.trans #[split, joined]
      let motive ← withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit (size + 1)]) fun i =>
        mkLambdaFVars #[i] rowType
      table ← mkAppOptM ``Fin.cons #[some (mkNatLit size), some motive, some row, some table]
      size := size + 1
    return (table, ← mkLambdaFVars #[point] proof)

private meta def buildWithAlgebra (presentation : PresentationState)
    (manual : ManualCertificates) (session : AnalysisContext) (canonical : Expr) : FormM Expr := do
  let input := presentation.domainType
  let feasible ← mkAppM ``Morew.Problem.feasible #[canonical]
  let supplied? ← manual.domain?.mapM fun certificate =>
    checkAt feasible m!"evaluation domain" do
      let (context, certificate) ←
        checkCertificate input feasible certificate ``Morew.DCP.CertifiedDomain
      let included ← mkAppM ``Morew.DCP.CertifiedDomain.feasible_mem_domain #[certificate]
      return ({ context with domain := ← exposeDomain context.domain }, included)
  let mut manuals : Array Domain.Manual := #[]
  if let some certificate := manual.objective? then
    let kind := objectiveCertificateKind presentation.sense
    let checked ← checkAt presentation.objective m!"objective" <|
      checkManual input presentation.objective certificate kind m!"objective"
    manuals := manuals.push checked
  let mut manualIndices := #[]
  -- Validate every explicit certificate before inference starts.
  for index in [:presentation.constraints.size] do
    let entry := presentation.constraints[index]!
    if let some certificate := (manual.constraints[index]?).getD none then
      manualIndices := manualIndices.push (some manuals.size)
      let checked ← inConstraint entry <|
        checkManual input entry.predicate certificate ``Morew.DCP.CertifiedConstraint
          (constraintDescription entry)
      manuals := manuals.push checked
    else manualIndices := manualIndices.push none
  let mut guards : Array Domain.Guard := #[]
  let mut blocks : Array Block := #[]
  let originalProjections ← liftM (m := MetaM) <| withLocalDeclD `point input fun point =>
    withLocalDeclD `feasible (mkApp feasible point) fun hypothesis => do
      let originals ← Decomposition.conjunctionParts presentation.constraints.size hypothesis
      originals.mapM (mkLambdaFVars #[point, hypothesis])
  for index in [:presentation.constraints.size] do
    let entry := presentation.constraints[index]!
    let decomposition ← inConstraint entry do
      match ← session.decomposeConstraint entry.predicate with
      | .ok result => pure result
      | .error error => throwError error.reason
    let projections ← inConstraint entry <| withLocalDeclD `point input fun point =>
      withLocalDeclD `feasible (mkApp feasible point) fun hypothesis => do
        let original := mkApp2 originalProjections[index]! point hypothesis
        let split ← mkAppM ``Iff.mp #[mkApp decomposition.equivalence point, original]
        let parts ← Decomposition.conjunctionParts decomposition.predicates.size split
        parts.mapM (mkLambdaFVars #[point, hypothesis])
    let mut manualGuard? := none
    if let some manualIndex := manualIndices[index]! then
      manualGuard? := some guards.size
      guards := guards.push {
        predicate := entry.predicate, included := originalProjections[index]!, source := entry.predicate
        label := entry.name, manual? := some manualIndex }
    let start := guards.size
    for (predicate, included) in decomposition.predicates.zip projections do
      guards := guards.push {
        predicate, included, label := entry.name, source := entry.predicate
        required := manualGuard?.isNone }
    blocks := blocks.push { decomposition, start, manualGuard? }
  let inferred ← ExceptT.mk (Domain.infer session input feasible guards manuals supplied?)
  let mut rows := #[]
  for block in blocks do
    if let some index := block.manualGuard? then
      rows := rows.push inferred.guards[index]!.get!
    else
      let count := block.decomposition.predicates.size
      let mut proof ← if count == 0 then
          mkAppM ``Morew.DCP.ConstraintDerivation.truth #[inferred.domain.convexity]
        else pure inferred.guards[block.start + count - 1]!.get!
      for offset in (List.range (count - 1)).reverse do
        proof ← mkAppM ``Morew.DCP.ConstraintDerivation.and
          #[inferred.guards[block.start + offset]!.get!, proof]
      let equivalence ← withLocalDeclD `point input fun point => do
        mkLambdaFVars #[point] (← mkAppM ``Iff.symm #[mkApp block.decomposition.equivalence point])
      rows := rows.push (← mkAppM ``Morew.DCP.ConstraintDerivation.transport #[proof, equivalence])
  let objective ← if manual.objective?.isSome then
      mkAppM ``Morew.DCP.Derivation.restrict
        #[manuals[0]!.derivation, inferred.manualSubsets[0]!, inferred.domain.convexity]
    else do
      let curvature := match presentation.sense with
        | .minimize => Morew.DCP.Curvature.convex
        | .maximize => Morew.DCP.Curvature.concave
      checkAt presentation.objective m!"objective" do
        match ← session.derive presentation.objective inferred.domain curvature with
        | .ok result => pure result
        | .error error =>
          if error.reason.hasTag (· == `morew.dcp.domainEvidence) then throwError error.reason
          throwError m!"{error.reason}\nSupply an objective certificate with `dcp using ...`."
  let (table, feasibleIff) ← assembleRows input inferred.domain.domain
    (presentation.constraints.map (·.predicate)) rows
  let sense := mkConst <| match presentation.sense with
    | .minimize => ``Morew.ObjectiveSense.minimize
    | .maximize => ``Morew.ObjectiveSense.maximize
  let builder ← mkAppM ``Morew.DCP.Form.ofRows #[canonical, sense, inferred.domain.domain,
    inferred.domain.convexity]
  -- The row count is known. Let the kernel check the remaining arguments
  -- without unfolding a large objective or traversing the nested domain again.
  let form ← instantiateMVars (mkAppN builder
    #[objective, mkNatLit rows.size, table, feasibleIff, inferred.included])
  let expected ← mkAppM ``Morew.DCP.Form #[canonical]
  unless (← isDefEq (← inferType form) expected) && (← Morew.Elab.Evidence.complete form) do
    throwError "DCP form contains incomplete evidence or does not represent the exact original problem"
  let data ← mkAppM ``Morew.DCP.Form.data #[form]
  unless ← isDefEq (← mkAppM ``Morew.DCP.Data.sense #[data]) sense do
    throwError "DCP form changed the recorded objective sense"
  checkWithKernel form
  return form

private meta def buildFormCore (presentation : PresentationState)
    (manual : ManualCertificates) (config? : Option Config) :
    FormM Expr := do
  for expression in #[presentation.domainType, presentation.valueType, presentation.objective] ++
      presentation.binders.map (·.type) do
    unless ← Morew.Elab.Evidence.complete expression do
      throwError "typed presentation contains unresolved terms or proof placeholders"
  unless manual.constraints.isEmpty || manual.constraints.size == presentation.constraints.size do
    throwError "explicit constraint certificate count does not match the typed presentation"
  unless ← isDefEq presentation.valueType q(ℝ) do
    throwError "DCP forms require a real-valued objective"
  let predicateType ← mkArrow presentation.domainType q(Prop)
  for entry in presentation.constraints do
    inConstraint entry do
      unless ← Morew.Elab.Evidence.complete entry.predicate do
        throwError "typed predicate contains unresolved terms or proof placeholders"
      let type ← inferType entry.predicate
      unless ← isDefEq type predicateType do
        throwError "predicate has type{indentExpr type}\nbut expected{indentExpr predicateType}"
  let canonical ← presentation.canonicalProblem
  let session ← AnalysisContext.create config? manual.domain?.isSome
  try
    let instances ← presentationFiniteInstances presentation
    State.withInstances `_dcpFinite instances do
      -- Choose once. Failure inside form construction must not select different algebra.
      let (dataType, publicDataType) ← selectFormDataTypes presentation.domainType
      let args := dataType.getAppArgs
      let form ← State.withInstances `_dcpFormAlgebra
        [q(inferInstance : AddCommGroup ℝ), q(inferInstance : Module ℝ ℝ),
          args[1]!, args[2]!, args[3]!] <|
        buildWithAlgebra presentation manual session canonical
      if ← session.exhausted then
        throwThe Expr.Error (← session.limitError presentation.objective)
      if dataType == publicDataType then return form
      let publicType ← mkAppOptM ``Morew.DCP.Form
        ((publicDataType.getAppArgs.map some).push (some canonical))
      let form ← mkAppOptM ``id #[some publicType, some form]
      checkWithKernel form
      return form
  finally session.traceWork

/-- Build a kernel-checked DCP form without changing the original objective or feasibility.
Explicit evidence must match the exact source, and its domain must contain every originally
feasible point. Caller state is preserved. -/
meta def buildForm (presentation : PresentationState) (manual : ManualCertificates := {})
    (config? : Option Config := none) :
    MetaM (Except Expr.Error Expr) :=
  State.withIsolatedMVars do
    try
      return (← (buildFormCore presentation manual config?).run).mapError fun error =>
        { error with reason := m!"DCP form: {error.reason}" }
    catch error =>
      if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
      return .error {
        expression := presentation.objective
        reason := ← addMessageContext m!"DCP form: {error.toMessageData}" }

end Morew.Elab.DCP
