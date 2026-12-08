/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Basic
public meta import Morew.Elab.DCP.Domain
public meta import Morew.Elab.Cone.Space
public meta import Morew.Elab.Reformulation.Presentation
public meta import Morew.Elab.Rewrite.Decomposition

/-! Assemble a DCP form for an exact typed presentation. Named constraints remain
whole rows; auxiliary domain guards neither replace nor add original constraints. -/

public section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Reformulation Rewrite

/-- Optional complete certificates for the exact objective and named predicates. -/
meta structure ManualCertificates where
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

private meta def checkManual (input source certificate : Expr) (kind : Name)
    (label : MessageData) : MetaM Domain.Manual := do
  unless ← Morew.Elab.Evidence.complete certificate do
    throwError "{label}: explicit certificate contains unresolved terms or placeholders"
  let expected ← mkAppM kind #[source]
  unless ← isDefEq (← inferType certificate) expected do
    throwError "{label}: explicit certificate does not match the exact source, objective sense, or decision algebra; expected {expected}"
  checkWithKernel certificate
  let domain ← mkAppM (kind ++ `domain) #[certificate]
  let convexity ← mkAppM (kind ++ `domain_convex) #[certificate]
  let derivation ← mkAppM (kind ++ `derivation) #[certificate]
  unless ← isDefEq (← inferType domain) (← mkAppM ``Set #[input]) do
    throwError "{label}: explicit domain has the wrong decision space"
  return { domain := { domain, convexity }, derivation, source, label }

private meta def assembleRows (input domain : Expr) (predicates proofs : Array Expr) :
    MetaM (Expr × Expr) := do
  let rowType ← mkAppM ``Morew.DCP.Row #[input, domain]
  let empty ← withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit 0]) fun i => do
    mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[some rowType, some i])
  withLocalDeclD `point input fun point => do
    let mut table := empty
    let mut proof ← mkAppM ``emptyRows #[domain, point]
    let mut tail := []
    for (predicate, derivation) in (predicates.zip proofs).toList.reverse do
      let row ← mkAppM ``Morew.DCP.Row.mk #[predicate, derivation]
      let head := mkApp predicate point
      let split ← mkAppM ``consRows #[row, table, point]
      let paired ← mkAppM ``and_congr #[mkApp (mkConst ``Iff.rfl) head, proof]
      let joined ← Decomposition.appendIff [head] tail
      proof ← mkAppM ``Iff.trans #[split, ← mkAppM ``Iff.trans #[paired, joined]]
      let motive ← withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit (tail.length + 1)]) fun i =>
        mkLambdaFVars #[i] rowType
      table ← mkAppOptM ``Fin.cons
        #[some (mkNatLit tail.length), some motive, some row, some table]
      tail := head :: tail
    return (table, ← mkLambdaFVars #[point] proof)

private meta def buildWithAlgebra (presentation : PresentationState)
    (manual : ManualCertificates) (session : AnalysisSession) (canonical : Expr) : MetaM Expr := do
  let input := presentation.domainType
  let feasible ← mkAppM ``Morew.Problem.feasible #[canonical]
  let mut manuals : Array Domain.Manual := #[]
  if let some certificate := manual.objective? then
    let kind := match presentation.sense with
      | .minimize => ``Morew.DCP.CertifiedMin
      | .maximize => ``Morew.DCP.CertifiedMax
    manuals := manuals.push (← checkManual input presentation.objective certificate kind m!"objective")
  let mut manualIndices := #[]
  -- Validate every explicit certificate before inference starts.
  for index in [:presentation.constraints.size] do
    let entry := presentation.constraints[index]!
    if let some certificate := (manual.constraints[index]?).getD none then
      manualIndices := manualIndices.push (some manuals.size)
      manuals := manuals.push (← checkManual input entry.predicate certificate
        ``Morew.DCP.CertifiedConstraint m!"constraint `{entry.name}`")
    else manualIndices := manualIndices.push none
  let mut guards : Array Domain.Guard := #[]
  let mut blocks : Array Block := #[]
  for index in [:presentation.constraints.size] do
    let entry := presentation.constraints[index]!
    let decomposition ← match ← session.decomposeConstraint entry.predicate with
      | .ok result => pure result
      | .error error => throwError "constraint `{entry.name}`: {error.reason}"
    let projections ← withLocalDeclD `point input fun point =>
      withLocalDeclD `feasible (mkApp feasible point) fun hypothesis => do
        let originals ← Decomposition.conjunctionParts presentation.constraints.size hypothesis
        let split ← mkAppM ``Iff.mp #[mkApp decomposition.equivalence point, originals[index]!]
        let parts ← Decomposition.conjunctionParts decomposition.predicates.size split
        parts.mapM (mkLambdaFVars #[point, hypothesis])
    let start := guards.size
    for (predicate, included) in decomposition.predicates.zip projections do
      guards := guards.push {
        predicate, included, label := entry.name
        required := manualIndices[index]!.isNone }
    let mut manualGuard? := none
    if let some manualIndex := manualIndices[index]! then
      let included ← withLocalDeclD `point input fun point =>
        withLocalDeclD `feasible (mkApp feasible point) fun hypothesis => do
          let originals ← Decomposition.conjunctionParts presentation.constraints.size hypothesis
          mkLambdaFVars #[point, hypothesis] originals[index]!
      manualGuard? := some guards.size
      guards := guards.push {
        predicate := entry.predicate, included
        label := entry.name, manual? := some manualIndex }
    blocks := blocks.push { decomposition, start, manualGuard? }
  let inferred ← match ← Domain.infer session input feasible guards manuals with
    | .ok result => pure result
    | .error error => throwError error.reason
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
      match ← session.derive presentation.objective inferred.domain curvature with
      | .ok result => pure result
      | .error error => throwError "objective: {error.reason}"
  let (table, feasibleIff) ← assembleRows input inferred.domain.domain
    (presentation.constraints.map (·.predicate)) rows
  let sense := mkConst <| match presentation.sense with
    | .minimize => ``Morew.ObjectiveSense.minimize
    | .maximize => ``Morew.ObjectiveSense.maximize
  let form ← mkAppM ``Morew.DCP.Form.ofRows #[canonical, sense, inferred.domain.domain,
    inferred.domain.convexity, objective, table, feasibleIff, inferred.included]
  let form ← instantiateMVars form
  let expected ← mkAppM ``Morew.DCP.Form #[canonical]
  unless (← isDefEq (← inferType form) expected) && (← Morew.Elab.Evidence.complete form) do
    throwError "DCP form contains incomplete evidence or does not represent the exact original problem"
  let data ← mkAppM ``Morew.DCP.Form.data #[form]
  unless ← isDefEq (← mkAppM ``Morew.DCP.Data.sense #[data]) sense do
    throwError "DCP form changed the recorded objective sense"
  checkWithKernel form
  return form

private meta def buildFormCore (presentation : PresentationState)
    (manual : ManualCertificates) (config? : Option Config) (evidence : EvidenceProvider) :
    MetaM Expr := do
  for expression in #[presentation.domainType, presentation.valueType, presentation.objective] ++
      presentation.binders.map (·.type) ++ presentation.constraints.map (·.predicate) do
    unless ← Morew.Elab.Evidence.complete expression do
      throwError "typed presentation contains unresolved terms or proof placeholders"
  unless manual.constraints.isEmpty || manual.constraints.size == presentation.constraints.size do
    throwError "explicit constraint certificate count does not match the typed presentation"
  unless ← isDefEq presentation.valueType q(ℝ) do
    throwError "DCP forms require a real-valued objective"
  let canonical ← presentation.canonicalProblem
  let session ← AnalysisSession.create config? evidence
  let sources := #[presentation.objective] ++ presentation.constraints.map (·.predicate)
  let instances := (← sources.flatMapM Expr.sourceFiniteInstancesSyntax).toList.eraseDups
  State.withInstances `_dcpFinite instances do
    -- Choose once. Failure inside form construction must not select different algebra.
    let dataType ← try
        Cone.Space.withCanonicalDomain presentation.domainType <|
          mkAppOptM ``Morew.DCP.Data #[some presentation.domainType, none, none, none]
      catch error =>
        if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
        mkAppOptM ``Morew.DCP.Data #[some presentation.domainType, none, none, none]
    let dataType ← whnf dataType
    unless dataType.isAppOfArity ``Morew.DCP.Data 4 do
      throwError "could not recover the selected finite-dimensional decision algebra"
    let args := dataType.getAppArgs
    State.withInstances `_dcpFormAlgebra
      [q(inferInstance : AddCommGroup ℝ), q(inferInstance : Module ℝ ℝ),
        args[1]!, args[2]!, args[3]!] <|
      buildWithAlgebra presentation manual session canonical

/-- Build a kernel-checked DCP form without changing the original objective or feasibility.
All retries share one analysis budget. Explicit evidence must match the exact source,
and its domain must contain every originally feasible point. Caller state is preserved. -/
meta def buildForm (presentation : PresentationState) (manual : ManualCertificates := {})
    (config? : Option Config := none) (evidence : EvidenceProvider := {}) :
    MetaM (Except Expr.Error Expr) :=
  State.withIsolatedMVars do
    try return .ok (← buildFormCore presentation manual config? evidence)
    catch error =>
      if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
      return .error {
        expression := presentation.objective
        reason := ← addMessageContext m!"DCP form: {error.toMessageData}" }

end Morew.Elab.DCP
