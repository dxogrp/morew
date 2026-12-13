/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Elab.DCP.Form
public import Morew.Elab.Reformulation.Registry
public import Morew.Elab.Reformulation.Rows

/-! Certify the current presentation and retain its problem and recovery maps. -/

public meta section

namespace Morew.Elab.Reformulation

open Lean Lean.Meta Lean.Elab Lean.Elab.Command Lean.Elab.Term Qq

private def terminalDCPAdapter : TerminalAdapter :=
  TerminalAdapter.ofForm ``Morew.DCP.Form
    (formDescription := "DCP.Form") (description := "DCP")
    (formSuffix := `dcpForm) (propertySuffix := `isDCP)

private def elabDCPCertificate (term : Term) (expected : Expr) (label : String)
    (projection? : Option Expr := none) : TermElabM Expr :=
  withRef term do
    let args := expected.getAppArgs
    -- Match the form builder's real scalar and selected decision algebra.
    Morew.Elab.State.withInstances `_dcpManualAlgebra
      [q(inferInstance : AddCommGroup ℝ), q(inferInstance : Module ℝ ℝ),
        args[1]!, args[2]!] do
      -- Keep the exact expected type for overloads, dependent inputs and tactics.
      -- During unification a projected objective can otherwise unfold a finite
      -- sum all the way to its enumeration before comparing the functions.
      let elaborate (expected : Expr) : TermElabM Expr := do
        let proof ← elabTermEnsuringType term (some expected)
          (errorMsgHeader? := some s!"Invalid DCP certificate for {label}")
        synthesizeSyntheticMVarsNoPostponing
        if (← getThe Core.State).messages.hasErrors then throwAbortTerm
        let proof ← instantiateMVars proof
        unless ← Morew.Elab.Evidence.complete proof do
          throwError "DCP certificate for {label} contains unresolved terms or placeholders"
        return proof
      let saved ← Term.saveState
      let blocked ← IO.mkRef false
      try
        withCanUnfoldPred (fun cfg info => do
          if info.name == ``Finset.sum && cfg.transparency == .default then
            blocked.set true
            return false
          canUnfoldDefault cfg info) (elaborate expected)
      catch error =>
        if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat || !(← blocked.get) then
          throw error
        -- A proof may genuinely use the reduction of a sum, e.g. over Fin 0.
        -- Retry only if the first attempt actually blocked that reduction.
        let retry (type : Expr) := do
          saved.restore (restoreInfo := true)
          tryCatchRuntimeEx (some <$> elaborate type) fun ex => do
            unless ex.isMaxRecDepth do throw ex
            return none
        if let some proof ← retry expected then return proof
        -- A proof may itself use the projected objective. Comparing the two
        -- projections directly also avoids expanding the outer sum.
        if let some projection := projection? then
          if projection != expected.appArg! then
            if let some proof ← retry (mkApp expected.appFn! projection) then return proof
        saved.restore (restoreInfo := true)
        throwError "Invalid DCP certificate for {label}, expected {expected}"

private def elabManualCertificates (presentation : PresentationState)
    (domain? objective? : Option Term) (rows : Array (Nat × Term)) :
    TermElabM DCP.ManualCertificates := do
  if domain?.isNone && objective?.isNone && rows.isEmpty then return {}
  let predicates := rows.map fun (index, _) => presentation.constraints[index]!.predicate
  let (domainType, objectiveType, rowTypes) ← DCP.manualCertificateTypes presentation predicates
  let domain? ← domain?.mapM (elabDCPCertificate · domainType "evaluation domain")
  let objective? ← objective?.mapM
    (elabDCPCertificate · objectiveType "objective" (some presentation.objective))
  let mut constraints := Array.replicate presentation.constraints.size none
  for ((index, term), expected) in rows.zip rowTypes do
    let label := presentation.constraints[index]!.name
    let proof ← elabDCPCertificate term expected s!"constraint `{label}`"
    constraints := constraints.set! index (some proof)
  return { domain?, objective?, constraints }

private def materializeTerminalDCP (state : ReformState) (step : Syntax)
    (domain? objective? : Option Term) (rows : Array (Nat × Term)) : CommandElabM SurfaceStepResult :=
  runTermElabM fun sectionFVars => withRef step <| withoutErrToSorry do
    let context ← instantiateLCtxMVars (← getLCtx)
    withLCtx' context do
      let presentation := state.typed.presentation.replaceFVars state.sectionFVars sectionFVars
      let manual ← elabManualCertificates presentation domain? objective? rows
      let form ← match ← DCP.buildForm presentation manual with
        | .ok result => pure result
        | .error error => throwError error.reason
      let formName ← mkAuxDeclName (kind := `_terminalDCPForm)
      let stored ← mkAuxDefinitionFor formName form (zetaDelta := true) (compile := false)
      modifyEnv (addNoncomputable · formName)
      return {
        view := state.view
        semantic := state.semantic
        semanticDomainType := state.semanticDomainType
        primitiveCertificate := ← liftMacroM <| certificateReflTerm state.runner state.semantic
        simplifyExpLogTerms := state.simplifyExpLogTerms
        hasSubstitution := state.hasSubstitution
        liveCheckpointRows := state.liveCheckpointRows
        removedCheckpointRows := state.removedCheckpointRows
        normalizationLemmas := state.normalizationLemmas
        terminalForm? := some (terminalDCPAdapter, ← exactExpressionSyntax stored)
        status := .terminal
      }

/-- Elaborate terminal `dcp` with optional domain, objective, and named row certificates. -/
@[morew_reformulation_step Morew.dcpStep]
def elabDCP : StepHandler := fun state step => do
  let `(reformulationStep|
    dcp $[(domain := $domain:term)]? $[using $objective:term]?
      $clauses:dcpConstraintClause*) := step
    | throwUnsupportedSyntax
  let mut selected : Std.HashSet Nat := {}
  let mut rows := #[]
  for clause in clauses do
    let `(dcpConstraintClause| at $selector:ident using $proof:term) := clause
      | throwUnsupportedSyntax
    let index ← Rows.findConstraint state selector
    if selected.contains index then
      throwErrorAt selector "duplicate DCP constraint label `{selector.getId.eraseMacroScopes}`"
    selected := selected.insert index
    rows := rows.push (index, proof)
  return { nameRequests := #[], materialize := fun _ =>
    materializeTerminalDCP state step domain objective rows }

end Morew.Elab.Reformulation
