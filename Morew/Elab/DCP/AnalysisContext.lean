/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.Context
public meta import Morew.Elab.DCP.Evidence.DomainFacts

/-! Work accounting, domain facts and active compositions shared by one DCP analysis. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta
open Morew.DCP (Curvature)

namespace Check

/-- Operations sharing one analysis budget. -/
meta inductive WorkKind where
  /-- Recursive expression analysis. -/
  | expression
  /-- Atom discovery and matching. -/
  | atom
  /-- Domain and range evidence search. -/
  | evidence
  /-- Constraint and domain assembly. -/
  | constraint

/-- Internal checker computations carrying source-aware failures. -/
meta abbrev CheckM := ExceptT Expr.Error MetaM

/-- Reject a source expression with its elaboration context. -/
meta def reject (expression : Expr) (reason : MessageData) : CheckM α := do
  throwThe Expr.Error { expression, reason := (← addMessageContext
    m!"cannot certify DCP expression {expression}: {reason}") }

end Check

open Check (CheckM WorkKind reject)

private meta structure Work where
  expression : Nat := 0
  atom : Nat := 0
  evidence : Nat := 0
  constraint : Nat := 0

private meta def Work.total (steps : Work) : Nat :=
  steps.expression + steps.atom + steps.evidence + steps.constraint

private meta def Work.charge (steps : Work) (count : Nat) : WorkKind → Work
  | .expression => { steps with expression := steps.expression + count }
  | .atom => { steps with atom := steps.atom + count }
  | .evidence => { steps with evidence := steps.evidence + count }
  | .constraint => { steps with constraint := steps.constraint + count }

private meta structure WorkState where
  steps : Work := {}
  denied : Bool := false
  active : Array (Expr × Curvature) := #[]
  guards? : Option Evidence.Search.DomainFacts := none

initialize registerTraceClass `morew.dcp.analysis

/-- Resource accounting shared by expression, constraint, and domain analysis. -/
meta structure AnalysisContext where
  /-- Limits for this analysis. -/
  config : Config
  /-- Whether the caller has already supplied a certified evaluation domain. -/
  hasSuppliedDomain : Bool := false
  private state : IO.Ref WorkState
  private finiteInventory : DomainFiniteInventory

/-- Start an analysis whose failed alternatives retain their consumed resources. -/
meta def AnalysisContext.create (config? : Option Config := none)
    (hasSuppliedDomain : Bool := false) : MetaM AnalysisContext := do
  let config := config?.getD (Config.ofOptions (← getOptions))
  return {
    config, hasSuppliedDomain
    state := ← IO.mkRef {}
    finiteInventory := ← DomainFiniteInventory.create }

/-- Read the finite-index evidence used by a domain in this analysis. -/
meta def AnalysisContext.finiteInstances (session : AnalysisContext) (domain : Expr) :
    MetaM (Array Expr) :=
  session.finiteInventory.finiteInstances domain

/-- Use only the index belonging to the current evaluation domain. -/
meta def AnalysisContext.domainFacts? (session : AnalysisContext) (domain : Expr) :
    MetaM (Option Evidence.Search.DomainFacts) := do
  return (← session.state.get).guards?.filter (·.domain == domain)

/-- Index each independently admitted guard, resetting on a change of domain. -/
meta def AnalysisContext.intersectDomain (session : AnalysisContext) (left right : Expr) :
    MetaM Expr := do
  let domain ← session.finiteInventory.intersect left right
  if domain.hasMVar then return domain
  let guards := (← session.domainFacts? left).getD
    { domain := left, hasBase := !left.isAppOf ``Set.univ }
  let guards ← guards.admit domain right
  session.state.modify fun state => { state with guards? := some guards }
  return domain

/-- Project an exact guard from membership in this domain. -/
meta def AnalysisContext.guardProjection? (session : AnalysisContext)
    (domain source target : Expr) : MetaM (Option Expr) := do
  let some guards ← session.domainFacts? domain | return none
  guards.projection? source target

/-- The remaining shared work units for this analysis. -/
meta def AnalysisContext.remaining (session : AnalysisContext) : MetaM Nat :=
  return session.config.maxWork - (← session.state.get).steps.total

/-- Charge an internal analysis operation without exposing mutable session state. -/
meta def Check.charge (session : AnalysisContext) (phase : WorkKind)
    (count : Nat := 1) : MetaM Bool := do
  let state ← session.state.get
  if state.steps.total + count > session.config.maxWork then
    session.state.set { state with denied := true }
    return false
  session.state.set { state with steps := state.steps.charge count phase }
  return true

/-- Charge one constraint operation, returning false when the shared limit is exhausted. -/
meta def AnalysisContext.spend (session : AnalysisContext) : MetaM Bool :=
  Check.charge session .constraint

/-- Report an operation that exceeded the work allowance without consuming another step. -/
meta def AnalysisContext.exhausted (session : AnalysisContext) : MetaM Bool := do
  return (← session.state.get).denied

/-- Report work per analysis phase. -/
meta def AnalysisContext.traceWork (session : AnalysisContext) : MetaM Unit := do
  if ← isTracingEnabledFor `morew.dcp.analysis then
    let work := (← session.state.get).steps
    trace[morew.dcp.analysis]
      "{work.total}/{session.config.maxWork} (nodes {work.expression}, \
      matches {work.atom}, evidence {work.evidence}, constraints {work.constraint})"

private meta def stepLimitTag : Name := `morew.dcp.stepLimit

/-- Render the reason evidence search stopped, preserving resource diagnostics. -/
meta def AnalysisContext.evidenceFailure (session : AnalysisContext) :
    Evidence.Failure → MessageData
  | .unavailable => m!"no applicable evidence"
  | .steps => .tagged stepLimitTag
    m!"exhausted morew.dcp.maxWork (limit {session.config.maxWork})"
  | .depth => m!"exhausted the DCP evidence recursion limit"

/-- Report a denied operation uniformly, including during guard admission. -/
meta def AnalysisContext.limitError (session : AnalysisContext) (source : Expr) :
    MetaM Expr.Error := do
  let reason ← addMessageContext m!"DCP analysis {session.evidenceFailure .steps}"
  return { expression := source, reason }

/-- Track active compositions and remove the marker on every exit. -/
meta def AnalysisContext.withActive (session : AnalysisContext) (original : Expr) (required : Curvature)
    (action : CheckM α) : CheckM α := do
  let state ← session.state.get
  if state.active.any (fun (e, c) => e == original && c == required) then
    reject original (.tagged `morew.dcp.cycle "cyclic atom composition")
  session.state.modify fun state => { state with active := state.active.push (original, required) }
  try action
  finally
    session.state.modify fun state => { state with active := state.active.pop }

end Morew.Elab.DCP
