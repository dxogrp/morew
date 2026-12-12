/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.Context
public meta import Morew.Elab.DCP.Evidence
public meta import Morew.Elab.DCP.Normalize

/-! A scoped graph of typed expressions and their certified curvature and range information. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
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

end Check

open Check (WorkKind)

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
  private state : IO.Ref WorkState
  private finiteInventory : DomainFiniteInventory

/-- Start an analysis whose failed alternatives retain their consumed resources. -/
meta def AnalysisContext.create (config? : Option Config := none) : MetaM AnalysisContext := do
  let config := config?.getD (Config.ofOptions (← getOptions))
  return {
    config
    state := ← IO.mkRef {}
    finiteInventory := ← DomainFiniteInventory.create }

/-- Read the finite-index evidence used by a domain in this analysis. -/
meta def AnalysisContext.finiteInstances (session : AnalysisContext) (domain : Expr) :
    MetaM (Array Expr) :=
  session.finiteInventory.finiteInstances domain

/-- Read the fixed simp theorems for scalar coordinates of pointwise constraints. -/
meta def AnalysisContext.pointwiseTheorems (_session : AnalysisContext) : MetaM SimpTheorems :=
  Evidence.Comparison.coordinateTheorems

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

namespace Check

/-- A deterministic rule application, materialized only for the selected proof. -/
meta structure Certificate where
  /-- Construct the derivation in the original local context. -/
  build : ExceptT Expr.Error MetaM Expr

/-- All range certificates proved by a child, closed over its own binders. -/
meta structure OutputRanges where
  /-- Range proofs with the binders needed to instantiate them. -/
  entries : Array Evidence.Search.Range := #[]

/-- Preserve every useful bound when two certified subexpressions are combined. -/
meta def OutputRanges.join (left right : OutputRanges) : OutputRanges :=
  if left.entries.isEmpty then right
  else if right.entries.isEmpty then left
  else Id.run do
    let mut seen : Std.HashSet (Expr × Nat) := {}
    let mut entries := #[]
    for entry in left.entries ++ right.entries do
      let key := (entry.proof, entry.arity)
      unless seen.contains key do
        seen := seen.insert key
        entries := entries.push entry
    return { entries }

/-- Close each proof over a sum index, membership, coordinate or local definition. -/
meta def OutputRanges.bind (ranges : OutputRanges) (close : Expr → MetaM Expr)
    (binder : Bool := true) : MetaM OutputRanges := do
  let entries ← ranges.entries.mapM fun r => do
    return { proof := ← close r.proof, arity := if binder then r.arity + 1 else r.arity
             : Evidence.Search.Range }
  return { entries }

/-- A certified expression and the established ranges available to parents. -/
meta structure Result where
  /-- Certificate for the exact source expression. -/
  derivation : Certificate
  /-- Checked range facts available to enclosing compositions. -/
  ranges : OutputRanges := {}

/-- Curvature summaries are local to a typed source and its binder scope. -/
private meta structure Summary (α : Type) where
  curvature : Curvature
  result : α

/-- A shared node retains the normalized expression and its actual type. -/
meta structure Node where
  /-- Normal form, including all typed operation instances. -/
  body : Expr
  /-- The type in the current local context. -/
  type : Expr

/-- One fixed domain with fresh tables at each binder boundary. -/
meta structure Context where
  /-- The fixed evaluation domain. -/
  domain : DomainContext
  /-- Accounting shared by all scopes. -/
  session : AnalysisContext
  /-- Independent local facts, collected once before examining any alternatives. -/
  parameters? : Option Evidence.Search.Facts
  private nodes : IO.Ref (ExprMap Node)
  private memo : IO.Ref (PersistentExprMap (List (Summary Result)))
  private failures : IO.Ref (ExprMap (List (Summary Expr.Error)))

/-- Create a new graph in the current binder scope. -/
meta def Context.create (session : AnalysisContext) (domain : DomainContext)
    (collect : Bool := true) : MetaM Context := do
  -- A primitive affine check has no graph. Defer its single possible
  -- side condition to the ordinary standalone evidence entry point.
  let parameters? ← if collect then do
      let action := Evidence.Search.collectFacts #[]
      let (facts, _) ← (action.run { charge := charge session .evidence }).run {}
      pure (some facts)
    else pure none
  return { domain, session, parameters?, nodes := ← IO.mkRef {}, memo := ← IO.mkRef {},
           failures := ← IO.mkRef {} }

/-- Scoped parameters and support assumptions cannot escape the binder. -/
meta def Context.enterBinder (ctx : Context) : MetaM Context :=
  Context.create ctx.session ctx.domain

/-- Internal checker computations carrying source-aware failures. -/
meta abbrev CheckM := ExceptT Expr.Error MetaM

/-- Reject a source expression with its elaboration context. -/
meta def reject (expression : Expr) (reason : MessageData) : CheckM α := do
  throwThe Expr.Error { expression, reason := (← addMessageContext
    m!"cannot certify DCP expression {expression}: {reason}") }

/-- Charge one analysis operation or report exhaustion. -/
meta def tick (ctx : Context) (expression : Expr)
    (phase : WorkKind := .expression) : CheckM Unit := do
  unless ← charge ctx.session phase do
    reject expression (ctx.session.evidenceFailure .steps)

/-- Intern normalized source nodes within the current binder and domain. -/
meta def Context.node (ctx : Context) (point original : Expr) : CheckM Node := do
  let nodes ← ctx.nodes.get
  if let some cached := nodes[original]? then return cached
  let body ← Normalize.reduce point original
  let node ← if let some existing := nodes[body]? then pure existing else do
    tick ctx body
    pure { body, type := ← inferType body : Node }
  ctx.nodes.set ((nodes.insert body node).insert original node)
  return node

/-- Capture ordinary elaboration failures while propagating resource exceptions. -/
meta def CheckM.runCatching (action : CheckM α) (expression : Expr) :
    MetaM (Except Expr.Error α) := do
  try action.run
  catch error =>
    if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
    return .error { expression, reason := (← addMessageContext error.toMessageData) }

/-- Isolate proof state and restore memo entries after a failed alternative. -/
meta def attempt (ctx : Context) (expression : Expr) (action : CheckM α) :
    CheckM (Except Expr.Error α) := do
  let saved ← ctx.memo.get
  let result ← liftM (m := MetaM) <| State.withIsolatedMVars (action.runCatching expression)
  if let .error _ := result then ctx.memo.set saved
  return result

/-- Compute a curvature once per shared node. An explicit selection applies
only at the root and must never read a result for a different rule. -/
meta def Context.memoize (ctx : Context) (body : Expr) (required : Curvature)
    (selection? : Option AtomSelection) (action : CheckM Result) : CheckM Result := do
  if selection?.isSome then return ← action
  let summaries := ((← ctx.memo.get).find? body).getD []
  if let some cached := summaries.find? (·.curvature == required) then return cached.result
  let failures := (← ctx.failures.get)[body]?.getD []
  if let some cached := failures.find? (·.curvature == required) then
    throwThe Expr.Error cached.result
  let result ← liftM (m := MetaM) action.run
  match result with
  | .ok summary =>
    ctx.memo.modify fun memo => memo.insert body
      (⟨required, summary⟩ :: (memo.find? body).getD [])
    return summary
  | .error error =>
    -- A failed child contains no proof declarations to roll back. Remember it
    -- across sibling rules, except when failure depended on the active path.
    unless (← ctx.session.exhausted) || error.reason.hasTag (· == `morew.dcp.cycle) do
      ctx.failures.modify fun memo => memo.insert body
        (⟨required, error⟩ :: memo[body]?.getD [])
    throwThe Expr.Error error

/-- Track active compositions and remove the marker on every exit. -/
meta def Context.withActive (ctx : Context) (original : Expr) (required : Curvature)
    (action : CheckM α) : CheckM α := do
  let state ← ctx.session.state.get
  if state.active.any (fun (e, c) => e == original && c == required) then
    reject original (.tagged `morew.dcp.cycle "cyclic atom composition")
  ctx.session.state.modify fun state => { state with active := state.active.push (original, required) }
  try action
  finally
    ctx.session.state.modify fun state => { state with active := state.active.pop }

/-- An incomplete analysis cannot return a certificate, even when one rule
succeeded before the work allowance was exhausted. -/
meta def runDerivation (session : AnalysisContext) (source : Expr)
    (action : CheckM Expr) : MetaM (Except Expr.Error Expr) :=
  State.withIsolatedMVars do
    let result ← action.runCatching source
    if ← session.exhausted then
      return .error (← session.limitError source)
    return result

end Check

end Morew.Elab.DCP
