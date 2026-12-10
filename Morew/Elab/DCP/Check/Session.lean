/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.Check.Context
public meta import Morew.Elab.DCP.Evidence
public meta import Morew.Elab.DCP.Reduction

/-! Analysis accounting, scoped caches, and rollback for DCP checking. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

namespace Check

/-- Internal search phases sharing one analysis budget. -/
meta inductive SearchPhase where
  /-- Recursive expression analysis. -/
  | expression
  /-- Atom discovery and matching. -/
  | atom
  /-- Domain and range evidence search. -/
  | evidence
  /-- Constraint and domain assembly. -/
  | constraint

end Check

open Check (SearchPhase)

private meta structure SearchSteps where
  expression : Nat := 0
  atom : Nat := 0
  evidence : Nat := 0
  constraint : Nat := 0

private meta def SearchSteps.total (steps : SearchSteps) : Nat :=
  steps.expression + steps.atom + steps.evidence + steps.constraint

private meta def SearchSteps.charge (steps : SearchSteps) (count : Nat) : SearchPhase → SearchSteps
  | .expression => { steps with expression := steps.expression + count }
  | .atom => { steps with atom := steps.atom + count }
  | .evidence => { steps with evidence := steps.evidence + count }
  | .constraint => { steps with constraint := steps.constraint + count }

private meta structure Session where
  steps : SearchSteps := {}
  denials : Nat := 0
  deferredConstants : Nat := 0
  active : Array (Expr × Curvature) := #[]
  pointwiseTheorems? : Option SimpTheorems := none

initialize registerTraceClass `morew.dcp.search

/-- Resource accounting shared by expression, constraint, and domain analysis. -/
meta structure AnalysisSession where
  /-- Limits for this analysis. -/
  config : Config
  /-- The caller's checked evidence provider. -/
  evidence : EvidenceProvider
  private state : IO.Ref Session
  private reduction : Reduction
  private finiteInventory : DomainFiniteInventory

/-- Start an analysis whose failed alternatives retain their consumed resources. -/
meta def AnalysisSession.create (config? : Option Config := none)
    (evidence : EvidenceProvider := {}) : MetaM AnalysisSession := do
  let config := config?.getD (Config.ofOptions (← getOptions))
  return {
    config, evidence
    state := ← IO.mkRef {}
    reduction := ← Reduction.create config.expansion
    finiteInventory := ← DomainFiniteInventory.create }

/-- Read the finite-index evidence used by a domain in this analysis. -/
meta def AnalysisSession.finiteInstances (session : AnalysisSession) (domain : Expr) :
    MetaM (Array Expr) :=
  session.finiteInventory.finiteInstances domain

/-- Read the fixed simp theorems for scalar coordinates of pointwise constraints. -/
meta def AnalysisSession.pointwiseTheorems (session : AnalysisSession) : MetaM SimpTheorems := do
  if let some theorems := (← session.state.get).pointwiseTheorems? then return theorems
  let mut theorems : SimpTheorems := {}
  for name in #[``Pi.zero_apply, ``Pi.one_apply, ``Pi.ofNat_apply, ``Pi.natCast_apply, ``Pi.intCast_apply,
      ``Pi.neg_apply, ``Pi.inv_apply, ``Pi.add_apply, ``Pi.sub_apply, ``Pi.mul_apply, ``Pi.div_apply,
      ``Pi.pow_apply, ``Pi.smul_apply, ``Pi.smul_apply'] do
    theorems ← theorems.addConst name
  session.state.modify fun state => { state with pointwiseTheorems? := some theorems }
  return theorems

/-- Form a canonical domain intersection while sharing its finite-index inventory. -/
meta def AnalysisSession.intersectDomain (session : AnalysisSession) (left right : Expr) :
    MetaM Expr :=
  session.finiteInventory.intersect left right

/-- The remaining shared search steps for this analysis. -/
meta def AnalysisSession.remaining (session : AnalysisSession) : MetaM Nat :=
  return session.config.maxSearchSteps - (← session.state.get).steps.total

/-- Charge an internal search phase without exposing mutable session state. -/
meta def Check.charge (session : AnalysisSession) (phase : SearchPhase)
    (count : Nat := 1) : MetaM Bool := do
  let state ← session.state.get
  if state.steps.total + count > session.config.maxSearchSteps then
    session.state.set { state with denials := state.denials + 1 }
    return false
  session.state.set { state with steps := state.steps.charge count phase }
  return true

/-- Charge one constraint search step, returning false when the shared limit is exhausted. -/
meta def AnalysisSession.spend (session : AnalysisSession) : MetaM Bool :=
  Check.charge session .constraint

/-- Report search-budget exhaustion without consuming another step. -/
meta def AnalysisSession.exhausted (session : AnalysisSession) : MetaM Bool := do
  return (← session.remaining) == 0

/-- Trace the combined search cost, including failed alternatives. -/
meta def AnalysisSession.traceSearch (session : AnalysisSession) : MetaM Unit := do
  if ← isTracingEnabledFor `morew.dcp.search then
    let state ← session.state.get
    let steps := state.steps
    let expansion ← session.reduction.session.get
    trace[morew.dcp.search]
      "{steps.total}/{session.config.maxSearchSteps} steps \
      (expression {steps.expression}, atom {steps.atom}, evidence {steps.evidence}, \
      constraint {steps.constraint}), {state.denials} denied; \
      {expansion.steps} helper unfoldings, {expansion.nodes} expansion nodes"

/-- Render the reason evidence search stopped, preserving resource diagnostics. -/
meta def AnalysisSession.evidenceFailure (session : AnalysisSession) :
    Evidence.Failure → MessageData
  | .unavailable => m!"no applicable evidence"
  | .steps => m!"exhausted morew.dcp.maxSearchSteps (limit {session.config.maxSearchSteps})"
  | .depth => m!"exhausted the DCP evidence recursion limit"
  | .heartbeats => m!"exhausted the local DCP evidence heartbeat limit"

/-- Reduce source structure through this analysis's shared expansion accounting. -/
meta def AnalysisSession.reduce (session : AnalysisSession) (point expression : Expr)
    (preserveLets : Bool := true) : MetaM Expr :=
  session.reduction.reduce point expression preserveLets

namespace Check

/-- Internal lazy source of checked output-range facts. -/
meta structure RangeProducer where
  /-- Whether the producer can still supply a fact. -/
  mayHaveFact : MetaM Bool
  /-- Visit facts until the caller proves its obligation. -/
  use : (Expr → MetaM (Option Expr)) → MetaM (Option Expr)
  /-- Read the first fact without charging a search step. The caller charges on use. -/
  first? : MetaM (Option Expr) := pure none
  /-- Offer stable certificates only for accepted functions. Use the same stability
  contract as `Evidence.CheckedRanges`. -/
  useRelevant : Evidence.CheckedRanges := fun _ _ _ => pure none

/-- Optional lazy range evidence retained by a checked expression. -/
meta abbrev OutputRanges := Option RangeProducer

/-- Visit the left producer before the right producer. -/
meta def OutputRanges.join : OutputRanges → OutputRanges → OutputRanges
  | none, right => right
  | left, none => left
  | some left, some right => some {
    mayHaveFact := do if ← left.mayHaveFact then pure true else right.mayHaveFact
    first? := do if let some proof ← left.first? then pure (some proof) else right.first?
    use := fun use => do
      if let some proof ← left.use use then return some proof
      right.use use
    useRelevant := fun proceed specialize use => do
      if let some proof ← left.useRelevant proceed specialize use then return some proof
      unless ← proceed do return none
      right.useRelevant proceed specialize use }

/-- Test whether any lazy range facts remain available. -/
meta def OutputRanges.mayHaveFact : OutputRanges → MetaM Bool
  | none => pure false
  | some provide => provide.mayHaveFact

/-- Read at most one range fact for an exact match. -/
meta def OutputRanges.first? : OutputRanges → MetaM (Option Expr)
  | none => pure none
  | some provide => provide.first?

/-- Consume range facts until an obligation is proved. -/
meta def OutputRanges.prove (ranges : OutputRanges) (use : Expr → MetaM (Option Expr)) :
    MetaM (Option Expr) :=
  match ranges with
  | none => pure none
  | some provide => provide.use use

/-- Generate a bound range in its original scope, then consume its closed proof
in the caller context, which may contain additional hypotheses. -/
meta def OutputRanges.bind (ranges : OutputRanges) (close : Expr → MetaM Expr) :
    MetaM OutputRanges := do
  let some provide := ranges | return none
  let context ← getLCtx
  let instances ← getLocalInstances
  return some {
    mayHaveFact := withLCtx context instances provide.mayHaveFact
    first? := withLCtx context instances do
      let some proof ← provide.first? | return none
      return some (← close proof)
    use := fun use => do
      let caller ← getLCtx
      let callerInstances ← getLocalInstances
      withLCtx context instances <| provide.use fun proof => do
        let proof ← close proof
        withLCtx caller callerInstances (use proof)
    useRelevant := fun proceed specialize use => do
      let caller ← getLCtx
      let callerInstances ← getLocalInstances
      withLCtx context instances <| provide.useRelevant proceed
        (fun function => do
          let function ← close function
          withLCtx caller callerInstances (specialize function))
        (fun specializations proof => do
          let proof ← close proof
          withLCtx caller callerInstances (use specializations proof)) }

/-- Internal checked expression together with lazy ranges and scheduling information. -/
meta structure Result where
  /-- Certificate for the exact source expression. -/
  derivation : Expr
  /-- Deferred range facts available to enclosing compositions. -/
  ranges : OutputRanges := none
  /-- A constant or successful non-expanding affine probe; used only to schedule later probes. -/
  directlyAffine : Bool := false

private meta structure CachedDerivation where
  curvature : Curvature
  allowConstantInputs : Bool
  result : Result

/-- Internal scope and scheduling context for recursive checking. -/
meta structure Context where
  /-- Fixed evaluation domain for this derivation. -/
  domain : DomainContext
  /-- Persistent analysis accounting. -/
  session : AnalysisSession
  /-- Reduction policy, including the current helper's provenance. -/
  reduction : Reduction
  private memo : IO.Ref (PersistentExprMap (List CachedDerivation))
  /-- Finite-index evidence exposed by helper expansion. -/
  finiteInstances : List Expr := []
  /-- Whether the constant-input composition phase is enabled. -/
  allowConstantInputs : Bool := true
  /-- An ancestor already probed this additive suffix for affineness. -/
  skipCompoundAffine : Bool := false

/-- Enter a binder with a fresh memo and affine-probe scope. -/
meta def Context.enterBinder (ctx : Context) : MetaM Context :=
  return { ctx with memo := ← IO.mkRef {}, skipCompoundAffine := false }

/-- Enter an expanded helper while retaining shared accounting and finite evidence. -/
meta def Context.enterHelper (ctx : Context) (helper : Expr) (instances : List Expr) : Context :=
  { ctx with
    skipCompoundAffine := false
    reduction := { ctx.reduction with helper? := some helper }
    finiteInstances := (ctx.finiteInstances ++ instances).eraseDups }

/-- Select the constant-input composition phase without changing the memo. -/
meta def Context.withConstantInputs (ctx : Context) (allow : Bool) : Context :=
  { ctx with allowConstantInputs := allow }

/-- Set the additive-suffix scheduling hint without changing the memo. -/
meta def Context.withSkipCompoundAffine (ctx : Context) (skip : Bool) : Context :=
  { ctx with skipCompoundAffine := skip }

/-- Internal checker computations carrying source-aware failures. -/
meta abbrev CheckM := ExceptT Expr.Error MetaM

/-- Reject a source expression with its elaboration context. -/
meta def reject (expression : Expr) (reason : MessageData) : CheckM α := do
  throwThe Expr.Error { expression, reason := (← addMessageContext
    m!"cannot certify DCP expression {expression}: {reason}") }

/-- Charge one internal search step or report exhaustion. -/
meta def tick (ctx : Context) (expression : Expr)
    (phase : SearchPhase := .expression) : CheckM Unit := do
  unless ← charge ctx.session phase do
    reject expression m!"exhausted morew.dcp.maxSearchSteps (limit {ctx.session.config.maxSearchSteps})"

/-- Record a composition that may need the constant-input phase. -/
meta def Context.deferConstantInputs (ctx : Context) : MetaM Unit :=
  ctx.session.state.modify fun state => { state with deferredConstants := state.deferredConstants + 1 }

/-- Read the constant-input retry marker. -/
meta def Context.constantMarker (ctx : Context) : MetaM Nat :=
  return (← ctx.session.state.get).deferredConstants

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

/-- Create the internal checker context for one fixed domain. -/
meta def Context.create (session : AnalysisSession) (domain : DomainContext) :
    MetaM Context :=
  return { domain, session, reduction := session.reduction, memo := ← IO.mkRef {} }

/-- Reuse a derivation only when no per-occurrence helper costs are bypassed. -/
meta def Context.memoize (ctx : Context) (original : Expr) (required : Curvature)
    (selection? : Option AtomSelection) (action : CheckM Result) : CheckM Result := do
  if selection?.isSome || ctx.reduction.helper?.isSome then return ← action
  let previous := ((← ctx.memo.get).find? original).getD []
  if let some cached := previous.find? fun entry =>
      entry.curvature == required && (!entry.allowConstantInputs || ctx.allowConstantInputs) then
    return cached.result
  let before ← ctx.reduction.session.get
  let result ← action
  let after ← ctx.reduction.session.get
  if before.steps == after.steps && before.nodes == after.nodes then
    ctx.memo.modify fun memo => memo.insert original
      (⟨required, ctx.allowConstantInputs, result⟩ :: (memo.find? original).getD [])
  return result

/-- Track active compositions and remove the marker on every exit. -/
meta def Context.withActive (ctx : Context) (original : Expr) (required : Curvature)
    (action : CheckM α) : CheckM α := do
  let state ← ctx.session.state.get
  if state.active.any (fun (e, c) => e == original && c == required) then
    reject original "cyclic atom composition"
  ctx.session.state.modify fun state => { state with active := state.active.push (original, required) }
  try action
  finally
    ctx.session.state.modify fun state => { state with active := state.active.pop }

/-- Read a marker for denied budget charges without exposing mutable accounting. -/
meta def denialMarker (session : AnalysisSession) : MetaM Nat :=
  return (← session.state.get).denials

/-- Run a derivation with isolated proof state and persistent budget diagnostics. -/
meta def runDerivation (session : AnalysisSession) (source : Expr)
    (action : CheckM Expr) : MetaM (Except Expr.Error Expr) := do
  if ← session.exhausted then
    let reason ← addMessageContext
      m!"cannot certify DCP expression {source}: {session.evidenceFailure .steps}"
    return .error { expression := source, reason }
  State.withIsolatedMVars do
    let denials := (← session.state.get).denials
    let result ← action.runCatching source
    if let .error error := result then
      if (← session.state.get).denials > denials then
        let reason ← addMessageContext
          m!"cannot certify DCP expression {source}: {session.evidenceFailure .steps}"
        return .error { error with reason }
    return result

end Check

end Morew.Elab.DCP
