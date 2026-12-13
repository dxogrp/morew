/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.AnalysisContext
public meta import Morew.Elab.DCP.Normalize
public meta import Morew.Elab.State

/-! A scoped graph of typed expressions and their certified curvature and range information. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta
open Morew.DCP (Curvature)

namespace Check

/-- A deterministic rule application, materialized only for the selected proof. -/
meta structure Certificate where
  /-- Construct the derivation in the original local context. -/
  build : ExceptT Expr.Error MetaM Expr

/-- Curvature alone, the ranges of the selected rule, or ranges from all
applicable rules when the selected one did not discharge a parent obligation. -/
meta inductive RangeDemand where
  | none
  | selected
  | all
  deriving BEq

/-- Range certificates proved by a child, closed over its own binders. -/
meta structure OutputRanges where
  /-- Range proofs with the binders needed to instantiate them. -/
  entries : Array Evidence.Search.Range := #[]
  /-- A matching variant may still supply a missing bound. -/
  pending : Bool := false

/-- Preserve every useful bound when two certified subexpressions are combined. -/
meta def OutputRanges.join (left right : OutputRanges) : OutputRanges :=
  let pending := left.pending || right.pending
  if left.entries.isEmpty then { right with pending }
  else if right.entries.isEmpty then { left with pending }
  else Id.run do
    let mut seen : Std.HashSet (Expr × Nat) := {}
    let mut entries := #[]
    for entry in left.entries ++ right.entries do
      let key := (entry.proof, entry.arity)
      unless seen.contains key do
        seen := seen.insert key
        entries := entries.push entry
    return { entries, pending }

/-- Only domain-independent bounds can justify a fixed scalar's sign. -/
meta def OutputRanges.independentProofs (ranges : OutputRanges) : Array Expr :=
  ranges.entries.filterMap fun r => if r.independent then some r.proof else none

/-- Close a local definition without adding an index to the range. -/
meta def OutputRanges.closeLet (ranges : OutputRanges) (close : Expr → MetaM Expr) :
    MetaM OutputRanges := do
  let entries ← ranges.entries.mapM fun r => do
    return { r with proof := ← close r.proof }
  return { ranges with entries }

/-- A fact independent of the index or its support needs no specialization. -/
meta def OutputRanges.abstractBinder (ranges : OutputRanges) (x : Expr) : MetaM OutputRanges := do
  let entries ← ranges.entries.mapM fun r => do
    unless r.proof.containsFVar x.fvarId! do return r
    return { r with proof := ← mkLambdaFVars #[x] r.proof, arity := r.arity + 1 }
  return { ranges with entries }

/-- A certified expression and the established ranges available to parents. -/
meta structure Result where
  /-- Certificate for the exact source expression. -/
  derivation : Certificate
  /-- Checked range facts available to enclosing compositions. -/
  ranges : OutputRanges := {}

/-- Curvature summaries are local to a typed source and its binder scope. -/
private meta structure Summary (α : Type) where
  curvature : Curvature
  demand : RangeDemand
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
  /-- Which bounds the enclosing expression needs. -/
  demand : RangeDemand := .none
  private nodes : IO.Ref (ExprMap Node)
  private fixed : IO.Ref (PersistentExprMap OutputRanges)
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
           fixed := ← IO.mkRef {}, failures := ← IO.mkRef {} }

/-- Scoped parameters and support assumptions cannot escape the binder. -/
meta def Context.enterBinder (ctx : Context) : MetaM Context := do
  return { (← Context.create ctx.session ctx.domain) with demand := ctx.demand }

/-- Request at least the selected rule's ranges for a side condition. -/
meta def Context.withRanges (ctx : Context) : Context :=
  if ctx.demand == .none then { ctx with demand := .selected } else ctx

/-- Include the remaining applicable rules for an unmet side condition. -/
meta def Context.withAllRanges (ctx : Context) : Context :=
  { ctx with demand := .all }

/-- Charge one analysis operation or report exhaustion. -/
meta def tick (ctx : Context) (expression : Expr)
    (phase : WorkKind := .expression) : CheckM Unit := do
  unless ← charge ctx.session phase do
    reject expression (ctx.session.evidenceFailure .steps)

/-- Fixed leaves of an affine expression are shared within the current scope. -/
meta def Context.memoizeRanges (ctx : Context) (body : Expr) (compute : CheckM OutputRanges) :
    CheckM OutputRanges := do
  if ctx.demand == .none then return {}
  if let some ranges := (← ctx.fixed.get).find? body then
    unless ctx.demand == .all && ranges.pending do return ranges
  let ranges ← compute
  ctx.fixed.modify (·.insert body ranges)
  return ranges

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
  let fixed ← ctx.fixed.get
  let result ← liftM (m := MetaM) <| State.withIsolatedMVars (action.runCatching expression)
  if let .error _ := result then
    ctx.memo.set saved
    ctx.fixed.set fixed
  return result

/-- Reuse a summary with enough range information. An explicit selection
applies only at the root and must never read a result for a different rule. -/
meta def Context.memoize (ctx : Context) (body : Expr) (required : Curvature)
    (selection? : Option AtomSelection) (action : CheckM Result) : CheckM Result := do
  if selection?.isSome then return ← action
  let summaries := ((← ctx.memo.get).find? body).getD []
  for cached in summaries do
    if cached.curvature != required then continue
    if ctx.demand == .none then return cached.result
    if cached.demand == .none then continue
    unless ctx.demand == .all && cached.result.ranges.pending do return cached.result
  let failures := (← ctx.failures.get)[body]?.getD []
  if let some cached := failures.find? (·.curvature == required) then
    throwThe Expr.Error cached.result
  let result ← liftM (m := MetaM) action.run
  match result with
  | .ok summary =>
    ctx.memo.modify fun memo => memo.insert body
      (⟨required, ctx.demand, summary⟩ :: (memo.find? body).getD [])
    return summary
  | .error error =>
    -- A failed child contains no proof declarations to roll back. Remember it
    -- across sibling rules, except when failure depended on the active path.
    unless (← ctx.session.exhausted) || error.reason.hasTag (· == `morew.dcp.cycle) do
      ctx.failures.modify fun memo => memo.insert body
        (⟨required, ctx.demand, error⟩ :: memo[body]?.getD [])
    throwThe Expr.Error error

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
