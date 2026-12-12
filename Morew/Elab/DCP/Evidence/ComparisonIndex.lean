/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.Evidence.Comparison
public meta import Morew.Elab.DCP.Evidence.SearchContext

/-! Index typed comparison terms and select bounds connected to a DCP obligation. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Search

open Lean Lean.Meta Comparison

/-- Read the two operands of a recognized comparison. -/
def comparisonEndpoints (comparison : Expr) : Array Expr :=
  let args := comparison.getAppArgs
  #[args[args.size - 2]!, args[args.size - 1]!]

-- A named constant or a fixed application can connect two comparisons.
-- Numerals and casts of numerals must not connect unrelated bounds.
private partial def hasClosedAnchor (term : Expr) : Bool :=
  if isNumeralCast term then
    hasClosedAnchor term.appArg!
  else if let some (_, operands) := arithmeticApplication? term then
    operands.any hasClosedAnchor
  else
    term.isConst || term.isProj || (term.isApp && !term.isAppOfArity ``OfNat.ofNat 3)

/-- A comparison can supply a typed match through a local value or a
named closed term, including an application at a fixed index. -/
def hasComparisonAnchor (term : Expr) : Bool :=
  term.hasFVar || term.hasMVar || hasClosedAnchor term

/-- Keep projections and function applications intact as arithmetic terms. -/
def comparisonTerms (comparison : Expr) (seen : ExprSet := {})
    (opaqueNonlinear : Bool := false) (closedRangeAnchors : Bool := false) :
    MetaM (Array Expr) := do
  let mut pending := (comparisonEndpoints comparison).toList
  let mut visited := seen
  let mut terms := #[]
  while let value :: rest := pending do
    pending := rest
    let openTerm := value.hasFVar || value.hasMVar
    if !(openTerm || closedRangeAnchors) || visited.contains value then continue
    visited := visited.insert value
    Core.checkSystem "DCP comparison terms"
    if let some (head, operands) := arithmeticApplication? value then
      let varies := fun (operand : Expr) => operand.hasFVar || operand.hasMVar
      let keepTerm := opaqueNonlinear && match head with
        | ``HMul.hMul | ``HSMul.hSMul => operands.all varies
        | ``HDiv.hDiv => varies operands[1]!
        | _ => false
      unless keepTerm do
        pending := operands.toList ++ pending
        continue
    let term ← if opaqueNonlinear then Expr.reduceStructure value (preserveLets := true)
      else pure value
    if openTerm || hasClosedAnchor term then
      terms := terms.push term
  return terms

/-- Retain symbolic coefficients and named closed parameters when following
a comparison through the guard index or a local proof. -/
def connectedTerms (comparison : Expr) : MetaM (Array Expr) :=
  comparisonTerms comparison (opaqueNonlinear := true) (closedRangeAnchors := true)

/-- Collect typed endpoints and terms for matching scoped comparison templates. -/
def comparisonTargets (comparisons : Array Expr) (closedRangeAnchors : Bool := true) :
    MetaM (Array Expr) := do
  let mut seen : ExprSet := {}
  let mut targets := #[]
  for comparison in comparisons do
    let endpoints := (comparisonEndpoints comparison).filter fun term =>
      if closedRangeAnchors then hasComparisonAnchor term else term.hasFVar
    let terms ← comparisonTerms comparison (opaqueNonlinear := true)
      (closedRangeAnchors := closedRangeAnchors)
    for term in endpoints ++ terms do
      unless seen.contains term do
        seen := seen.insert term
        targets := targets.push term
  return targets

/-- Recognize a term headed by a local variable or projection. -/
def hasLocalHead (term : Expr) : Bool :=
  let head := term.getAppFn
  head.isFVar || head.isProj

/-- A local function or a projection from a local product stays fixed
when the indices of a scoped comparison are instantiated. -/
def fixedLocalHead? (ctx : LocalContext) (term : Expr) : Option Expr := do
  let head := term.getAppFn
  let rec fixed : Expr → Bool
    | .proj ``Prod _ base => fixed base
    | .fvar id => (ctx.find? id).any (!·.isLet)
    | _ => false
  guard (fixed head)
  return head

/-- Fixed coordinates of a named function can supply an index just as
coordinates of a local function do. -/
def isIndexedTarget (term : Expr) : Bool :=
  term.isApp && (hasLocalHead term ||
    (!term.hasFVar && (arithmeticApplication? term).isNone && hasClosedAnchor term))

private def ComparisonGraph.add (graph : ComparisonGraph) (comparison : Expr) :
    MetaM ComparisonGraph := do
  -- Keep whole endpoints alongside their terms. Matching a single endpoint
  -- can determine several indices without guessing combinations.
  let terms : Array ComparisonTerm :=
    (← comparisonTargets #[comparison]).map fun term =>
      ⟨term, comparisonTermKey term⟩
  let index := graph.terms.size
  let mut occurrences := graph.occurrences
  for term in terms do
    let key := term.key
    occurrences := occurrences.insert key ((occurrences[key]?.getD #[]).push index)
  return { graph with terms := graph.terms.push terms, occurrences }

/-- A range callback can change how structural projections and matchers reduce. -/
def comparisonGraphView? : MetaM (Option (UInt64 × Bool)) := do
  let context ← readThe Meta.Context
  -- Custom unfolding predicates and selected local lets have no configuration key.
  if context.customCanUnfoldPredicate?.isSome || !context.zetaDeltaSet.isEmpty then return none
  return some (context.configKey, (← getEnv).isExporting)

/-- Reuse the comparison index when its reduction view agrees with the caller. -/
def LinearFacts.comparisonGraph (facts : LinearFacts) (view? : Option (UInt64 × Bool)) :
    MetaM ComparisonGraph := do
  if view?.isSome && view? == facts.graph.view? then return facts.graph
  let mut graph : ComparisonGraph := { view? }
  for proof in facts.proofs do
    graph ← graph.add (← inferType proof)
  return graph

/-- Record both possible directions of an inequality, excluding literal
endpoints that would connect otherwise unrelated bounds. -/
def indexBound (bounds : BoundIndex α) (order : OrderGoal) (entry : α)
    (key : Expr → Expr := comparisonTermKey) : BoundIndex α := Id.run do
  let mut bounds := bounds
  for lower in #[true, false] do
    let endpoint := order.endpoint (!lower)
    unless hasComparisonAnchor endpoint do continue
    let k := (lower, key endpoint)
    bounds := bounds.insert k ((bounds[k]?.getD #[]).push entry)
  return bounds

/-- Insert a new comparison proof and update its typed connectivity index. -/
def LinearFacts.add (facts : LinearFacts) (proof : Expr) : MetaM LinearFacts := do
  let type ← inferType proof
  if facts.byType.contains type then return facts
  let view? ← comparisonGraphView?
  let graph ← if view?.isSome then (← facts.comparisonGraph view?).add type
    else pure {}
  let bounds := match OrderGoal.ofComparison? type with
    | some order => indexBound facts.bounds order proof
    | none => facts.bounds
  return { facts with
    proofs := facts.proofs.push proof, byType := facts.byType.insert type proof, graph, bounds }

/-- Admit a complete proof of an already recognized comparison. -/
def LinearFacts.addGroundComparison (facts : LinearFacts) (proof type comparison : Expr) :
    SearchM LinearFacts := do
  let comparison ← normalizeComparisonOperands comparison spend
  if facts.byType.contains comparison then return facts
  let proof ← if type == comparison then pure proof
    else mkAppOptM ``id #[some comparison, some proof]
  facts.add proof

/-- Comparisons can establish a bound through intermediate terms. Follow shared
terms without entering the arguments of opaque nonlinear expressions. -/
def LinearFacts.focusedComparisons (facts : LinearFacts) (goal : Expr) :
    MetaM (Array Expr) := do
  let graph ← facts.comparisonGraph (← comparisonGraphView?)
  let mut relevant : Std.HashSet Nat := {}
  for index in [:facts.proofs.size] do
    if graph.terms[index]!.isEmpty then relevant := relevant.insert index
  let terms ← connectedTerms goal
  let mut pending := terms.toList.map comparisonTermKey
  let mut seen : ExprSet := {}
  while let key :: rest := pending do
    pending := rest
    if seen.contains key then continue
    seen := seen.insert key
    Core.checkSystem "DCP comparison relevance"
    for index in graph.occurrences[key]?.getD #[] do
      if relevant.contains index then continue
      relevant := relevant.insert index
      pending := graph.terms[index]!.toList.map (·.key) ++ pending
  let mut selected := #[]
  for index in [:facts.proofs.size] do
    if relevant.contains index then selected := selected.push facts.proofs[index]!
  return selected

/-- Estimate the initial batch size from distinct terms without an existing bound. -/
def comparisonWidth (goal : Expr) (proofs : Array Expr) : MetaM Nat := do
  let mut bounded : ExprSet := {}
  for proof in proofs do
    let args := (← inferType proof).getAppArgs
    bounded := (bounded.insert args[args.size - 2]!).insert args[args.size - 1]!
  return (← comparisonTerms goal bounded).size

end Morew.Elab.DCP.Evidence.Search
