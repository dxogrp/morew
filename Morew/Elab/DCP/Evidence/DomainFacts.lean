/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.Evidence.Facts

/-! Select projections of independently certified guards for a DCP domain obligation. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Search.DomainFacts

open Lean Lean.Meta Qq Comparison

-- The bound proof in a literal Fin index does not affect discovery.
private def key (point term : Expr) : Expr :=
  (comparisonTermKey term).abstract #[point]

-- A projection can follow an indexed application, as in (x i).1.
private partial def familyHead (term : Expr) : Expr :=
  match term.getAppFn with
  | .proj name idx base => .proj name idx (familyHead base)
  | head => head

-- Record all the terms of a joint predicate at the same projection. Keep open
-- families as templates, to be specialized by the usual scoped proof search.
private partial def collect (point type : Expr) (parameters : Array Expr := #[])
    (whole : Bool := true) : MetaM (DomainGuard × Bool) := do
  let type ← reduceMembership type
  if isMatrixPredicate type then return ({}, true)
  if type.isAppOfArity ``And 2 then
    let (a, ma) ← collect point type.appFn!.appArg! parameters false
    let (b, mb) ← collect point type.appArg! parameters false
    return ({ terms := a.terms ++ b.terms, families := a.families ++ b.families }, ma || mb)
  if let .forallE name domain body info := type then
    return ← withLocalDecl name info domain fun i =>
      collect point (body.instantiate1 i) (parameters.push i) false
  let some comparison ← realComparison? type | return ({}, false)
  let comparison ← normalizeComparisonOperands comparison (pure true : MetaM Bool)
  let mut terms := #[]
  let mut families := #[]
  for term in ← connectedTerms comparison do
    if parameters.any (fun i => term.containsFVar i.fvarId!) then
      let head := familyHead term
      unless parameters.any (fun i => head.containsFVar i.fvarId!) do
        families := families.push (key point head)
    else
      terms := terms.push (key point term)
  return ({
    terms, families
    comparison? := if whole then some (comparison.abstract #[point]) else none }, false)

/-- Extend the current index by one intersection, retaining only abstracted terms. -/
def admit (index : DomainFacts) (domain right : Expr) : MetaM DomainFacts := do
  let position := index.guards.size
  withLocalDeclD `point domain.getAppArgs[0]! fun point => do
    let (row, matrix) ← collect point (← mkAppM ``Set.Mem #[right, point])
    let mut positions := index.positions
    if right.isAppOfArity ``Set.ofPred 2 then
      positions := positions.insert right.appArg! position
    let mut bounds := index.bounds
    if let some body := row.comparison? then
      let comparison := body.instantiate1 point
      positions := positions.insert (← mkLambdaFVars #[point] (comparisonTermKey comparison)) position
      if let some order := OrderGoal.ofComparison? comparison then
        bounds := indexBound bounds order position (key point)
    let mut occurrences := index.occurrences
    for term in row.terms do
      occurrences := occurrences.insert term ((occurrences[term]?.getD #[]).push position)
    let mut families := index.families
    for head in row.families do
      families := families.insert head ((families[head]?.getD #[]).push position)
    return {
      domain, guards := index.guards.push row, positions, bounds, occurrences, families
      matrices := if matrix then index.matrices.push position else index.matrices }

private def project (index : DomainFacts) (h : Expr) (position : Nat) : Expr := Id.run do
  let mut proof := h
  for _ in [:index.guards.size - position - 1] do
    proof := mkProj ``And 0 proof
  return mkProj ``And 1 proof

/-- Prove exact MapsTo obligations without opening a general proof search. -/
def projection? (index : DomainFacts) (source target : Expr) : MetaM (Option Expr) := do
  let interval := #[``Set.Ioi, ``Set.Iio, ``Set.Ici, ``Set.Iic].any target.isAppOf
  unless interval || target.isAppOf ``Set.ofPred || target.isAppOf ``setOf do return none
  let domain := index.domain
  -- Set.MapsTo and Set.inter use Set.Mem even under a local Membership instance.
  withLocalDeclD `point domain.getAppArgs[0]! fun point => do
    let value := (mkApp source point).headBeta
    let goal ← if interval then do
        let goal ← reduceMembership (← mkAppM ``Set.Mem #[target, value])
        pure ((← realComparison? goal).getD goal)
      else
        pure (mkApp target.appArg! value).headBeta
    let predicate ← mkLambdaFVars #[point] goal
    let position? ← match index.positions[predicate]? with
      | some position => pure (some position)
      | none => do
        let some comparison ← realComparison? goal | pure none
        let comparison ← normalizeComparisonOperands comparison (pure true : MetaM Bool)
        let predicate ← mkLambdaFVars #[point] (comparisonTermKey comparison)
        pure index.positions[predicate]?
    let some position := position? | return none
    withLocalDeclD `h (← mkAppM ``Set.Mem #[domain, point]) fun h => do
      return some (← mkLambdaFVars #[point, h] (index.project h position))

-- A single comparison can be used without opening the whole membership again.
-- Its type was normalized definitionally when the guard was admitted.
private def fact (index : DomainFacts) (point h : Expr) (position : Nat) : Expr :=
  let proof := index.project h position
  match index.guards[position]!.comparison? with
  | none => proof
  | some body => mkApp2 (mkConst ``id [.zero]) (body.instantiate1 point) proof

-- Follow complete comparisons and select templates by their varying heads.
-- Only a specialized template supplies new concrete coordinates.
private def connected (index : DomainFacts) (point comparison : Expr)
    (graph : ComparisonGraph := {}) :
    MetaM (Array Nat) := do
  let mut pending := (← connectedTerms comparison).map (key point)
  let mut visited : Std.HashSet Nat := {}
  let mut seen : ExprSet := {}
  let mut selected := #[]
  let mut cursor := 0
  while let some term := pending[cursor]? do
    cursor := cursor + 1
    if seen.contains term then continue
    seen := seen.insert term
    Core.checkSystem "DCP domain guard selection"
    -- An existing local comparison can connect two independent guards.
    -- Its keys use the live evaluation point.
    for i in graph.occurrences[term.instantiate1 point]?.getD #[] do
      for neighbor in graph.terms[i]! do
        pending := pending.push (neighbor.key.abstract #[point])
    let ground := index.occurrences[term]?.getD #[]
    let templates := index.families[familyHead term]?.getD #[]
    for position in ground ++ templates do
      if visited.contains position then continue
      visited := visited.insert position
      selected := selected.push position
      let row := index.guards[position]!
      pending := pending ++ row.terms ++ row.families
  return selected.qsort (· < ·)

private def current? : SearchM (Option (DomainFacts × Expr × Expr)) := do
  let context ← read
  let some index := context.domainFacts? | return none
  let some (point, domain) := context.evaluation? | return none
  let some h := context.membership? | return none
  unless domain == index.domain do return none
  return some (index, point, h)

-- Use only the live proof table and projections from the current domain.
-- A shared threshold may be a parameter, a decision variable or a named constant.
private def exactOrder? (domain? : Option (DomainFacts × Expr × Expr)) (byType : ExprMap Expr)
    (order : OrderGoal) : MetaM (Option Expr) := do
  if let some proof := byType[order.expr]? then return some proof
  let a : Q(ℝ) := order.left
  let b : Q(ℝ) := order.right
  let reversed : Expr := if order.strict then q($b > $a) else q($b ≥ $a)
  if let some proof := byType[reversed]? then return some proof
  let some (index, point, h) := domain? | return none
  let predicate ← mkLambdaFVars #[point] (comparisonTermKey order.expr)
  let some position := index.positions[predicate]? | return none
  return some (index.fact point h position)

-- Follow only inequalities pointing toward the requested bound. In particular,
-- proving 0 < t from 1 ≤ t must not visit all the rows t ≤ x i. Each residual
-- is tried once per direction, with the usual search and depth limits.
private partial def followBounds (domain? : Option (DomainFacts × Expr × Expr)) (byType : ExprMap Expr)
    (localBounds : BoundIndex Expr) (target : OrderGoal) (lower : Bool) (depth : Nat) :
    SearchM (Option Expr) := do
  let visited ← IO.mkRef ({} : ExprSet)
  let rec visit (order : OrderGoal) (depth : Nat) : SearchM (Option Expr) := do
    let k := comparisonTermKey order.expr
    if (← visited.get).contains k then return none
    visited.modify (·.insert k)
    if let some proof ← exactOrder? domain? byType order then return some proof
    if !order.strict then
      if let some proof ← exactOrder? domain? byType { order with strict := true } then
        return some (← mkAppM ``le_of_lt #[proof])
    let endpoint := comparisonTermKey (order.endpoint !lower)
    let localProofs := localBounds[(lower, endpoint)]?.getD #[]
    let positions := match domain? with
      | some (index, point, _) => index.bounds[(lower, endpoint.abstract #[point])]?.getD #[]
      | none => #[]
    if localProofs.isEmpty && positions.isEmpty then return none
    unless ← withinDepth depth do return none
    let next := fun residual => visit residual (depth + 1)
    if let some result ← tryThreshold order lower localProofs (some next) then return some result
    let some (index, point, h) := domain? | return none
    for position in positions do
      if (← get).exhausted then break
      let proof := index.fact point h position
      if let some result ← tryThreshold order lower #[proof] (some next) then return some result
    return none
  visit target depth

private def proveOrder (byType : ExprMap Expr) (bounds : BoundIndex Expr)
    (target : OrderGoal) (depth : Nat) (domain? : Option (DomainFacts × Expr × Expr) := none) :
    SearchM (Option Expr) := do
  for lower in #[true, false] do
    unless isClosedExpression (target.endpoint lower) do continue
    if let some proof ← followBounds domain? byType bounds target lower depth then return some proof
  return none

/-- Structural rules may follow bounds already selected for this premise.
They cannot introduce new guards or specialize other families here. -/
def fromBounds (linear : LinearFacts) (comparison : Expr) (depth : Nat) :
    SearchM (Option Expr) := do
  let some (order, transport) ← signBound? comparison | return none
  return (← proveOrder linear.byType linear.bounds order depth).map transport

/-- Try a bound on the requested endpoint first. Otherwise supply just the
connected guard projections to the existing scoped and arithmetic rules. -/
def forGoal (goal : Expr) (facts : Array Expr) (byType : ExprMap Expr)
    (localBounds : BoundIndex Expr) (depth : Nat) : SearchM (Option Expr × Array Expr) := do
  let some (index, point, h) ← current? | return (none, facts)
  let mut selected := facts
  if index.hasBase then
    let mut base := h
    for _ in [:index.guards.size] do base := mkProj ``And 0 base
    selected := selected.push base
  let shape ← reduceMembership goal
  if isMatrixPredicate shape then
    for position in index.matrices do
      selected := selected.push (index.fact point h position)
    return (none, selected)
  let some comparison ← realComparison? shape | return (none, selected)
  let comparison ← normalizeComparisonOperands comparison spend
  if let some target := OrderGoal.ofComparison? comparison then
    if let some proof ← proveOrder byType localBounds target depth (some (index, point, h)) then
      return (some proof, selected)
  for position in ← index.connected point comparison do
    selected := selected.push (index.fact point h position)
  return (none, selected)

/-- A structural premise or a specialized family can expose a new term.
Retrieve its connected guards in the same scope as the other linear facts. -/
def additional (comparison : Expr) (linear : LinearFacts) : SearchM (Array Expr) := do
  let some (index, point, h) ← current? | return #[]
  let mut facts := #[]
  let graph ← linear.comparisonGraph (← comparisonGraphView?)
  for position in ← index.connected point comparison graph do
    let proof := index.fact point h position
    let type ← inferType proof
    unless linear.sourceTypes.contains type || linear.byType.contains type do
      facts := facts.push proof
  return facts

end Morew.Elab.DCP.Evidence.Search.DomainFacts
