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
  (linkKey term).abstract #[point]

-- Membership can get stuck on the predicate projection of an opaque set.
-- Expose the set itself so aliases of that set have the same key.
private def predicateKey (point type : Expr) : MetaM Expr := do
  if let .proj ``Set 0 set := type.getAppFn then
    let pred := mkProj ``Set 0 (← whnf set)
    let value ← Expr.reduceStructure type.appArg!
    return (mkApp pred value).abstract #[point]
  return type.abstract #[point]

-- Record all the terms of a joint predicate at the same projection. Keep open
-- families as templates, to be specialized by the usual scoped proof search.
private partial def collect (point type : Expr) (position : Nat)
    (parameters : Array Expr := #[]) (path : Array Nat := #[]) :
    StateT DomainFacts MetaM (DomainGuard × Bool) := do
  let type ← reduceMembership type
  if parameters.isEmpty then
    let predicate ← predicateKey point type
    modify fun index => { index with positions := index.positions.insert predicate (position, path) }
  else if let .proj ``Set 0 set := type.getAppFn then
    -- For a varying set, index its fixed head. Facts.direct? still matches
    -- the entire membership, including the set and the observed coordinate.
    let set ← whnf set
    let varies := fun (e : Expr) => parameters.any (fun i => e.containsFVar i.fvarId!)
    let target := if varies set then (familyView set).1 else set
    unless varies target do
      let target := target.abstract #[point]
      modify fun index =>
        let existing := index.bySet[target]?.getD #[]
        if existing.back? == some position then index
        else { index with bySet := index.bySet.insert target (existing.push position) }
    return ({}, false)
  if isMatrixPredicate type then return ({}, true)
  if type.isAppOfArity ``And 2 then
    let (a, ma) ← collect point type.appFn!.appArg! position parameters (path.push 0)
    let (b, mb) ← collect point type.appArg! position parameters (path.push 1)
    return ({ terms := a.terms ++ b.terms, families := a.families ++ b.families }, ma || mb)
  let type := (← vectorBound? type).getD type
  if let .forallE name domain body info := type then
    return ← withLocalDecl name info domain fun i =>
      collect point (body.instantiate1 i) position (parameters.push i) path
  let some comparison ← realComparison? type | return ({}, false)
  let comparison ← normalizeComparisonOperands comparison (pure true : MetaM Bool)
  let mut terms := #[]
  let mut families := #[]
  for term in ← connectedTerms comparison do
    if parameters.any (fun i => term.containsFVar i.fvarId!) then
      let head := (familyView term).1
      unless parameters.any (fun i => head.containsFVar i.fvarId!) do
        families := families.push (key point head)
    else
      terms := terms.push (key point term)
  return ({
    terms, families
    comparison? := if parameters.isEmpty && path.isEmpty then
      some (comparison.abstract #[point]) else none }, false)

/-- Extend the current index by one intersection, retaining only abstracted terms. -/
def admit (index : DomainFacts) (domain right : Expr) : MetaM DomainFacts := do
  let position := index.guards.size
  withLocalDeclD `point domain.getAppArgs[0]! fun point => do
    let membership ← mkAppM ``Set.Mem #[right, point]
    let ((row, matrix), index) ← (collect point membership position).run index
    let mut positions := index.positions
    if let some body := row.comparison? then
      let comparison := body.instantiate1 point
      positions := positions.insert ((comparisonTermKey comparison).abstract #[point]) (position, #[])
    let mut occurrences := index.occurrences
    for term in row.terms do
      occurrences := occurrences.insert term ((occurrences[term]?.getD #[]).push position)
    let mut families := index.families
    for head in row.families do
      families := families.insert head ((families[head]?.getD #[]).push position)
    return { index with
      domain, guards := index.guards.push row, positions, occurrences, families
      matrices := if matrix then index.matrices.push position else index.matrices }

private def project (index : DomainFacts) (h : Expr) (position : Nat) : Expr := Id.run do
  let mut proof := h
  for _ in [:index.guards.size - position - 1] do
    proof := mkProj ``And 0 proof
  return mkProj ``And 1 proof

/-- Prove exact MapsTo obligations without opening a general proof search. -/
def projection? (index : DomainFacts) (source target : Expr) : MetaM (Option Expr) := do
  let domain := index.domain
  -- Set.MapsTo and Set.inter use Set.Mem even under a local Membership instance.
  withLocalDeclD `point domain.getAppArgs[0]! fun point => do
    let value := (mkApp source point).headBeta
    let goal ← reduceMembership (← mkAppM ``Set.Mem #[target, value])
    let predicate ← predicateKey point goal
    let position? ← match index.positions[predicate]? with
      | some position => pure (some position)
      | none => do
        let some comparison ← realComparison? goal | pure none
        let comparison ← normalizeComparisonOperands comparison (pure true : MetaM Bool)
        let predicate := (comparisonTermKey comparison).abstract #[point]
        pure index.positions[predicate]?
    let some (position, path) := position? | return none
    withLocalDeclD `h (← mkAppM ``Set.Mem #[domain, point]) fun h => do
      let proof := path.foldl (fun p i => mkProj ``And i p) (index.project h position)
      return some (← mkLambdaFVars #[point, h] proof)

-- A single comparison can be used without opening the whole membership again.
-- Its type was normalized definitionally when the guard was admitted.
private def fact (index : DomainFacts) (point h : Expr) (position : Nat) : Expr :=
  let proof := index.project h position
  match index.guards[position]!.comparison? with
  | none => proof
  | some body => mkApp2 (mkConst ``id [.zero]) (body.instantiate1 point) proof

-- Include scalar arguments that a structural sign rule might need. Do not
-- descend into coordinate indices, types, instances or arbitrary functions.
private def anchors (comparison : Expr) : MetaM (Array Expr) := do
  let mut terms ← comparisonTargets #[comparison]
  let mut seen : ExprSet := {}
  let mut cursor := 0
  while let some term := terms[cursor]? do
    cursor := cursor + 1
    if seen.contains term then continue
    seen := seen.insert term
    let children := if let some (_, operands) := arithmeticApplication? term then operands
      else if #[``Real.sqrt, ``Real.log, ``Real.exp, ``abs, ``Inv.inv,
          ``PosPart.posPart, ``NegPart.negPart].any term.isAppOf && term.isApp then
        #[term.appArg!]
      else if term.isAppOfArity ``HPow.hPow 6 then #[term.appFn!.appArg!]
      else #[]
    for child in children do
      if hasComparisonAnchor child && !seen.contains child then terms := terms.push child
  return terms

-- Follow complete comparisons and select templates by their varying heads.
-- Reuse an observed coordinate tuple across a guard like x i ≤ y i, but
-- leave all template instantiation and type checking to Facts.atOperands.
private def connected (index : DomainFacts) (links : ExprMap (Array Expr)) (point comparison : Expr) :
    MetaM (Array Nat) := do
  let mut pending := (← anchors comparison).map (key point)
  let mut visited : Std.HashSet Nat := {}
  let mut seen : ExprSet := {}
  let mut selected := #[]
  let mut cursor := 0
  while let some term := pending[cursor]? do
    cursor := cursor + 1
    if seen.contains term then continue
    seen := seen.insert term
    Core.checkSystem "DCP domain guard selection"
    if let some neighbors := links[term.instantiate1 point]? then
      pending := pending ++ neighbors.map fun neighbor => neighbor.abstract #[point]
    let ground := index.occurrences[term]?.getD #[]
    let templates := index.families[term.getAppFn]?.getD #[]
    if term.isApp then
      for position in templates do
        for head in index.guards[position]!.families do
          let other := mkAppN head term.getAppArgs
          unless seen.contains other do pending := pending.push other
    for position in ground ++ templates do
      if visited.contains position then continue
      visited := visited.insert position
      selected := selected.push position
      let row := index.guards[position]!
      pending := pending ++ row.terms ++ row.families
  return selected.qsort (· < ·)

/-- Select projections from the immutable domain by normalized operands.
No row is certified or added as part of this lookup. -/
def select (goal : Expr) : SearchM (Array Expr) := do
  let ctx ← read
  let some guards := ctx.domainFacts? | return #[]
  let some (point, domain) := ctx.evaluation? | return #[]
  let some h := ctx.membership? | return #[]
  unless domain == guards.domain do return #[]
  let mut selected := #[]
  if guards.hasBase then
    let mut base := h
    for _ in [:guards.guards.size] do base := mkProj ``And 0 base
    selected := selected.push base
  let positions ← if isMatrixPredicate goal then pure guards.matrices
    else if let .proj ``Set 0 set := goal.getAppFn then
      let set ← whnf set
      let head := (familyView set).1
      let fixed := guards.bySet[set.abstract #[point]]?.getD #[]
      if head == set then pure fixed
      else
        let varying := guards.bySet[head.abstract #[point]]?.getD #[]
        pure (fixed ++ varying.filter fun pos => !fixed.contains pos)
    else if let some cmp ← realComparison? goal then guards.connected ctx.index.links point cmp
    else pure #[]
  for position in positions do
    selected := selected.push (guards.fact point h position)
  return selected

end Morew.Elab.DCP.Evidence.Search.DomainFacts
