/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public meta import Morew.Core
public meta import Morew.Elab.Reformulation.Names

/-! Typed problem descriptions, ordered edits, validation, and changes of variable context. -/

public meta section

namespace Morew.Elab.Reformulation

open Lean Lean.Meta

/-- Replace one entry by an ordered array, using the bounds behavior of `Array.extract`. -/
def splice (entries : Array α) (index : Nat) (replacement : Array α) : Array α :=
  entries.extract 0 index ++ replacement ++ entries.extract (index + 1) entries.size

/-! ## Typed presentation state -/

/-- One typed decision-binder presentation entry. -/
structure BinderEntry where
  /-- User-visible binder name. -/
  name : Name
  /-- Elaborated type of the binder component. -/
  type : Expr
  /-- Source syntax associated with the binder. -/
  ref : Syntax := Syntax.missing
  deriving Inhabited

/-- A named constraint whose predicate is a closed function on the current decision domain. -/
structure ConstraintEntry where
  /-- User-visible constraint label. -/
  name : Name
  /-- Closed predicate on the current decision domain. -/
  predicate : Expr
  /-- Source syntax associated with the constraint. -/
  ref : Syntax := Syntax.missing
  deriving Inhabited

/-- The typed presentation corresponding to a canonical semantic problem. -/
structure PresentationState where
  /-- Optimization sense displayed by the presentation. -/
  sense : Morew.ObjectiveSense
  /-- Type of the presented decision domain. -/
  domainType : Expr
  /-- Type of objective values. -/
  valueType : Expr
  /-- Ordered decision-binder entries. -/
  binders : Array BinderEntry
  /-- Objective function on `domainType`. -/
  objective : Expr
  /-- Ordered named feasibility predicates. -/
  constraints : Array ConstraintEntry := #[]

private def ensureIsType (type : Expr) (description : String) : MetaM Unit := do
  let sort ← whnf (← inferType type)
  unless sort.isSort do
    throwError "{description} is not a type"

private def leftAssociatedDomain (binders : Array BinderEntry) : MetaM Expr := do
  let some first := binders[0]?
    | throwError "a problem presentation requires at least one optimization variable"
  let mut domain := first.type
  for index in [1:binders.size] do
    domain ← mkAppM ``Prod #[domain, binders[index]!.type]
  pure domain

/-- Build a feasibility predicate from ordered constraint predicates. -/
def mkFeasibleFunction (domain : Expr) (constraints : Array Expr) : MetaM Expr :=
  withLocalDeclD `point domain fun point => do
    let propositions := constraints.map fun constraint => mkApp constraint point
    mkLambdaFVars #[point] <| mkAndN propositions.toList

/-- Project decision components from their left-associated product, leaving one component intact. -/
partial def pointComponents (point : Expr) : Nat → MetaM (Array Expr)
  | 0 => pure #[]
  | 1 => pure #[point]
  | n + 2 => do
      let first ← mkAppM ``Prod.fst #[point]
      let last ← mkAppM ``Prod.snd #[point]
      return (← pointComponents first (n + 1)).push last

/-- Select the objective of an explicit constructor without unfolding its body.
Comparing the projection to the function can otherwise enumerate a large sum. -/
def PresentationState.objectiveFunction (state : PresentationState) : Expr :=
  if state.objective.isAppOfArity ``Morew.Problem.objective 3 &&
      state.objective.appArg!.headBeta.isAppOfArity ``Morew.Problem.mk 4 then
    state.objective.appArg!.headBeta.getAppArgs[2]!
  else state.objective

/-- Build the canonical problem with `True`, a single predicate, or right-associated conjunction. -/
def PresentationState.canonicalProblem (state : PresentationState) : MetaM Expr := do
  ensureIsType state.domainType "presentation decision domain"
  ensureIsType state.valueType "presentation objective-value type"
  for binder in state.binders do
    ensureIsType binder.type s!"decision binder `{binder.name}` type"
  let representedDomain ← leftAssociatedDomain state.binders
  unless ← isDefEq representedDomain state.domainType do
    throwError "presentation binder product does not match its decision domain"
  let objectiveType ← inferType state.objective
  let expectedObjectiveType ← mkArrow state.domainType state.valueType
  unless ← isDefEq objectiveType expectedObjectiveType do
    throwError "presentation objective has type{indentExpr objectiveType}\nbut expected{indentExpr expectedObjectiveType}"
  let expectedPredicateType ← mkArrow state.domainType (mkSort Level.zero)
  for constraint in state.constraints do
    let predicateType ← inferType constraint.predicate
    unless ← isDefEq predicateType expectedPredicateType do
      throwError "constraint `{constraint.name}` has predicate type{indentExpr predicateType}\nbut expected{indentExpr expectedPredicateType}"
  let feasible ← mkFeasibleFunction state.domainType (state.constraints.map (·.predicate))
  -- Retain the declared `OrderDual` value type for maximization.
  mkAppOptM ``Morew.Problem.mk
    #[some state.domainType, some state.valueType, some state.objectiveFunction, some feasible]

/-- Collect the names used by a typed problem description. -/
def PresentationState.nameInventory (state : PresentationState) : NameInventory :=
  let decisionBinders := state.binders.foldl
    (fun inventory binder => inventory.insert .decisionBinder binder.name) {}
  state.constraints.foldl
    (fun inventory constraint => inventory.insert .constraintLabel constraint.name)
    decisionBinders

/-- Replace a binder with type equality checked before commit. -/
structure BinderReplacement where
  /-- Position of the binder replaced in place. -/
  index : Nat
  /-- Replacement binder entry. -/
  entry : BinderEntry
  /-- Evidence that the component type is preserved. -/
  typeEquality : Expr

/-- Append a binder with equality between the next semantic domain and presented product domain. -/
structure BinderAddition where
  /-- Binder appended to the presentation. -/
  entry : BinderEntry
  /-- Evidence relating the resulting product domain to the semantic domain. -/
  domainEquality : Expr

/-- Replace the objective by a typed function on the next decision domain. -/
structure ObjectiveReplacement where
  /-- Replacement objective function. -/
  objective : Expr
  /-- Pointwise equality between the semantic and presented objectives. -/
  pointwiseEquality : Expr

/-- Replace an original constraint by ordered entries; an empty array removes it. -/
structure ConstraintReplacement where
  /-- Position of the original constraint. -/
  index : Nat
  /-- Ordered constraints spliced into the original position. -/
  entries : Array ConstraintEntry
  /-- Pointwise feasibility equivalence supporting the edit. -/
  pointwiseIff : Expr

/-- Append one constraint after all in-place replacements. -/
structure ConstraintAddition where
  /-- Constraint appended to the presentation. -/
  entry : ConstraintEntry
  /-- Pointwise feasibility equivalence supporting the addition. -/
  pointwiseIff : Expr

/-- An atomic ordered change, with indices relative to the incoming presentation. -/
structure PresentationDelta where
  /-- Optional replacement decision-domain type. -/
  domainType? : Option Expr := none
  /-- Optional replacement objective-value type. -/
  valueType? : Option Expr := none
  /-- Ordered in-place binder replacements. -/
  binderReplacements : Array BinderReplacement := #[]
  /-- Ordered binders appended after replacements. -/
  binderAdditions : Array BinderAddition := #[]
  /-- Optional objective replacement. -/
  objective? : Option ObjectiveReplacement := none
  /-- Constraint replacements indexed in the entry presentation. -/
  constraintReplacements : Array ConstraintReplacement := #[]
  /-- Constraints appended after all replacements. -/
  constraintAdditions : Array ConstraintAddition := #[]
  /-- Pointwise equality from the next semantic objective to the canonical
  objective after applying this delta.  Required when committing a step. -/
  normalizationObjectiveEquality? : Option Expr := none
  /-- Pointwise iff from the next semantic feasibility predicate to canonical
  feasibility after applying this delta.  Required when committing a step. -/
  normalizationFeasibleIff? : Option Expr := none

/-- A structural presentation edit failed validation. -/
inductive PresentationError where
  | emptyBinderList
  | binderIndexOutOfBounds (index size : Nat)
  | duplicateBinderReplacement (index : Nat)
  | constraintIndexOutOfBounds (index size : Nat)
  | duplicateConstraintReplacement (index : Nat)
  deriving Inhabited, BEq, Repr

private def validateBinderReplacements (state : PresentationState)
    (delta : PresentationDelta) : Except PresentationError Unit := do
  let mut seen : Array Nat := #[]
  for replacement in delta.binderReplacements do
    if replacement.index >= state.binders.size then
      throw (.binderIndexOutOfBounds replacement.index state.binders.size)
    if seen.contains replacement.index then
      throw (.duplicateBinderReplacement replacement.index)
    seen := seen.push replacement.index

private def validateConstraintReplacements (state : PresentationState)
    (delta : PresentationDelta) : Except PresentationError Unit := do
  let mut seen : Array Nat := #[]
  for replacement in delta.constraintReplacements do
    if replacement.index >= state.constraints.size then
      throw (.constraintIndexOutOfBounds replacement.index state.constraints.size)
    if seen.contains replacement.index then
      throw (.duplicateConstraintReplacement replacement.index)
    seen := seen.push replacement.index

/-- Apply ordered edits atomically, replacing constraints at their original positions. -/
def PresentationState.applyDelta (state : PresentationState)
    (delta : PresentationDelta) : Except PresentationError PresentationState := do
  validateBinderReplacements state delta
  validateConstraintReplacements state delta

  let mut binders := #[]
  for index in [:state.binders.size] do
    match delta.binderReplacements.find? fun replacement => replacement.index == index with
    | some replacement => binders := binders.push replacement.entry
    | none => binders := binders.push state.binders[index]!
  for addition in delta.binderAdditions do
    binders := binders.push addition.entry
  if binders.isEmpty then
    throw .emptyBinderList

  let mut constraints := #[]
  for index in [:state.constraints.size] do
    match delta.constraintReplacements.find? fun replacement => replacement.index == index with
    | some replacement => constraints := constraints ++ replacement.entries
    | none => constraints := constraints.push state.constraints[index]!
  for addition in delta.constraintAdditions do
    constraints := constraints.push addition.entry

  pure {
    sense := state.sense
    domainType := delta.domainType?.getD state.domainType
    valueType := delta.valueType?.getD state.valueType
    binders
    objective := delta.objective?.map (·.objective) |>.getD state.objective
    constraints
  }

private def BinderEntry.replaceFVars (entry : BinderEntry)
    (oldFVars newFVars : Array Expr) : BinderEntry :=
  { entry with type := entry.type.replaceFVars oldFVars newFVars }

private def ConstraintEntry.replaceFVars (entry : ConstraintEntry)
    (oldFVars newFVars : Array Expr) : ConstraintEntry :=
  { entry with predicate := entry.predicate.replaceFVars oldFVars newFVars }

/-- Replace section variables in all presentation expressions with those created by
`runTermElabM`. -/
def PresentationState.replaceFVars (state : PresentationState)
    (oldFVars newFVars : Array Expr) : PresentationState := {
  state with
  domainType := state.domainType.replaceFVars oldFVars newFVars
  valueType := state.valueType.replaceFVars oldFVars newFVars
  binders := state.binders.map (·.replaceFVars oldFVars newFVars)
  objective := state.objective.replaceFVars oldFVars newFVars
  constraints := state.constraints.map (·.replaceFVars oldFVars newFVars)
}

/-- Replace section variables throughout the proposed changes. -/
def PresentationDelta.replaceFVars (delta : PresentationDelta)
    (oldFVars newFVars : Array Expr) : PresentationDelta := {
  domainType? := delta.domainType?.map (·.replaceFVars oldFVars newFVars)
  valueType? := delta.valueType?.map (·.replaceFVars oldFVars newFVars)
  binderReplacements := delta.binderReplacements.map fun replacement => {
    replacement with
    entry := replacement.entry.replaceFVars oldFVars newFVars
    typeEquality := replacement.typeEquality.replaceFVars oldFVars newFVars
  }
  binderAdditions := delta.binderAdditions.map fun addition => {
    addition with
    entry := addition.entry.replaceFVars oldFVars newFVars
    domainEquality := addition.domainEquality.replaceFVars oldFVars newFVars
  }
  objective? := delta.objective?.map fun replacement => {
    objective := replacement.objective.replaceFVars oldFVars newFVars
    pointwiseEquality := replacement.pointwiseEquality.replaceFVars oldFVars newFVars
  }
  constraintReplacements := delta.constraintReplacements.map fun replacement => {
    replacement with
    entries := replacement.entries.map (·.replaceFVars oldFVars newFVars)
    pointwiseIff := replacement.pointwiseIff.replaceFVars oldFVars newFVars
  }
  constraintAdditions := delta.constraintAdditions.map fun addition => {
    entry := addition.entry.replaceFVars oldFVars newFVars
    pointwiseIff := addition.pointwiseIff.replaceFVars oldFVars newFVars
  }
  normalizationObjectiveEquality? :=
    delta.normalizationObjectiveEquality?.map (·.replaceFVars oldFVars newFVars)
  normalizationFeasibleIff? :=
    delta.normalizationFeasibleIff?.map (·.replaceFVars oldFVars newFVars)
}


end Morew.Elab.Reformulation
