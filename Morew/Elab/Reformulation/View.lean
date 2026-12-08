/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Elab.Reformulation.View.Normalization

/-! Reconstruction, refresh, and deltas for reformulation presentations. -/

public meta section

namespace Morew.Elab.Reformulation

open Lean Lean.Meta Lean.Elab Lean.Elab.Command Lean.Elab.Term Lean.Parser Qq

private partial def splitProductDomain (domain : Expr) : Nat → MetaM (Array Expr)
  | 0 => throwError "a problem presentation requires at least one optimization variable"
  | 1 => pure #[domain]
  | count + 2 => do
      let domain ← whnf domain
      let arguments := domain.getAppArgs
      unless domain.getAppFn.isConstOf ``Prod && arguments.size == 2 do
        throwError "problem presentation binder structure does not match the target domain"
      let initialTypes ← splitProductDomain arguments[0]! (count + 1)
      pure <| initialTypes.push arguments[1]!

/-- Pack decision coordinates into the presentation's left-associated product. -/
def packPoint (components : Array Expr) : MetaM Expr := do
  if h : components.size > 0 then
    let mut point := components[0]
    for index in [1:components.size] do
      point ← mkAppM ``Prod.mk #[point, components[index]!]
    pure point
  else
    throwError "a problem presentation requires at least one optimization variable"

/-- Elaborate sequential model definitions as let-bound locals under decision binders. -/
def withViewDefinitions (view : Morew.Syntax.ProblemView)
    (action : Array Expr → TermElabM α) : TermElabM α := do
  let rec /-- Elaborate each definition in the scope of its predecessors. -/
      visit (remaining : List Morew.Syntax.DefinitionView) (bindings : Array Expr) := do
    match remaining with
    | [] => action bindings
    | definition :: remaining =>
        let type? ← (definition.typeSyntax?.or definition.inferredTypeSyntax?).mapM elabType
        let value ← match type? with
          | some type => elabTermEnsuringType definition.value type
          | none => elabTerm definition.value none
        synthesizeSyntheticMVarsNoPostponing
        let value ← instantiateMVars value
        if value.hasMVar then
          throwErrorAt definition.value "model-local definition contains unresolved metavariables"
        let type ← instantiateMVars (← inferType value)
        withLetDecl definition.name type value fun binding =>
          visit remaining (bindings.push binding)
  visit view.definitions.toList #[]

/-- Elaborate under temporary aliases for displayed bindings, then restore binding identities.
Retain global references captured by macros. -/
partial def elabPresentationTerm (term : TSyntax `term) (bindings : Array Expr)
    (expectedType? : Option Expr := none) : TermElabM Expr := do
  let names ← bindings.mapM fun binding => do
    return ((← binding.fvarId!.getDecl).userName, binding)
  let rec /-- Collect the scoped aliases needed by the term's local references. -/
      collect (stx : Syntax) (aliases : NameMap Expr) : NameMap Expr := Id.run do
    let mut aliases := aliases
    if let .ident _ _ name resolved := stx then
      unless resolved.any (fun | .decl .. => true | _ => false) do
        let reference := extractMacroScopes name
        for (name, binding) in names do
          let displayName := name.eraseMacroScopes
          if displayName.isPrefixOf reference.name then
            let aliasName := { reference with name := displayName }.review
            if aliasName != name then aliases := aliases.insert aliasName binding
    for child in stx.getArgs do
      aliases := collect child aliases
    return aliases
  let rec /-- Elaborate under temporary aliases and restore the original bindings. -/
      elaborate (remaining : List (Name × Expr)) (aliases values : Array Expr) :
      TermElabM Expr := do
    match remaining with
    | [] =>
        let expression ← elabTerm term expectedType?
        synthesizeSyntheticMVarsNoPostponing
        return (← instantiateMVars expression).replaceFVars aliases values
    | (name, value) :: remaining =>
        withLetDecl name (← inferType value) value fun temporary =>
          elaborate remaining (aliases.push temporary) (values.push value)
  elaborate (collect term.raw {}).toList #[] #[]

/-- Recognize projections of the synthetic decision point only. -/
private partial def decisionProjection? (point : Expr) (count : Nat)
    (expression : Expr) : Option (Nat × Nat) := do
  let expression := expression.consumeMData
  if expression == point then return (0, count)
  let (index, argument) ← match expression with
    | .proj ``Prod index argument => some (index, argument)
    | _ =>
        if expression.isAppOfArity ``Prod.fst 3 then
          some (0, expression.getArg! 2)
        else if expression.isAppOfArity ``Prod.snd 3 then
          some (1, expression.getArg! 2)
        else none
  let (start, size) ← decisionProjection? point count argument
  guard (size > 1)
  match index with
  | 0 => some (start, size - 1)
  | 1 => some (start + size - 1, 1)
  | _ => none

/-- Open the outer decision lambda and tuple pattern while preserving user-body occurrences. -/
private def openPresentationBody (function domain : Expr) (binders : Array Expr) :
    MetaM Expr := do
  let .lam _ _ body _ := (← whnf function).consumeMData
    | throwError "problem presentation field is not a decision function"
  withLocalDeclD `presentationPoint domain fun point => do
    let mut body := body.instantiate1 point
    if binders.size > 1 then
      if let some matcher ← matchMatcherApp? body.consumeMData then
        if matcher.discrs == #[point] && matcher.alts.size == 1 &&
            matcher.remaining.isEmpty && matcher.altNumParams[0]! == binders.size then
          let mut alternative := matcher.alts[0]!
          for binder in binders do
            let .lam _ _ rest _ := alternative.consumeMData
              | throwError "problem presentation has an invalid decision tuple pattern"
            alternative := rest.instantiate1 binder
          body := alternative
    Meta.transform body (pre := fun expression => do
      -- Recover function-valued decision projections before visiting their application arguments.
      let (projection, arguments) :=
        if (expression.isAppOf ``Prod.fst || expression.isAppOf ``Prod.snd) &&
            expression.getAppNumArgs > 3 then
          let arguments := expression.getAppArgs
          (mkAppN expression.getAppFn (arguments.extract 0 3), arguments.extract 3 arguments.size)
        else (expression, #[])
      if let some (start, size) := decisionProjection? point binders.size projection then
        let replacement ← packPoint (binders.extract start (start + size))
        if arguments.isEmpty then return .done replacement
        return .continue (some (mkAppN replacement arguments))
      return .continue)

/-- Read paired definition sequences with shared opaque locals, preserving distinct binding identities. -/
private def withModelDefinitionBodies {α : Type} (template : Morew.Syntax.ProblemView)
    (objective feasible : Expr) (names : Array (FVarId × Name))
    (replay : Bool) (parameterInstances : Std.HashMap FVarId Lean.Syntax)
    (action : Array Morew.Syntax.DefinitionView → Expr → Expr →
      Array (FVarId × Name) → TermElabM α) :
    TermElabM α := do
  let rec visit (remaining : List Morew.Syntax.DefinitionView)
      (definitions : Array Morew.Syntax.DefinitionView)
      (objective feasible : Expr) (names : Array (FVarId × Name)) :
      TermElabM α := do
    let definition :: remaining := remaining
      | return ← action definitions objective feasible names
    let .letE _ type value body _ := objective.consumeMData
      | throwError "problem presentation lost model-local definition `{definition.name.eraseMacroScopes}`"
    let .letE _ feasibleType feasibleValue feasibleBody _ := feasible.consumeMData
      | throwError "problem feasibility presentation lost its model-local definition spine"
    unless (← isDefEq type feasibleType) && (← isDefEq value feasibleValue) do
      throwError "problem objective and feasibility disagree on a model-local definition"
    let definition := { definition with
      value := ← delabPresentationTerm value names replay parameterInstances
      typeSyntax? := ← definition.typeSyntax?.mapM fun _ =>
        delabPresentationTerm type names replay parameterInstances
      inferredTypeSyntax? := some (← delabPresentationTerm type names replay parameterInstances) }
    withLocalDeclD definition.name type fun binding =>
      visit remaining (definitions.push definition)
        (body.instantiate1 binding) (feasibleBody.instantiate1 binding)
        (names.push (binding.fvarId!, definition.name))
  visit template.definitions.toList #[] objective feasible names

-- Inspect typed constraints in their context; store syntax with fixed references.
private def problemViewWithRowsFromExpression {α : Type} [Inhabited α]
    (inspectRows : Array Expr → Array (FVarId × Name) → TermElabM α) (target : Expr)
    (template : Morew.Syntax.ProblemView) (instantiateBinderTypes : Bool := false)
    (recoverDefinitions : Bool := true) (forRegistration : Bool := false)
    (parameterInstances : Std.HashMap FVarId Lean.Syntax := {}) :
    TermElabM (Morew.Syntax.ProblemView × α) := do
  let targetType ← whnf (← inferType target)
  unless targetType.getAppFn.isConstOf ``Morew.Problem &&
      targetType.getAppNumArgs == 2 do
    throwError "reformulation target does not have type `Morew.Problem _ _`"
  -- Reduce the source container to `Problem.mk` while preserving field bodies and bindings.
  let target ← if recoverDefinitions then
      withTransparency .all <| whnf target
    else pure target
  let domain := targetType.getArg! 0
  let binderTypes ← splitProductDomain domain template.binders.size
  let compactTypes := forRegistration &&
    (← getOptions).getBool View.Rendering.compactIndexProofsOption
  let displayedBinders ← template.binders.mapIdxM fun index binder => do
    -- Retain named types; inspect finite-index constructors to identify proofs omitted from compact output.
    let binderType ← if compactTypes then erasePatternRefAnnotations binderTypes[index]!
      else pure binderTypes[index]!
    let hasFiniteConstructor := (binderType.find?
      (·.isAppOfArity ``Fin.mk 3)).isSome
    if instantiateBinderTypes || (compactTypes && hasFiniteConstructor) then
      pure { binder with
        typeSyntax := ← presentationTypeSyntax binderType
          (!forRegistration) parameterInstances }
    else
      pure binder
  let binderDeclarations := binderTypes.mapIdx fun index type =>
    (template.binders[index]!.name, type)
  withLocalDeclsDND binderDeclarations fun binders => do
    let point ← packPoint binders
    let objective ← mkAppM ``Morew.Problem.objective #[target]
    let feasible ← mkAppM ``Morew.Problem.feasible #[target]
    let binderNames := binders.mapIdx fun index binder =>
      (binder.fvarId!, template.binders[index]!.name)
    let render definitions objectiveBody feasibleBody binderNames := do
      -- Use definitional reduction to preserve sum-index names.
      let objectiveBody ← if recoverDefinitions then pure objectiveBody else
        dsimpPreservingProofLets objectiveBody
      let feasibleBody ← if recoverDefinitions then pure feasibleBody else
        dsimpPreservingProofLets feasibleBody
      let constraints ← View.Normalization.splitConstraintBody feasibleBody template.constraints.size
      let objectiveSyntax ← delabPresentationTerm objectiveBody binderNames
        (!forRegistration) parameterInstances
      let constraintSyntax ← constraints.mapM fun proposition =>
        delabPresentationTerm proposition binderNames (!forRegistration) parameterInstances
      let view := {
        template with
        binders := displayedBinders
        definitions
        objective := objectiveSyntax
        constraints := template.constraints.mapIdx fun index constraint =>
          { constraint with proposition := constraintSyntax[index]! }
      }
      return (view, ← inspectRows constraints binderNames)
    if recoverDefinitions then
      let objectiveBody ← openPresentationBody objective domain binders
      let feasibleBody ← openPresentationBody feasible domain binders
      withModelDefinitionBodies template objectiveBody feasibleBody
        binderNames (!forRegistration) parameterInstances render
    else
      render template.definitions (mkApp objective point) (mkApp feasible point) binderNames

/-- Recover printable bodies with ordered names. Instantiate applied-source binder types;
retain existing bare-name source spelling. -/
def problemViewFromExpression (target : Expr)
    (template : Morew.Syntax.ProblemView) (instantiateBinderTypes : Bool := false)
    (recoverDefinitions : Bool := true) (forRegistration : Bool := false)
    (parameterInstances : Std.HashMap FVarId Lean.Syntax := {}) :
    TermElabM Morew.Syntax.ProblemView := do
  return (← problemViewWithRowsFromExpression (fun _ _ => pure ()) target template
    instantiateBinderTypes recoverDefinitions forRegistration parameterInstances).1

/-- Recover a typed presentation from a checked problem expression. -/
def typedPresentationFromExpression (target : Expr)
    (template : Morew.Syntax.ProblemView) :
    TermElabM Morew.Elab.Reformulation.PresentationState := do
  let targetType ← whnf (← inferType target)
  unless targetType.getAppFn.isConstOf ``Morew.Problem &&
      targetType.getAppNumArgs == 2 do
    throwError "reformulation presentation target is not a `Morew.Problem`"
  let domain := targetType.getAppArgs[0]!
  let value := targetType.getAppArgs[1]!
  let binderTypes ← splitProductDomain domain template.binders.size
  let objective ← mkAppM ``Morew.Problem.objective #[target]
  let feasible ← mkAppM ``Morew.Problem.feasible #[target]
  let constraintPredicates ← withLocalDeclD `point domain fun point => do
    let feasibleBody ← simpOnly (mkApp feasible point) (preserveProofLets := true)
    let bodies ← View.Normalization.splitConstraintBody feasibleBody template.constraints.size
    bodies.mapM fun body => mkLambdaFVars #[point] body
  pure {
    sense := template.sense
    domainType := domain
    valueType := value
    binders := template.binders.mapIdx fun index binder => {
      name := binder.name
      type := binderTypes[index]!
    }
    objective
    constraints := template.constraints.mapIdx fun index constraint => {
      name := constraint.name
      predicate := constraintPredicates[index]!
    }
  }

/-- Register syntax for reconstruction and display from the same generated
declaration and ordered parameters. -/
def refreshProblemView (targetName : Name)
    (template : Morew.Syntax.ProblemView) (instantiateBinderTypes : Bool := false) :
    CommandElabM Unit := do
  let hooks ← liftCoreM View.Rendering.viewHooks
  let (refreshed, displayed, printed) ← runTermElabM fun _ => do
    -- Render using the declaration's own parameters for persistent metadata.
    let info ← getConstInfo targetName
    let target := Lean.mkConst targetName (info.levelParams.map Level.param)
    withLCtx {} {} do
      forallTelescopeReducing info.type (fun parameters _ => do
        -- Record instance identities before choosing printable parameter names.
        let anonymousInstances ← parameters.filterM fun parameter => do
          let declaration ← parameter.fvarId!.getDecl
          pure <| declaration.binderInfo == .instImplicit &&
            declaration.userName.hasMacroScopes &&
            declaration.userName.eraseMacroScopes == `inst
        let mut synthesizedInstanceIds : Std.HashSet FVarId := {}
        for parameter in anonymousInstances do
          synthesizedInstanceIds := synthesizedInstanceIds.insert parameter.fvarId!
        -- Choose consistent distinct parameter names, reserving model and parameter names before freshening.
        let parameterNames ← parameters.mapM fun parameter =>
          return (← parameter.fvarId!.getDecl).userName.eraseMacroScopes
        let decisionNames := template.binders.foldl
          (fun names binder => names.insert binder.name.eraseMacroScopes) ({} : NameSet)
        let decisionNames := template.definitions.foldl
          (fun names definition => names.insert definition.name.eraseMacroScopes) decisionNames
        -- Use hygiene to separate colliding model bindings and parameters in exact syntax.
        let mut namedInstanceReferences : Std.HashMap FVarId Lean.Syntax := {}
        let mut replayScopedNames : NameSet := {}
        for parameter in parameters, name in parameterNames do
          let declaration ← parameter.fvarId!.getDecl
          if declaration.binderInfo == .instImplicit &&
              !synthesizedInstanceIds.contains parameter.fvarId! &&
              decisionNames.contains name then
            namedInstanceReferences := namedInstanceReferences.insert parameter.fvarId!
              (mkIdent name)
            replayScopedNames := replayScopedNames.insert name
        let replayBinders ← template.binders.mapM fun binder => do
          unless replayScopedNames.contains binder.name.eraseMacroScopes do return binder
          let name ← withFreshMacroScope do MonadQuotation.addMacroScope binder.name
          return { binder with name }
        let replayDefinitions ← template.definitions.mapM fun definition => do
          unless replayScopedNames.contains definition.name.eraseMacroScopes do return definition
          let name ← withFreshMacroScope do MonadQuotation.addMacroScope definition.name
          return { definition with name }
        let replayTemplate := { template with
          binders := replayBinders, definitions := replayDefinitions }
        let reserved := parameterNames.foldl (fun names name => names.insert name) decisionNames
        let mut occupied := decisionNames
        let mut lctx ← getLCtx
        for parameter in parameters, name in parameterNames do
          let mut displayName := name
          if occupied.contains displayName then
            let mut index := 1
            displayName := name.appendIndexAfter index
            while reserved.contains displayName || occupied.contains displayName do
              index := index + 1
              displayName := name.appendIndexAfter index
            if (← parameter.fvarId!.getDecl).binderInfo == .instImplicit &&
                !namedInstanceReferences.contains parameter.fvarId! then
              synthesizedInstanceIds := synthesizedInstanceIds.insert parameter.fvarId!
          occupied := occupied.insert displayName
          lctx := lctx.setUserName parameter.fvarId! displayName
        let target := mkAppN target parameters
        let some target ← unfoldDefinition? target
          | throwError "cannot inspect reformulation target `{privateToUserName targetName}`"
        withLCtx' lctx do
          -- Reconstruct instance parameters by local identity or imported class type in parameter order.
          -- Keep the selected operation instances explicit.
          let mut parameterInstances : Std.HashMap FVarId Lean.Syntax := {}
          for parameter in parameters, name in parameterNames do
            unless (← parameter.fvarId!.getDecl).binderInfo == .instImplicit do continue
            let type : TSyntax `term := ⟨← presentationTypeSyntax (← inferType parameter)
              (parameterInstances := parameterInstances)⟩
            let reference ← if synthesizedInstanceIds.contains parameter.fvarId! then
                `((inferInstance : $type))
              else
                `(morew_replay_instance% $(mkIdent name) : $type)
            parameterInstances := parameterInstances.insert parameter.fvarId! reference.raw
          let replay ← problemViewFromExpression target replayTemplate (instantiateBinderTypes := true)
            (parameterInstances := parameterInstances)
          let display ← problemViewFromExpression target template instantiateBinderTypes
            (forRegistration := true)
          let (compact, mathematicalRows) ← withOptions (fun options =>
              (hooks.options .compact options).setBool `pp.proofs false
                |>.set `pp.proofs.threshold (0 : Nat)
                |>.setBool View.Rendering.compactIndexProofsOption true
                |>.setBool View.Rendering.coordinateNotationOption true) do
            problemViewWithRowsFromExpression (fun rows names =>
              hooks.mathematicalRows rows (fun expression =>
                delabPresentationTerm expression names false)) target template instantiateBinderTypes
              (forRegistration := true)
          let detailed ← withOptions (fun options =>
              (hooks.options .detailed options).setBool `pp.proofs true
                |>.setBool View.Rendering.coordinateNotationOption true) do
              problemViewFromExpression target template instantiateBinderTypes
                (forRegistration := true)
          pure (replay, display,
            { compact, detailed, mathematicalRows : Morew.Syntax.ProblemPrintPresentation }))
  Morew.Syntax.registerProblemView targetName refreshed (some displayed) (some printed)

/-- Replace section variables in the stored problem description with those from the current context. -/
def withTypedPresentation (state : ReformState)
    (action : Morew.Elab.Reformulation.PresentationState → TermElabM α) :
    CommandElabM α :=
  runTermElabM fun sectionFVars =>
    action <| state.typed.presentation.replaceFVars state.sectionFVars sectionFVars

/-- Run an elaboration action under the presentation's typed decision binders. -/
def withPresentationBinders [Inhabited α]
    (presentation : Morew.Elab.Reformulation.PresentationState)
    (action : Array Expr → Array Expr → TermElabM α) : TermElabM α := do
  let binderTypes := presentation.binders.map (·.type)
  let declarations := binderTypes.mapIdx fun index type =>
    (presentation.binders[index]!.name, type)
  withLocalDeclsDND declarations fun binders => action binderTypes binders

/-- Describe the checked binder, objective, and constraint presentation changes. -/
def presentationDeltaBetween
    (current next : Morew.Elab.Reformulation.PresentationState)
    (objectiveEquality feasibleIff : Expr)
    (constraintSplices : Array ConstraintSplice := #[]) :
    MetaM Morew.Elab.Reformulation.PresentationDelta := do
  let mut selected : Array Nat := #[]
  for splice in constraintSplices do
    unless splice.index < current.constraints.size do
      throwError "constraint splice index is out of bounds"
    if selected.contains splice.index then
      throwError "duplicate constraint splice index"
    selected := selected.push splice.index
  let mut ranges : Array (Nat × Nat) := #[]
  unless constraintSplices.isEmpty do
    let mut offset := 0
    for index in [:current.constraints.size] do
      let splice? := constraintSplices.find? (·.index == index)
      let count := splice?.map (·.count) |>.getD 1
      unless offset + count ≤ next.constraints.size do
        throwError "constraint splice does not match the next presentation shape"
      if splice?.isNone then
        unless sameVisibleName current.constraints[index]!.name next.constraints[offset]!.name do
          throwError "constraint splice changed the order of an unselected constraint"
      ranges := ranges.push (offset, count)
      offset := offset + count
    unless offset == next.constraints.size do
      throwError "constraint splice does not match the next presentation shape"
  if next.binders.size < current.binders.size then
    throwError "reformulation steps cannot remove optimization-variable binders"
  let mut binderReplacements := #[]
  for index in [:current.binders.size] do
    let oldBinder := current.binders[index]!
    let newBinder := next.binders[index]!
    unless ← isDefEq oldBinder.type newBinder.type do
      throwError "reformulation changed the type of optimization variable `{oldBinder.name}`"
    unless sameVisibleName oldBinder.name newBinder.name do
      let typeEquality ← mkEqRefl oldBinder.type
      binderReplacements := binderReplacements.push {
        index
        entry := newBinder
        typeEquality
      }
  let mut binderAdditions := #[]
  for index in [current.binders.size:next.binders.size] do
    let domainEquality ← mkEqRefl next.domainType
    binderAdditions := binderAdditions.push {
      entry := next.binders[index]!
      domainEquality
    }

  let mut constraintReplacements := #[]
  for index in [:current.constraints.size] do
    unless constraintSplices.isEmpty do
      let (offset, count) := ranges[index]!
      constraintReplacements := constraintReplacements.push {
        index
        entries := next.constraints.extract offset (offset + count)
        pointwiseIff := feasibleIff
      }
      continue
    let currentConstraint := current.constraints[index]!
    let replacement := next.constraints.find? fun candidate =>
      sameVisibleName candidate.name currentConstraint.name
    constraintReplacements := constraintReplacements.push {
      index
      entries := replacement.toArray
      pointwiseIff := feasibleIff
    }
  let mut constraintAdditions := #[]
  for index in [:next.constraints.size] do
    unless constraintSplices.isEmpty do continue
    let constraint := next.constraints[index]!
    unless current.constraints.any fun candidate =>
        sameVisibleName candidate.name constraint.name do
      constraintAdditions := constraintAdditions.push {
        entry := constraint
        pointwiseIff := feasibleIff
      }
  pure {
    domainType? := some next.domainType
    valueType? := some next.valueType
    binderReplacements
    binderAdditions
    objective? := some {
      objective := next.objective
      pointwiseEquality := objectiveEquality
    }
    constraintReplacements
    constraintAdditions
    normalizationObjectiveEquality? := some objectiveEquality
    normalizationFeasibleIff? := some feasibleIff
  }

end Morew.Elab.Reformulation
