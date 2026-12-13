/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Elab.Reformulation.View.Rendering

/-! Canonical target construction and checked normalization of reformulation problems. -/

public meta section

namespace Morew.Elab.Reformulation

open Lean Lean.Meta Lean.Elab Lean.Elab.Command Lean.Elab.Term Lean.Parser Qq

-- Preserve class operation heads and instances while simplifying operands and structure projections.
private def classOperationPrefix? (expression : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let .const name _ := expression.getAppFn | return none
  let some info ← getProjectionFnInfo? name | return none
  unless info.fromClass do return none
  let arguments := expression.getAppArgs
  let prefixSize := min arguments.size (info.numParams + 1)
  return some (mkAppN expression.getAppFn (arguments.extract 0 prefixSize),
    arguments.extract prefixSize arguments.size)

-- Reduce data lets explicitly and retain scoped proof lets.
private def presentationSimpMethods (preserveProofLets : Bool)
    (preserveOperations : Bool := true) : Simp.Methods :=
  let defaults := Simp.mkDefaultMethodsCore #[]
  { defaults with
    pre := fun expression => do
      if preserveOperations then
        if let some (function, arguments) ← classOperationPrefix? expression then
          -- Apply supplied rewrite lemmas while preserving the operation instance.
          match ← Simp.rewritePre (rflOnly := false) expression with
          | .visit result => return .visit result
          | .done result => return .done result
          | .continue _ => pure ()
          let result ← Simp.congrArgs { expr := function } arguments
          match ← Simp.rewritePost (rflOnly := false) result.expr with
          | .visit rewritten => return .visit (← result.mkEqTrans rewritten)
          | .done rewritten => return .done (← result.mkEqTrans rewritten)
          | .continue _ => return .done result
      if let .letE name type value body nondep := expression then
        unless preserveProofLets do return ← defaults.pre expression
        unless ← isProp type do
          return .visit { expr := body.instantiate1 value }
        -- Visit the body explicitly to retain proof scope and reduce following data lets.
        return ← withLetDecl name type value (nondep := nondep) fun binding => do
          let result ← Simp.simp (body.instantiate1 binding)
          let expr ← mkLetFVars #[binding] result.expr
            (usedLetOnly := false) (generalizeNondepLet := false)
          let proof? ← result.proof?.mapM fun proof =>
            mkLetFVars #[binding] proof
              (usedLetOnly := false) (generalizeNondepLet := false)
          return .done { result with expr, proof? }
      defaults.pre expression
    dpre := fun expression => do
      if preserveOperations then
        if let some (function, arguments) ← classOperationPrefix? expression then
          return .done (mkAppN function (← arguments.mapM Simp.dsimp))
      if let .letE name type value body nondep := expression then
        unless preserveProofLets do return ← defaults.dpre expression
        unless ← isProp type do
          return .visit (body.instantiate1 value)
        return ← withLetDecl name type value (nondep := nondep) fun binding => do
          let body ← Simp.dsimp (body.instantiate1 binding)
          return .done (← mkLetFVars #[binding] body
            (usedLetOnly := false) (generalizeNondepLet := false))
      defaults.dpre expression }

/-- Simplify an expression using only the supplied declarations and reductions.
Canonical predicates can retain scoped proof lets for later certification. -/
def simpOnly (expression : Expr) (lemmas : Array Name := #[])
    (unfold : Array Name := #[]) (preserveProofLets : Bool := false) : MetaM Expr := do
  let mut theorems : SimpTheorems := {}
  for declaration in lemmas do
    theorems ← theorems.addConst declaration
  for declaration in unfold do
    theorems ← theorems.addDeclToUnfold declaration
  let context ← Simp.mkContext
    (config := if preserveProofLets then { zeta := false, zetaUnused := false } else {})
    (simpTheorems := #[theorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← Simp.main expression context
    (methods := presentationSimpMethods preserveProofLets)
  instantiateMVars result.expr

/-- Reduce generated structure while retaining evidence lets. Reduce operations only for
direct certification of a complete predicate. -/
def dsimpPreservingProofLets (expression : Expr)
    (preserveOperations : Bool := true) : MetaM Expr := do
  let context ← Simp.mkContext
    (config := { zeta := false, zetaUnused := false })
    (simpTheorems := #[{}]) (congrTheorems := ← getSimpCongrTheorems)
  let (expression, _) ← Simp.dsimpMain expression context
    (methods := presentationSimpMethods true preserveOperations)
  instantiateMVars expression

/-- Elaborate a certificate against its exact type, keeping finite sums symbolic
when comparing a projected objective with its defining function. -/
def elabWithSymbolicSums (expected : Expr) (elaborate : Expr → TermElabM Expr)
    (description : String) (projection? : Option Expr := none) : TermElabM Expr := do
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
    throwError "Invalid {description}, expected {expected}"

/-- Internal constraint splitting shared with presentation reconstruction. -/
partial def View.Normalization.splitConstraintBody (body : Expr) (count : Nat) : MetaM (Array Expr) := do
  if let .letE name type value rest nondep := body.consumeMData then
    return ← withLetDecl name type value (nondep := nondep) fun binding => do
      let rows ← View.Normalization.splitConstraintBody (rest.instantiate1 binding) count
      rows.mapM fun row => mkLetFVars #[binding] row
        (usedLetOnly := false) (generalizeNondepLet := false)
  match count with
  | 0 =>
      unless ← isDefEq body (mkConst ``True) do
        throwError "problem presentation metadata does not match the source feasibility predicate"
      pure #[]
  | 1 => pure #[body]
  | count + 2 =>
      let body ← withConfig (fun config => { config with zeta := false, zetaUnused := false }) <|
        whnf body
      if body.isLet then return ← View.Normalization.splitConstraintBody body (count + 2)
      let arguments := body.getAppArgs
      unless body.getAppFn.isConstOf ``And && arguments.size == 2 do
        throwError "problem presentation metadata does not match the source constraint structure"
      let rest ← View.Normalization.splitConstraintBody arguments[1]! (count + 1)
      pure <| #[arguments[0]!] ++ rest

private def sourceProblemParts (sourceName : Name) (source : Expr)
    (constraintCount : Nat) : MetaM
    (Expr × Expr × Array Expr) := do
  let sourceType ← whnf (← inferType source)
  unless sourceType.getAppFn.isConstOf ``Morew.Problem &&
      sourceType.getAppNumArgs == 2 do
    throwError "reformulation source does not have type `Morew.Problem _ _`"
  let domain := sourceType.getArg! 0
  let objective ← mkAppM ``Morew.Problem.objective #[source]
  let feasible ← mkAppM ``Morew.Problem.feasible #[source]
  let constraints ← withLocalDeclD `point domain fun point => do
    let body ← simpOnly (mkApp feasible point) (unfold := #[sourceName])
      (preserveProofLets := true)
    let bodies ← View.Normalization.splitConstraintBody body constraintCount
    bodies.mapM fun body => mkLambdaFVars #[point] body
  pure (domain, objective, constraints)

/-- Replace the stored source problem at the start of the transformation sequence. -/
private partial def protectCheckpoint (expression checkpoint replacement : Expr) : MetaM Expr := do
  let expression := expression.consumeMData.headBeta
  if expression == checkpoint then return replacement
  if let .letE _ _ value body _ := expression then
    return ← protectCheckpoint (body.instantiate1 value) checkpoint replacement
  let arguments := expression.getAppArgs
  let isPullback := expression.isAppOfArity ``Morew.Problem.pullback 5
  let isBound := expression.isAppOfArity ``Morew.Problem.epigraph 4 ||
    expression.isAppOfArity ``Morew.Problem.hypograph 4
  unless isPullback || isBound do
    if ← isDefEq expression checkpoint then return replacement
    throwError "reformulation semantic problem does not extend its canonicalization checkpoint"
  let base ← protectCheckpoint arguments[3]! checkpoint replacement
  pure <| mkAppN expression.getAppFn (arguments.set! 3 base)

/-- Construct the canonical target while preserving the stored source constraints.
Use `sourceName` only to unfold the original problem container. Source inspection can
use local definition bodies; native declaration elaboration checks the emitted target. -/
def canonicalTargetExpressionFromExpressions (sourceName : Name)
    (source semanticAnchor : Expr) (sourceView : Morew.Syntax.ProblemView)
    (removedCheckpointRows : Std.HashSet Nat) (semanticExpression : Expr)
    (simplifyExpLogTerms : Bool) : TermElabM Expr := withoutExporting do
  let (domain, objective, constraints) ←
    sourceProblemParts sourceName source sourceView.constraints.size
  let objectiveType ← inferType objective
  let mut constraintTypes : Array Expr := #[]
  for constraint in constraints do
    constraintTypes := constraintTypes.push (← inferType constraint)

  let rec /-- Protect source parts during reduction. -/
      withProtectedParts (types : List Expr) (protectedParts : Array Expr) :
      TermElabM Expr := do
    match types with
    | [] =>
      let protectedObjective := protectedParts[0]!
      let protectedConstraints := protectedParts.extract 1 protectedParts.size
      let protectedFeasible ←
        mkFeasibleFunction domain protectedConstraints
      let protectedSource ← mkAppM ``Morew.Problem.mk
        #[protectedObjective, protectedFeasible]
      let protectedSemantic ← protectCheckpoint semanticExpression semanticAnchor protectedSource
      let transformed ← simpOnly protectedSemantic (unfold :=
        #[``Morew.Problem.pullback, ``Morew.Problem.epigraph,
          ``Morew.Problem.hypograph]) (preserveProofLets := true)

      -- Normalize protected objectives both as functions and at applications.
      let exactObjective ← simpOnly objective (unfold := #[sourceName])
        (preserveProofLets := true)
      let exactParts := #[exactObjective] ++ constraints
      let protectAction : StateT (Array (MVarId × Expr)) TermElabM Expr :=
        Meta.transform transformed (post := fun expression => do
          let function := expression.getAppFn
          let some partIndex := protectedParts.findIdx? fun part => part == function
            | pure (.done expression)
          let arguments := expression.getAppArgs
          if arguments.isEmpty then
            pure (.done expression)
          else
            let exact := mkAppN exactParts[partIndex]! arguments
            let exact ← simpOnly exact
              (if simplifyExpLogTerms then #[``Real.log_exp, ``Real.exp_pos, ``sq_nonneg] else #[])
              (unfold := #[sourceName]) (preserveProofLets := true)
            let removedSourceConstraint := partIndex > 0 &&
              removedCheckpointRows.contains (partIndex - 1)
            if removedSourceConstraint then
              -- Replace removed rows by `True` using the step's normalization evidence.
              pure (.done (mkConst ``True))
            else
              let placeholder ← mkFreshExprMVar (some (← inferType exact))
                (kind := .syntheticOpaque)
              modify fun assignments =>
                assignments.push (placeholder.mvarId!, exact)
              pure (.done placeholder))
      let (transformedProtected, assignments) ← protectAction.run #[]
      let normalized ← simpOnly transformedProtected
        #[``true_and, ``and_true, ``and_assoc] (preserveProofLets := true)
      let closed ← mkLambdaFVars protectedParts normalized
      let result := mkAppN closed exactParts
      for (placeholder, exact) in assignments do
        MVarId.assign placeholder exact
      instantiateMVars result
    | type :: rest =>
      let name := if protectedParts.isEmpty then `objective else `constraint
      withLocalDeclD name type fun part =>
        withProtectedParts rest (protectedParts.push part)

  withProtectedParts (objectiveType :: constraintTypes.toList) #[]

/-- Elaborate a source and transformation sequence, then normalize their checked
expressions while preserving the stored source constraints and their order. -/
def canonicalTargetExpression (sourceName : Name)
    (sourceTerm semanticAnchorTerm : TSyntax `term) (sourceView : Morew.Syntax.ProblemView)
    (removedCheckpointRows : Std.HashSet Nat) (semantic : TSyntax `term)
    (simplifyExpLogTerms : Bool) : TermElabM Expr := do
  let source ← elabTerm sourceTerm none
  synthesizeSyntheticMVarsNoPostponing
  let source ← instantiateMVars source
  let semanticAnchor ← elabTerm semanticAnchorTerm none
  synthesizeSyntheticMVarsNoPostponing
  let semanticAnchor ← instantiateMVars semanticAnchor
  let semanticExpression ← elabTerm semantic none
  synthesizeSyntheticMVarsNoPostponing
  let semanticExpression ← instantiateMVars semanticExpression
  canonicalTargetExpressionFromExpressions sourceName source semanticAnchor sourceView
    removedCheckpointRows semanticExpression simplifyExpLogTerms

/-- Build the shared simplification set for accumulated normalization evidence. -/
def normalizationSimpLemmas (sourceName : Name)
    (predicateLemmas : Array (TSyntax `term)) :
    MacroM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) := do
  let sourceTerm := mkCIdent sourceName
  let sourceLemma ← `(
    Lean.Parser.Tactic.simpLemma| $sourceTerm:term)
  let mut lemmas := #[sourceLemma]
  for proof in predicateLemmas do
    lemmas := lemmas.push (← `(
      Lean.Parser.Tactic.simpLemma| $proof:term))
  for declaration in #[``Morew.Problem.pullback, ``Morew.Problem.epigraph,
      ``Morew.Problem.hypograph, ``Real.log_exp, ``Real.exp_pos, ``sq_nonneg,
      ``true_and, ``and_true, ``and_assoc, ``eq_self, ``iff_self] do
    lemmas := lemmas.push (← `(
      Lean.Parser.Tactic.simpLemma| $(mkIdent declaration):term))
  pure lemmas

/-- Construct and check normalization from semantic to canonical problems. -/
def checkedPointwiseNormalization (sourceName : Name)
    (semantic canonical : Expr) (predicateLemmas : Array (TSyntax `term)) :
    TermElabM Morew.Elab.Reformulation.PointwiseNormalization := do
  let semanticType ← whnf (← inferType semantic)
  let canonicalType ← whnf (← inferType canonical)
  unless semanticType.getAppFn.isConstOf ``Morew.Problem &&
      semanticType.getAppNumArgs == 2 &&
      canonicalType.getAppFn.isConstOf ``Morew.Problem &&
      canonicalType.getAppNumArgs == 2 do
    throwError "pointwise normalization requires two optimization problems"
  let domain := semanticType.getAppArgs[0]!
  unless ← isDefEq domain canonicalType.getAppArgs[0]! do
    throwError "pointwise normalization changed the decision domain"
  unless ← isDefEq semanticType.getAppArgs[1]! canonicalType.getAppArgs[1]! do
    throwError "pointwise normalization changed the objective value type"
  let semanticObjective ← mkAppM ``Morew.Problem.objective #[semantic]
  let canonicalObjective ← mkAppM ``Morew.Problem.objective #[canonical]
  let semanticFeasible ← mkAppM ``Morew.Problem.feasible #[semantic]
  let canonicalFeasible ← mkAppM ``Morew.Problem.feasible #[canonical]
  let objectiveType ← withLocalDeclD `point domain fun point => do
    let equality ← mkEq (mkApp semanticObjective point)
      (mkApp canonicalObjective point)
    mkForallFVars #[point] equality
  let feasibleType ← withLocalDeclD `point domain fun point => do
    mkForallFVars #[point] <| mkApp2 (mkConst ``Iff)
      (mkApp semanticFeasible point) (mkApp canonicalFeasible point)
  let simpLemmas ← liftMacroM <|
    normalizationSimpLemmas sourceName predicateLemmas
  let proofSyntax ← liftMacroM `(
    fun _ => by
      simp only [$[$simpLemmas],*] <;> rfl)
  let objectiveEquality ← elabTerm proofSyntax (some objectiveType)
  synthesizeSyntheticMVarsNoPostponing
  let objectiveEquality := mkExpectedPropHint (← instantiateMVars objectiveEquality) objectiveType
  let feasibleIff ← elabTerm proofSyntax (some feasibleType)
  synthesizeSyntheticMVarsNoPostponing
  let feasibleIff := mkExpectedPropHint (← instantiateMVars feasibleIff) feasibleType
  let equiv ← mkAppM ``Morew.pointwiseEquiv
    #[semantic, canonical, objectiveEquality, feasibleIff]
  let normalization : Morew.Elab.Reformulation.PointwiseNormalization := {
    semantic
    canonical
    objectiveEquality
    feasibleIff
    equiv
  }
  normalization.check
  pure normalization

end Morew.Elab.Reformulation
