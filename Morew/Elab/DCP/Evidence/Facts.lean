/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Tactic.Linarith
public meta import Morew.Elab.DCP.Evidence.Matrix
public meta import Morew.Elab.DCP.Evidence.Signs

/-! Prepare scoped facts and try linear arithmetic on connected comparisons. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Search

open Lean Lean.Meta Qq Comparison

-- Preprocessing can create auxiliary lemmas. Keep the rules in the same
-- environment as their declarations and respect their export visibility.
private initialize membershipExtension : EnvExtension (Option SimpTheorems × Option SimpTheorems) ←
  registerEnvExtension (pure (none, none)) (asyncMode := .local)

/-- Read membership simplification rules in the current environment and export scope. -/
def membershipContext : MetaM Simp.Context := do
  let environment ← getEnv
  let (internal, exported) := membershipExtension.getState environment
  let exporting := environment.isExporting
  let theorems? := if exporting then exported else internal
  let theorems ← if let some theorems := theorems? then pure theorems
    else do
      let mut theorems : SimpTheorems := {}
      for name in #[``Set.mem_univ, ``Set.mem_setOf_eq, ``Set.mem_inter_iff,
          ``Set.mem_Ioi, ``Set.mem_Iio, ``Set.mem_Ici, ``Set.mem_Iic,
          ``Set.mem_Icc, ``Set.mem_Ico, ``Set.mem_Ioc, ``Set.mem_Ioo, ``Set.mem_pi,
          ``true_implies] do
        theorems ← theorems.addConst name
      let updated := if exporting then (internal, some theorems) else (some theorems, exported)
      modifyEnv fun env => membershipExtension.setState env updated
      pure theorems
  Simp.mkContext (config := { zeta := false, contextual := false })
    (simpTheorems := #[theorems])

/-- Projected certificate domains may not match the membership simp rules.
Expose their predicates without reducing the instances of real comparisons. -/
def reduceMembership (expression : Expr) : MetaM Expr :=
  whnfHeadPred expression fun expression =>
    pure (!(isMatrixPredicate expression || expression.isForall ||
      #[``And, ``Or, ``Not, ``Eq, ``Ne, ``LE.le, ``LT.lt,
      ``True, ``False].any expression.isAppOf))

private def exposeMembership? (proof type : Expr) : MetaM (Option Expr) := do
  unless type.isAppOf ``Membership.mem do return none
  let simplified ← simp type (← membershipContext)
  if simplified.1.expr != type then return some (← simplified.1.mkEqMP proof)
  let reduced ← reduceMembership type
  if reduced != type then return some (← mkAppOptM ``id #[some reduced, some proof])
  return none

/-- Record both possible directions of an inequality, excluding literal
endpoints that would connect otherwise unrelated bounds. -/
def indexBound (bounds : BoundIndex α) (order : OrderGoal) (entry : α)
    (key : Expr → Expr := comparisonTermKey) : BoundIndex α := Id.run do
  let mut bounds := bounds
  for lower in #[true, false] do
    let endpoint := order.endpoint (!lower)
    if endpoint.isAppOfArity ``OfNat.ofNat 3 || isNumeralCast endpoint then continue
    let k := (lower, key endpoint)
    bounds := bounds.insert k ((bounds[k]?.getD #[]).push entry)
  return bounds

private def addLocalBound (bounds : BoundIndex Expr) (type proof : Expr) :
    MetaM (BoundIndex Expr) := do
  if type.hasMVar || !#[``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].any type.isAppOf then return bounds
  let some comparison ← realComparison? type | return bounds
  let some order := OrderGoal.ofComparison? comparison | return bounds
  let proof := if type == comparison then proof else mkApp2 (mkConst ``id [.zero]) comparison proof
  return indexBound bounds order proof

/-- Index local bounds in the same pass that collects exact proofs. The
index lives only in this obligation's scope. -/
def collectAvailableFacts (withBounds : Bool) :
    SearchM (Array Expr × ExprMap Expr × BoundIndex Expr) := do
  let mut bounds := {}
  let mut facts := #[]
  let mut byType : ExprMap Expr := {}
  for proof in (← read).facts do
    let type ← inferType proof
    unless byType.contains type do
      byType := byType.insert type proof
      if withBounds then bounds ← addLocalBound bounds type proof
      facts := facts.push proof
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail || byType.contains declaration.type then continue
    let proof ←
      if declaration.type.isAppOfArity ``Fact 1 then
        mkAppOptM ``Fact.out #[some declaration.type.appArg!, some declaration.toExpr]
      else if ← isProp declaration.type then pure declaration.toExpr
      else continue
    let type ← inferType proof
    if !byType.contains type && (← Morew.Elab.Evidence.complete proof) then
      byType := byType.insert type proof
      if withBounds then bounds ← addLocalBound bounds type proof
      -- Keep the whole membership available to range certificates. Its projections
      -- are selected by the domain index before matching and arithmetic.
      unless (← read).membership? == some proof do
        facts := facts.push proof
  return (facts, byType, bounds)

/-- Collect supplied and local proofs without repeating exact proposition types. -/
def availableFacts : SearchM (Array Expr × ExprMap Expr) := do
  let (facts, byType, _) ← collectAvailableFacts false
  return (facts, byType)

/-- Reveal the head of a premise alias without unfolding the operands of comparisons. -/
def premiseShape (type : Expr) (stop : Expr → Bool := fun _ => false) : SearchM Expr :=
  controlAt MetaM fun run =>
    withTransparency .default <| whnfHeadPred type fun type => run do
      if stop type || isMatrixPredicate type || !type.getAppFn.isConst ||
          #[``Membership.mem, ``Set.MapsTo, ``Fact, ``LE.le, ``LT.lt, ``Eq, ``Ne,
            ``Not, ``And, ``Or, ``Iff, ``True, ``False].any type.isAppOf then
        return false
      spend

private def scopedProofHead? (type : Expr) : MetaM (Option ScopedProofHead) := do
  let type ← withReducible (whnf type)
  match type.consumeMData.getAppFn with
  | .const name _ => return some (.const name)
  | .fvar id => return some (.fvar id)
  | .forallE _ _ body _ =>
    -- An implication to False has the same proposition shape as native negation.
    if body.hasLooseBVars then return none
    if (← withReducible (whnf body)).isConstOf ``False then
      return some (.const ``Not)
    return none
  | _ => return none

/-- Expose scoped comparisons and index exact proofs, charging each visited premise. -/
partial def linearTemplates (proof : Expr) (parameters : Array Expr := #[])
    (exactProofs? : Option (IO.Ref ExactProofs) := none) :
    SearchM (Array ScopedTemplate) := do
  unless ← spend do return #[]
  let type ← inferType proof
  -- Keep exact proof types when no quantified premise remains to be discharged.
  if parameters.isEmpty then
    if let some exactProofs := exactProofs? then
      exactProofs.modify fun exact =>
        if exact.byType.contains type then exact
        else { exact with byType := exact.byType.insert type proof }
  if let some comparison ← realComparison? type then
    -- Open templates can be matched before the comparison is specialized.
    let comparison ← if parameters.isEmpty then pure comparison
      else normalizeComparisonOperands comparison spend
    let proof ← if type == comparison then pure proof
      else mkAppOptM ``id #[some comparison, some proof]
    return #[{ proof := ← mkLambdaFVars parameters proof, arity := parameters.size }]
  if let some exactProofs := exactProofs? then
    if !parameters.isEmpty then
      if let some head ← scopedProofHead? type then
        let template : ScopedTemplate := {
          proof := ← mkLambdaFVars parameters proof, arity := parameters.size }
        exactProofs.modify fun exact =>
          let templates := exact.byHead[head]?.getD #[]
          { exact with byHead := exact.byHead.insert head (templates.push template) }
  if let some exposed ← exposeMembership? proof type then
    return ← linearTemplates exposed parameters exactProofs?
  if isMatrixPredicate type then return #[]
  let type ← whnf type
  if let .forallE name domain _ info := type then
    return ← withLocalDecl name info domain fun argument =>
      linearTemplates (mkApp proof argument) (parameters.push argument) exactProofs?
  if type.isAppOfArity ``And 2 then
    let left ← linearTemplates (← mkAppM ``And.left #[proof]) parameters exactProofs?
    let right ← linearTemplates (← mkAppM ``And.right #[proof]) parameters exactProofs?
    return left ++ right
  return #[]

/-- Open a closed proof template with fresh metavariable arguments. -/
def ScopedTemplate.openFact (template : ScopedTemplate) : MetaM ScopedFact := do
  let (pending, _, _) ← lambdaMetaTelescope template.proof (some template.arity)
  return { proof := template.proof.beta pending, pending }

/-- Check that an index occurs in this fact collection or its local values. -/
def LinearFacts.indexInScope (facts : LinearFacts) (argument : Expr) : Bool :=
  facts.localValues.contains argument ||
    facts.indexSources.any (fun source => (source.find? (· == argument)).isSome)

/-- Find an exact proof in the collection or the live local context. -/
def LinearFacts.exactProof? (facts : LinearFacts) (goal : Expr) : MetaM (Option Expr) := do
  if let some proof := facts.byType[goal]? then return some proof
  if let some proof := facts.exactProofs.byType[goal]? then return some proof
  -- Structural rules can open an index and its membership after the pool was built.
  (← getLCtx).findDeclM? fun declaration => do
    if declaration.isImplementationDetail || declaration.type != goal then return none
    unless ← Morew.Elab.Evidence.complete declaration.toExpr do return none
    return some declaration.toExpr

-- Retry whole-proposition matching at normalized coordinates without retaining
-- assignments from the unsuccessful raw match.
private def exactTypeMatcher (goal : Expr) : SearchM (Expr → SearchM Bool) := do
  let normalizedGoalRef ← IO.mkRef (none : Option Expr)
  let sameType (type goal : Expr) : MetaM Bool :=
    commitWhen <| withReducible (isDefEq type goal)
  return fun type => do
    if ← sameType type goal then return true
    let normalizedType ← reduceLinearCoordinates type spend
    let normalizedGoal ← match ← normalizedGoalRef.get with
      | some normalized => pure normalized
      | none =>
        let normalized ← reduceLinearCoordinates goal spend
        normalizedGoalRef.set (some normalized)
        pure normalized
    unless normalizedType != type || normalizedGoal != goal do return false
    unless ← spend do return false
    sameType normalizedType normalizedGoal

/-- Compare already ground propositions without using unification to select an index. -/
def LinearFacts.reducibleProof? (facts : LinearFacts) (goal : Expr) :
    SearchM (Option Expr) := do
  if goal.hasMVar then return none
  let goalHead ← scopedProofHead? goal
  let matchesGoal ← exactTypeMatcher goal
  let matchesType (type : Expr) : SearchM Bool := do
    let type ← instantiateMVars type
    if type.hasMVar then return false
    unless (← scopedProofHead? type) == goalHead do return false
    unless ← isProp type do return false
    unless ← spend do return false
    controlAt MetaM fun run => withoutModifyingState <| run (matchesGoal type)
  let mut tried : ExprSet := {}
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail || tried.contains declaration.type then continue
    if ← matchesType declaration.type then
      if ← Morew.Elab.Evidence.complete declaration.toExpr then
        return some declaration.toExpr
    else
      tried := tried.insert declaration.type
  for (type, proof) in facts.exactProofs.byType do
    if tried.contains type then continue
    if ← matchesType type then return some proof
    tried := tried.insert type
  for (type, proof) in facts.byType do
    if tried.contains type then continue
    if ← matchesType type then return some proof
  return none

private def LinearFacts.scopedPremiseProof (facts : LinearFacts) (goal : Expr) :
    SearchM (Option Expr) := do
  if goal.hasMVar then return none
  if let some proof ← facts.exactProof? goal then return some proof
  facts.reducibleProof? goal

/-- Match the whole premise and discharge only exact hypotheses from the live scope. -/
def scopedExactProof (goal : Expr) (facts : LinearFacts) : SearchM (Option Expr) := do
  let some head ← scopedProofHead? goal | return none
  let some templates := facts.exactProofs.byHead[head]? | return none
  let matchesGoal ← exactTypeMatcher goal
  for template in templates do
    unless ← spend do return none
    if let some proof ← attempt goal do
        controlAt MetaM fun run => withoutModifyingState <| withNewMCtxDepth <| run do
          let fact ← template.openFact
          unless ← matchesGoal (← inferType fact.proof) do return none
          for parameter in fact.pending do
            let argument ← instantiateMVars parameter
            let type ← instantiateMVars (← inferType argument)
            if ← isProp type then
              if argument.isMVar then
                let some proof ← facts.scopedPremiseProof type | return none
                argument.mvarId!.assign proof
            else
              unless !argument.hasMVar &&
                  ((goal.find? (· == argument)).isSome || facts.indexInScope argument) do
                return none
          return some (← instantiateMVars fact.proof) then
      return some proof
  return none

private def linearArithmetic (goal : Expr) (facts : Array Expr) : MetaM Expr :=
  State.withInstances `_dcpLinear
    [q(inferInstance : Field ℝ), q(inferInstance : LinearOrder ℝ),
      q(inferInstance : IsStrictOrderedRing ℝ), q(inferInstance : LE ℝ),
      q(inferInstance : LT ℝ), q(inferInstance : HAdd ℝ ℝ ℝ),
      q(inferInstance : HSub ℝ ℝ ℝ), q(inferInstance : HMul ℝ ℝ ℝ),
      q(inferInstance : Neg ℝ)] do
    let (goal, facts) ← normalizeArithmeticComparisons goal facts
    let result ← mkFreshExprMVar goal.expr
    Mathlib.Tactic.Linarith.linarith true facts.toList {} result.mvarId!
    goal.mkEqMPR (← instantiateMVars result)

/-- Try linear arithmetic with canonical real instances and checked comparisons. -/
def attemptLinearArithmetic (goal : Expr) (facts : Array Expr) : SearchM (Option Expr) :=
  attempt goal do
    return some (← linearArithmetic goal facts)

/-- Try arithmetic on the connected comparisons and record completed trials. -/
def tryFocusedLinearFacts (goal : Expr) (linear : LinearFacts)
    (checkThresholds : Bool := true) :
    SearchM (Option Expr × LinearFacts) := do
  if let some proof := linear.byType[goal]? then return (some proof, linear)
  if linear.proofs.isEmpty then return (none, linear)
  let structural := (← read).intrinsic?.any (·.pass == .structural)
  if structural && checkThresholds then
    if let some proof ← tryClosedThreshold goal linear.proofs then return (some proof, linear)
  let relevant ← linear.focusedComparisons goal
  let trial := some (goal, relevant)
  if relevant.isEmpty || trial == linear.focusedArithmetic? then return (none, linear)
  -- An isolated bound on the same term is handled above. Use arithmetic when
  -- a bound constrains the variable terms of an affine endpoint in the goal.
  if structural && relevant.size == 1 then
    let comparison ← inferType relevant[0]!
    let hasArithmetic := fun comparison =>
      (comparisonEndpoints comparison).any (fun term => (arithmeticApplication? term).isSome)
    unless comparison.isAppOf ``Eq || hasArithmetic comparison do
      let some order ← signSearchOrder goal | return (none, linear)
      unless #[order.left, order.right].any
          (fun term => term.hasFVar && (arithmeticApplication? term).isSome) do
        return (none, linear)
      let terms ← comparisonTerms comparison (opaqueNonlinear := true)
      let goalTerms := (← comparisonTerms goal (opaqueNonlinear := true)).map comparisonTermKey
      unless !terms.isEmpty && terms.all (fun term => goalTerms.contains (comparisonTermKey term)) do
        return (none, linear)
  let compare : SearchM (Option Expr × LinearFacts) := do
    unless ← spend do return (none, linear)
    let proof ← attemptLinearArithmetic goal relevant
    return (proof, { linear with focusedArithmetic? := trial })
  let some intrinsic := (← read).intrinsic? | return ← compare
  let wasConnected ← intrinsic.connectedArithmetic.get
  intrinsic.connectedArithmetic.set true
  let result ← compare
  if result.1.isNone then intrinsic.connectedArithmetic.set wasConnected
  return result

end Morew.Elab.DCP.Evidence.Search
