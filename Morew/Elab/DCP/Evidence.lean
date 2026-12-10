/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Evidence.Rules
public import Morew.Elab.Evidence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith

public meta import Morew.Elab.DCP.Evidence.Comparison
public meta import Morew.Elab.Finite
public meta import Morew.Elab.RealOrder

/-! Bounded proof search for DCP domain obligations.

The comparison search assembles local proofs, specializes scoped bounds at
observed indices, and collects structural signs and certified ranges. It uses
linear arithmetic on the resulting bounds connected to the goal. The search
shares the caller's allowance and returns checked proofs of the original
propositions. -/

public meta section

namespace Morew.Elab.DCP.Evidence

open Lean Lean.Meta Qq Comparison

/-- Additional proof rules using the current search. `prove` discharges premises;
`useFact` specializes a complete fact to the requested goal. -/
abbrev RuleProvider := (goal : Expr) → (prove : Expr → MetaM (Option Expr)) →
  (useFact : Expr → MetaM (Option Expr)) → MetaM (Option Expr)

/-- Supply proved ranges of expressions occurring in the requested sources.
Premises use the current search. To combine comparisons across calls to `useFact`,
their proofs must use only the caller's local variables and declarations. -/
abbrev RangeProvider := (sources : Array Expr) → (prove : Expr → MetaM (Option Expr)) →
  (useFact : Expr → MetaM (Option Expr)) → MetaM (Option Expr)

/-- Select arguments for the leading binders of each checked function before opening
its ranges. The same arguments specialize its certificates in the caller's scope,
where they remain usable after the callback returns. -/
abbrev CheckedRanges := (proceed : MetaM Bool) →
  (specialize : Expr → MetaM (Array (Array Expr))) →
  (useFact : Array (Array Expr) → Expr → MetaM (Option Expr)) → MetaM (Option Expr)

/-- Why a bounded evidence search ended without a proof. A limit records that
some branch reached it; successful alternatives still take precedence. -/
inductive Failure where
  /-- No applicable proof was found. -/
  | unavailable
  /-- The available step allowance prevented a branch from completing. -/
  | steps
  /-- An obligation or Lean recursion depth limit was reached. -/
  | depth
  /-- The evidence search reached its internal heartbeat limit. -/
  | heartbeats
  deriving Inhabited, BEq

private structure SearchState where
  exhausted : Bool := false
  depthLimited : Bool := false

private inductive ComparisonSearch where
  | disabled | direct | full
  deriving BEq

-- Close a proof over its scope before retaining it for specialization.
private structure ScopedTemplate where
  proof : Expr
  arity : Nat

private inductive ScopedProofHead where
  | const (name : Name)
  | fvar (id : FVarId)
  deriving BEq, Hashable

private structure ExactProofs where
  byType : ExprMap Expr := {}
  byHead : Std.HashMap ScopedProofHead (Array ScopedTemplate) := {}

-- Use canonical keys for connectivity and keep typed terms for specialization.
private structure ComparisonTerm where
  expr : Expr
  key : Expr

private structure ComparisonGraph where
  view? : Option (UInt64 × Bool) := none
  terms : Array (Array ComparisonTerm) := #[]
  occurrences : ExprMap (Array Nat) := {}

-- These complete proofs and templates belong to this goal's local scope.
private structure LinearFacts where
  proofs : Array Expr := #[]
  byType : ExprMap Expr := {}
  graph : ComparisonGraph := {}
  exactProofs : ExactProofs := {}
  sourceTypes : ExprSet := {}
  families : Array (Array ScopedTemplate) := #[]
  indexSources : Array Expr := #[]
  localValues : Array Expr := #[]
  focusedArithmetic : Array Expr := #[]

private inductive IntrinsicPass where
  | structural | comparison
  deriving BEq

private structure IntrinsicEvidence where
  linear : LinearFacts
  connectedArithmetic : IO.Ref Bool
  pass : IntrinsicPass := .comparison

private structure Context where
  facts : Array Expr
  indexFacts : Array Expr
  extra : Expr → MetaM (Option Expr)
  charge : MetaM Bool
  remaining? : Option (MetaM Nat)
  rules : RuleProvider
  ranges : Option RangeProvider
  checkedRanges : Option CheckedRanges
  evaluation? : Option (Expr × Expr) := none
  comparisonSearch : ComparisonSearch := .full
  intrinsic? : Option IntrinsicEvidence := none
  active : ExprSet := {}

private abbrev SearchM := ReaderT Context (StateRefT SearchState MetaM)

-- Restrict comparison search without disabling structural rules or supplied proofs.
private def withComparisonSearch (mode : ComparisonSearch) (action : SearchM α) : SearchM α :=
  withReader (fun context => { context with comparisonSearch := mode }) action

private def spend : SearchM Bool := do
  if ← (← read).charge then return true
  modify fun state => { state with exhausted := true }
  return false

private def withinDepth (depth : Nat) : SearchM Bool := do
  if depth < 64 then return true
  modify fun state => { state with depthLimited := true }
  return false

-- Restore failed unification and auxiliary declarations without restoring the search budget.
private def attemptProof (goal? : Option Expr) (action : SearchM (Option Expr)) :
    SearchM (Option Expr) := do
  let saved ← (saveState : MetaM SavedState)
  let result ← try
    let some proof ← action | pure none
    let proof ← instantiateMVars proof
    if ← Morew.Elab.Evidence.complete proof then
      let type ← inferType proof
      let valid ← match goal? with
        | some goal => isDefEq type goal
        | none => isProp type
      pure (if valid then some proof else none)
    else pure none
  catch exception =>
    if exception.isInterrupt || exception.isMaxRecDepth || exception.isMaxHeartbeat then
      saved.restore
      setEnv saved.core.env
      throw exception
    pure none
  if result.isNone then
    saved.restore
    setEnv saved.core.env
  return result

private def attempt (goal : Expr) (action : SearchM (Option Expr)) : SearchM (Option Expr) :=
  attemptProof (some goal) action

private def canonical (source expected : Expr) (operands : Nat) : MetaM Bool := do
  return (← Expr.operationPrefixMismatch? source expected operands).isNone

-- Preprocessing can create auxiliary lemmas. Keep the rules in the same
-- environment as their declarations and respect their export visibility.
private initialize membershipExtension : EnvExtension (Option SimpTheorems × Option SimpTheorems) ←
  registerEnvExtension (pure (none, none)) (asyncMode := .local)

private def membershipContext : MetaM Simp.Context := do
  let environment ← getEnv
  let (internal, exported) := membershipExtension.getState environment
  let exporting := environment.isExporting
  let theorems? := if exporting then exported else internal
  let theorems ← if let some theorems := theorems? then pure theorems
    else do
      let mut theorems : SimpTheorems := {}
      for name in #[``Set.mem_univ, ``Set.mem_setOf_eq, ``Set.mem_inter_iff,
          ``Set.mem_Ioi, ``Set.mem_Iio, ``Set.mem_Ici, ``Set.mem_Iic,
          ``Set.mem_Icc, ``Set.mem_Ico, ``Set.mem_Ioc, ``Set.mem_Ioo, ``Set.mem_pi] do
        theorems ← theorems.addConst name
      let updated := if exporting then (internal, some theorems) else (some theorems, exported)
      modifyEnv fun env => membershipExtension.setState env updated
      pure theorems
  Simp.mkContext (config := { zeta := false, contextual := false })
    (simpTheorems := #[theorems])

-- Projected certificate domains may not match the membership simp rules.
-- Expose their predicates without reducing the instances of real comparisons.
private def reduceMembership (expression : Expr) : MetaM Expr :=
  whnfHeadPred expression fun expression =>
    pure (!(expression.isForall || #[``And, ``Or, ``Not, ``Eq, ``Ne, ``LE.le, ``LT.lt,
      ``True, ``False].any expression.isAppOf))

private def exposeMembership? (proof type : Expr) : MetaM (Option Expr) := do
  unless type.isAppOf ``Membership.mem do return none
  let simplified ← simp type (← membershipContext)
  if simplified.1.expr != type then return some (← simplified.1.mkEqMP proof)
  let reduced ← reduceMembership type
  if reduced != type then return some (← mkAppOptM ``id #[some reduced, some proof])
  return none

private def availableFacts : SearchM (Array Expr × ExprMap Expr) := do
  let mut facts := #[]
  let mut byType : ExprMap Expr := {}
  for proof in (← read).facts do
    let type ← inferType proof
    unless byType.contains type do
      byType := byType.insert type proof
      facts := facts.push proof
  for declaration in ← getLCtx do
    if !declaration.isImplementationDetail && !byType.contains declaration.type &&
        (← isProp declaration.type) &&
        (← Morew.Elab.Evidence.complete declaration.toExpr) then
      byType := byType.insert declaration.type declaration.toExpr
      facts := facts.push declaration.toExpr
  return (facts, byType)

private structure ScopedFact where
  proof : Expr
  pending : Array Expr := #[]

private def ScopedFact.apply (fact : ScopedFact) (argument : Expr) : ScopedFact :=
  { proof := mkApp fact.proof argument, pending := fact.pending.push argument }

private inductive FactMode where
  | scoped
  | complete
  deriving BEq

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

private partial def linearTemplates (proof : Expr) (parameters : Array Expr := #[])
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
  let type ← whnf type
  if let .forallE name domain _ info := type then
    return ← withLocalDecl name info domain fun argument =>
      linearTemplates (mkApp proof argument) (parameters.push argument) exactProofs?
  if type.isAppOfArity ``And 2 then
    let left ← linearTemplates (← mkAppM ``And.left #[proof]) parameters exactProofs?
    let right ← linearTemplates (← mkAppM ``And.right #[proof]) parameters exactProofs?
    return left ++ right
  return #[]

private def ScopedTemplate.openFact (template : ScopedTemplate) : MetaM ScopedFact := do
  let (pending, _, _) ← lambdaMetaTelescope template.proof (some template.arity)
  return { proof := template.proof.beta pending, pending }

private def LinearFacts.indexInScope (facts : LinearFacts) (argument : Expr) : Bool :=
  facts.localValues.contains argument ||
    facts.indexSources.any (fun source => (source.find? (· == argument)).isSome)

private def LinearFacts.exactProof? (facts : LinearFacts) (goal : Expr) : MetaM (Option Expr) := do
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

-- Compare already ground propositions without using unification to select an index.
private def LinearFacts.reducibleProof? (facts : LinearFacts) (goal : Expr) :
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

-- Match the whole premise and discharge only exact hypotheses from the live scope.
private def scopedExactProof (goal : Expr) (facts : LinearFacts) : SearchM (Option Expr) := do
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

private def comparisonEndpoints (comparison : Expr) : Array Expr :=
  let args := comparison.getAppArgs
  #[args[args.size - 2]!, args[args.size - 1]!]

-- Relevant source indices and indices already in scope may instantiate quantified
-- evidence. Arbitrary real expressions are never enumerated as quantified arguments.
private def linearArguments (sources : Array Expr) : SearchM (Array Expr) := do
  let mut pending := sources.toList
  let mut seen : ExprSet := {}
  let mut arguments := #[]
  while let expression :: rest := pending do
    pending := rest
    if seen.contains expression || expression.hasLooseBVars then continue
    seen := seen.insert expression
    unless ← spend do break
    let type ← inferType expression
    unless expression.isSort || (← isProp type) || (← isType expression) ||
        (← isDefEq type q(ℝ)) || !(← Morew.Elab.Evidence.complete expression) do
      arguments := arguments.push expression
    -- A real coefficient's representation does not provide an index.
    if expression.isAppOfArity ``OfNat.ofNat 3 && (← isDefEq type q(ℝ)) then continue
    match expression with
    | .app function argument => pending := function :: argument :: pending
    | .proj _ _ value | .mdata _ value => pending := value :: pending
    | _ => pure ()
  return arguments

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

private def attemptLinearArithmetic (goal : Expr) (facts : Array Expr) : SearchM (Option Expr) :=
  attempt goal do
    return some (← linearArithmetic goal facts)

-- Whole-expression bounds can avoid recursive sign searches for operands.
private def tryLinearBeforeSignRules (goal : Expr) : MetaM Bool := do
  let some (sign, value) ← signView? goal | return false
  let function := value.getAppFn
  return value.isProj || (value.isApp && (function.isFVar || function.isProj)) ||
    function.isConstOf ``HAdd.hAdd || function.isConstOf ``HSub.hSub ||
    (function.isConstOf ``Real.sqrt && sign == .positive)

-- Closed applications can supply an index for an offered range. Arithmetic
-- endpoints can supply several indices through their operands.
private partial def hasClosedRangeAnchor (term : Expr) : Bool :=
  if let some (_, operands) := arithmeticApplication? term then
    operands.any hasClosedRangeAnchor
  else
    term.isProj || (term.isApp && !term.isAppOfArity ``OfNat.ofNat 3 && !isNumeralCast term)

-- Keep projections and function applications intact as arithmetic terms.
private def comparisonTerms (comparison : Expr) (seen : ExprSet := {})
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
    if openTerm || hasClosedRangeAnchor term then
      terms := terms.push term
  return terms

private def comparisonTargets (comparisons : Array Expr) (closedRangeAnchors : Bool := false) :
    MetaM (Array Expr) := do
  let mut seen : ExprSet := {}
  let mut targets := #[]
  for comparison in comparisons do
    let endpoints := (comparisonEndpoints comparison).filter fun term =>
      term.hasFVar || (closedRangeAnchors && hasClosedRangeAnchor term)
    let terms ← comparisonTerms comparison (opaqueNonlinear := true)
      (closedRangeAnchors := closedRangeAnchors)
    for term in endpoints ++ terms do
      unless seen.contains term do
        seen := seen.insert term
        targets := targets.push term
  return targets

private def hasLocalHead (term : Expr) : Bool :=
  let head := term.getAppFn
  head.isFVar || head.isProj

private def ComparisonGraph.add (graph : ComparisonGraph) (comparison : Expr) :
    MetaM ComparisonGraph := do
  let terms : Array ComparisonTerm :=
    (← comparisonTerms comparison (opaqueNonlinear := true)).map fun term =>
      ⟨term, comparisonTermKey term⟩
  let index := graph.terms.size
  let mut occurrences := graph.occurrences
  for term in terms do
    let key := term.key
    occurrences := occurrences.insert key ((occurrences[key]?.getD #[]).push index)
  return { graph with terms := graph.terms.push terms, occurrences }

-- A range callback can change how structural projections and matchers reduce.
private def comparisonGraphView? : MetaM (Option (UInt64 × Bool)) := do
  let context ← readThe Meta.Context
  -- Custom unfolding predicates and selected local lets have no configuration key.
  if context.customCanUnfoldPredicate?.isSome || !context.zetaDeltaSet.isEmpty then return none
  return some (context.configKey, (← getEnv).isExporting)

private def LinearFacts.comparisonGraph (facts : LinearFacts) (view? : Option (UInt64 × Bool)) :
    MetaM ComparisonGraph := do
  if view?.isSome && view? == facts.graph.view? then return facts.graph
  let mut graph : ComparisonGraph := { view? }
  for proof in facts.proofs do
    graph ← graph.add (← inferType proof)
  return graph

private def LinearFacts.add (facts : LinearFacts) (proof : Expr) : MetaM LinearFacts := do
  let type ← inferType proof
  if facts.byType.contains type then return facts
  let view? ← comparisonGraphView?
  let graph ← if view?.isSome then (← facts.comparisonGraph view?).add type
    else pure {}
  return { facts with
    proofs := facts.proofs.push proof, byType := facts.byType.insert type proof, graph }

-- Admit a complete proof of an already recognized comparison.
private def LinearFacts.addGroundComparison (facts : LinearFacts) (proof type comparison : Expr) :
    SearchM LinearFacts := do
  let comparison ← normalizeComparisonOperands comparison spend
  if facts.byType.contains comparison then return facts
  let proof ← if type == comparison then pure proof
    else mkAppOptM ``id #[some comparison, some proof]
  facts.add proof

-- Comparisons can establish a bound through intermediate terms. Follow shared
-- terms without entering the arguments of opaque nonlinear expressions.
private def LinearFacts.focusedComparisons (facts : LinearFacts) (goal : Expr) :
    MetaM (Array Expr) := do
  let graph ← facts.comparisonGraph (← comparisonGraphView?)
  let mut relevant : Std.HashSet Nat := {}
  for index in [:facts.proofs.size] do
    if graph.terms[index]!.isEmpty then relevant := relevant.insert index
  let terms ← comparisonTerms goal (opaqueNonlinear := true)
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

-- Estimate the initial batch size from distinct terms without an existing bound.
private def comparisonWidth (goal : Expr) (proofs : Array Expr) : MetaM Nat := do
  let mut bounded : ExprSet := {}
  for proof in proofs do
    let args := (← inferType proof).getAppArgs
    bounded := (bounded.insert args[args.size - 2]!).insert args[args.size - 1]!
  return (← comparisonTerms goal bounded).size

-- A sum's membership proof can determine an index absent from its summand.
private partial def completeRangeArguments (parameters facts : Array Expr) :
    SearchM (Option (Array Expr)) := do
  let arguments ← parameters.mapM instantiateMVars
  unless arguments.any (·.hasMVar) do return some arguments
  let pending := arguments.filter (·.isMVar)
  let some first := pending[0]? | return none
  let premise? ← pending.findM? fun parameter => do isProp (← inferType parameter)
  let parameter := premise?.getD first
  let type ← inferType parameter
  let candidates ← if premise?.isSome then pure facts else do
    -- A uniform coordinate can omit its index without a matching membership premise.
    let mut locals := #[]
    for declaration in ← getLCtx do
      unless declaration.isImplementationDetail do
        locals := locals.push declaration.toExpr
    pure locals.reverse
  -- Later premises can depend on this choice. Keep it only if it leads to a
  -- complete specialization.
  for candidate in candidates do
    unless ← spend do return none
    let completed ← controlAt MetaM fun run => withoutModifyingState <| run do
      unless ← withReducible (isDefEq type (← inferType candidate)) do return none
      parameter.mvarId!.assign candidate
      completeRangeArguments parameters facts
    if completed.isSome then return completed
  return none

-- Match a closed range family at the current decision point. Candidate indices
-- come from occurrences of this function in the goal and its local premises.
private def checkedSpecializations (goal function point pointType : Expr) (facts : Array Expr) :
    SearchM (Array (Array Expr)) := do
  unless ← spend do return #[]
  let type ← whnf (← inferType function)
  let .forallE _ input output _ := type | return #[]
  if output.isConstOf ``Real then
    unless ← withReducible (isDefEq input pointType) do return #[]
    let application ← Expr.reduceStructure (mkApp function point)
    let value ← normalizeComparisonOperand application spend
    return if (goal.find? (· == value)).isSome then #[#[]] else #[]
  controlAt MetaM fun run => withoutModifyingState <| run do
    let (arguments, _, output) ← forallMetaTelescopeReducing type
    unless output.isConstOf ``Real && arguments.size > 1 do return #[]
    unless ← withReducible (isDefEq (← inferType arguments.back!) pointType) do return #[]
    let parameters := arguments.extract 0 (arguments.size - 1)
    let application ← Expr.reduceStructure (mkAppN function (parameters.push point))
    let value ← normalizeComparisonOperand application spend
    let mut pending := [goal]
    let mut seen : ExprSet := {}
    let mut result := #[]
    let facts := facts.reverse
    while let term :: rest := pending do
      pending := rest
      if term.hasLooseBVars || seen.contains term then continue
      seen := seen.insert term
      unless ← spend do break
      if term.getAppFn == value.getAppFn && term.getAppNumArgs == value.getAppNumArgs then
        let specialized ← controlAt MetaM fun run => withoutModifyingState <| run do
          unless ← withReducible (isDefEq value term) do return none
          completeRangeArguments parameters facts
        if let some arguments := specialized then
          unless result.contains arguments do result := result.push arguments
      match term with
      | .app .. => pending := term.getAppArgs.toList ++ pending
      | .proj _ _ value | .mdata _ value => pending := value :: pending
      | _ => pure ()
    return result

-- Intrinsic rules are speculative: reserve most of the caller's allowance for
-- whole-expression bounds. Every attempted step still charges the shared budget.
-- Local slice exhaustion is not a failure of the overall evidence search.
private def withIntrinsicBudget (linear : LinearFacts) (search : SearchM (Option α))
    (pass : IntrinsicPass := .comparison) : SearchM (Option α) := do
  let context ← read
  let allowance ← match context.remaining? with
    | some remaining => pure (min 32 ((← remaining) / 4))
    | none => pure 32
  let core ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - core.initHeartbeats
  let heartbeats := core.maxHeartbeats - elapsed
  let structuralLimit := elapsed + heartbeats / 8
  let arithmeticLimit := elapsed + heartbeats / 4
  if allowance == 0 || structuralLimit == elapsed then return none
  let remaining ← IO.mkRef allowance
  let connectedArithmetic ← IO.mkRef false
  let charge : MetaM Bool := do
    -- Reserve the extra time for a selected comparison and its proof.
    unless ← connectedArithmetic.get do
      if (← IO.getNumHeartbeats) - core.initHeartbeats ≥ structuralLimit then return false
    let steps ← remaining.get
    if steps == 0 then return false
    remaining.set (steps - 1)
    context.charge
  let action : MetaM (Option α) :=
    (search.run { context with
      intrinsic? := some { linear, connectedArithmetic, pass }
      facts := context.facts ++ linear.proofs
      charge := charge
      remaining? := some remaining.get }).run' {}
  let saved ← (saveState : MetaM SavedState)
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun core => { core with maxHeartbeats := arithmeticLimit })
      (liftM (m := MetaM) action))
    fun exception => do
      saved.restore
      setEnv saved.core.env
      if exception.isMaxRecDepth then return none
      unless exception.isMaxHeartbeat do throw exception
      Core.checkMaxHeartbeats "DCP intrinsic evidence"
      return none

private def hasNonnegativeSignRule (value : Expr) : Bool :=
  #[``Real.exp, ``Real.sqrt, ``abs, ``PosPart.posPart, ``HPow.hPow].any
    (value.getAppFn.isConstOf ·)

private def hasGeneralSignRule (value : Expr) : Bool :=
  #[``HMul.hMul, ``HSMul.hSMul, ``HDiv.hDiv, ``Inv.inv, ``Min.min, ``Max.max,
    ``Finset.sum].any (value.getAppFn.isConstOf ·)

private def proveNumeric (goal : Expr) : SearchM (Option Expr) := do
  -- Numeric evaluation requires a closed proposition after resolving local lets.
  let numericGoal ← zetaReduce goal (beta := false)
  if !numericGoal.hasFVar then
    if let some proof ← attempt goal do
        let proof ← RealOrder.withInstances do
          let ⟨true, proof⟩ ← Mathlib.Meta.NormNum.deriveBool numericGoal
            | throwError "closed numerical evidence was not established"
          return proof
        pure (some proof) then
      return some proof
  return none

private def isClosedExpression (value : Expr) : Bool :=
  !value.hasFVar && !value.hasMVar && !value.hasLooseBVars

private def differenceOrder (sign : Sign) (a b : Expr) : OrderGoal :=
  match sign with
  | .nonneg => ⟨b, a, false⟩
  | .positive => ⟨b, a, true⟩
  | .nonpos => ⟨a, b, false⟩
  | .negative => ⟨a, b, true⟩

-- Determine which side of a comparison needs a sign, including signs of differences.
private def signSearchOrder (goal : Expr) : MetaM (Option OrderGoal) := do
  if let some (sign, value) ← signView? goal then
    if let some (``HSub.hSub, operands) := arithmeticApplication? value then
      let a : Q(ℝ) := operands[0]!
      let b : Q(ℝ) := operands[1]!
      if ← canonical value q($a - $b) 2 then return some (differenceOrder sign a b)
  return OrderGoal.ofComparison? goal

-- Match the coefficient-free operand in the same structural view as local
-- comparison discovery. Its proof is checked separately.
private def closedScale? (value endpoint : Expr) : MetaM (Option (Expr × Bool)) := do
  let some (head, operands) := arithmeticApplication? value | return none
  unless head == ``HMul.hMul || head == ``HSMul.hSMul do return none
  let a := operands[0]!
  let b := operands[1]!
  if isClosedExpression a && (← Expr.reduceStructure b (preserveLets := true)) == endpoint then
    return some (a, true)
  if isClosedExpression b && (← Expr.reduceStructure a (preserveLets := true)) == endpoint then
    return some (b, false)
  return none

private def removeClosedScale (bound : OrderGoal) (proof endpoint : Expr) (lower : Bool) :
    SearchM (Option (OrderGoal × Expr)) := do
  let (_, normalized) ← normalizeArithmeticComparisons bound.expr #[proof]
  let proof := normalized[0]!
  let some bound := OrderGoal.ofComparison? (← inferType proof) | return none
  let value := bound.endpoint (!lower)
  unless value.isAppOf ``HMul.hMul do return none
  let some (factor, factorLeft) ← closedScale? value endpoint | return none
  let some positive ← proveNumeric (signGoal .positive factor) | return none
  return some (← bound.cancelPositiveFactor proof endpoint factor positive lower factorLeft)

-- Strengthen a known bound by comparing its closed endpoint with the requested
-- threshold. Keep general arithmetic for comparisons that need more facts.
private def tryClosedThreshold (goal : Expr) (proofs : Array Expr) : SearchM (Option Expr) := do
  let some target := OrderGoal.ofComparison? goal | return none
  let lower := isClosedExpression target.left
  if lower == isClosedExpression target.right then return none
  let shared := !lower
  let endpoint := target.endpoint shared
  for proof in proofs do
    Core.checkSystem "DCP closed comparison bounds"
    let some bound := OrderGoal.ofComparison? (← inferType proof) | continue
    unless isClosedExpression (bound.endpoint lower) do continue
    let value := bound.endpoint shared
    let unscaled ← if endpoint == value then pure true else do
      pure ((← Expr.reduceStructure endpoint (preserveLets := true)) ==
        (← Expr.reduceStructure value (preserveLets := true)))
    if unscaled && target.strict && !bound.strict && target.endpoint lower == bound.endpoint lower then
      continue
    let normalized ← if unscaled then pure endpoint else
      Expr.reduceStructure endpoint (preserveLets := true)
    unless unscaled || (← closedScale? value normalized).isSome do continue
    unless ← spend do return none
    if let some result ← attempt goal do
        let candidate ← if unscaled then pure (some (bound, proof))
          else removeClosedScale bound proof normalized lower
        let some (bound, proof) := candidate | return none
        let residual := { target.replace shared (bound.endpoint lower)
          with strict := target.strict && !bound.strict }
        if residual.strict && residual.left == residual.right then return none
        let some numerical ← proveNumeric residual.expr | return none
        if lower then
          residual.transProof bound numerical proof target.strict
        else bound.transProof residual proof numerical target.strict then
      return some result
  return none

mutual

private partial def fromRules (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  let rules := (← read).rules
  attempt goal <| controlAt MetaM fun run =>
    rules goal (fun premise => run (proveCore premise (depth + 1))) (fun fact => run do
      unless (← isProp (← inferType fact)) &&
          (← Morew.Elab.Evidence.complete fact) do return none
      fromFact goal fact depth .default)

private partial def tryIntrinsic (goal : Expr) (depth : Nat) (linear : LinearFacts) :
    SearchM (Option Expr) :=
  attempt goal <| withIntrinsicBudget linear (proveStructural goal depth)

private partial def proveIntrinsicPremise (goal : Expr) (depth : Nat)
    (intrinsic : IntrinsicEvidence) : SearchM (Option Expr) := do
  if let some proof ← intrinsic.linear.exactProof? goal then return some proof
  if let some proof ← attempt goal do
      (← read).extra goal then
    return some proof
  let structuralPass := intrinsic.pass == .structural
  let comparison? ← realComparison? goal
  if comparison?.isNone then
    if let some proof ← scopedExactProof goal intrinsic.linear then return some proof
    if let some proof ← intrinsic.linear.reducibleProof? goal then return some proof
  if structuralPass && !goal.hasFVar then return ← proveNumeric goal
  let comparison? ← comparison?.mapM (normalizeComparisonOperands · spend)
  let structuralGoal := comparison?.getD goal
  let canDecompose ← if structuralPass then do
    match ← signView? structuralGoal with
    | some (_, value) => pure (!hasLocalHead (← Expr.reduceStructure value (preserveLets := true)))
    | none => pure comparison?.isNone
  else pure true
  let structural :=
    if canDecompose then attempt goal (proveStructural structuralGoal depth)
    else pure none
  let linear := { intrinsic.linear with focusedArithmetic := #[] }
  let some comparison := comparison? | return ← structural
  let (proof, linear) ← tryFocusedLinearFacts comparison linear
  if proof.isSome then return proof
  if linear.families.isEmpty then return ← structural
  if structuralPass && canDecompose then
    -- Check a bound on the whole premise before requesting signs of its operands.
    -- Reserve the rest of the intrinsic allowance for the structural rule.
    let endpoints := (comparisonEndpoints comparison).filter (·.hasFVar)
    let matched ← withIntrinsicBudget linear (some <$>
      specializeLocalComparisons comparison endpoints linear depth (followLinks := false))
      (pass := .structural)
    if let some (some proof, _) := matched then return some proof
    if let some proof ← structural then return some proof
    let some (_, specialized) := matched | return none
    return (← tryFocusedLinearFacts comparison specialized (checkThresholds := false)).1
  let targets ← comparisonTargets #[comparison]
  -- Try known bounds at these indices before decomposing the expression.
  if targets.any (fun term => term.isApp && hasLocalHead term) then
    let (proof, specialized) ← specializeLocalComparisons comparison targets linear depth
    if proof.isSome then return proof
    if structuralPass then return none
    return ← withReader
      (fun context => { context with
        intrinsic? := some { intrinsic with linear := specialized }
        facts := context.facts ++ specialized.proofs }) structural
  if let some proof ← structural then return some proof
  return (← specializeLocalComparisons comparison targets linear depth).1

private partial def proveCore (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  unless ← spend do return none
  unless ← withinDepth depth do return none
  let goal ← instantiateMVars goal
  if goal.hasMVar || (← read).active.contains goal then return none
  withReader (fun context => { context with active := context.active.insert goal }) do
    if let some intrinsic := (← read).intrinsic? then
      return ← proveIntrinsicPremise goal depth intrinsic
    let (facts, byType) ← availableFacts
    if let some proof := byType[goal]? then return some proof
    for fact in facts do
      if let some proof ← fromFact goal fact depth .reducible then return some proof
    if let some proof ← attempt goal do
        (← read).extra goal then
      return some proof
    let search := (← read).comparisonSearch
    let comparison? ← if search == .disabled then pure none else
      (← realComparison? goal).mapM (normalizeComparisonOperands · spend)
    let mut linear? := none
    if let some comparison := comparison? then
      if search == .full && (← tryLinearBeforeSignRules comparison) then
        let (result, linear) ← prepareLinear comparison goal facts depth
        if let some proof := result then return some proof
        linear? := some linear
    -- Try structural rules before unrestricted fact matching unfolds unrelated
    -- real-valued expressions. Such comparisons can exhaust the whole allowance.
    let structural ← match linear? with
      | some linear => tryIntrinsic (comparison?.getD goal) depth linear
      | none =>
        let mode := if comparison?.isSome then .direct else search
        attempt goal <| withComparisonSearch mode <|
          proveStructural (comparison?.getD goal) depth
    if let some proof := structural then return some proof
    let mode := if comparison?.isSome then .direct else search
    if let some proof ← withComparisonSearch mode (fromRules goal depth) then
      return some proof
    for fact in facts do
      if let some proof ← withComparisonSearch mode (fromFact goal fact depth .default) then
        return some proof
    let some comparison := comparison? | return none
    proveLinear comparison goal facts depth linear?

-- Complete a scoped comparison using the existing premise solver. Its remaining
-- non-proof arguments may only come from relevant expressions or the current scope.
private partial def completeLinearFact (fact : ScopedFact) (arguments : Array Expr)
    (known : ExprMap Expr) (depth : Nat) (inScope? : Option (Expr → Bool) := none) :
    SearchM (Option Expr) := do
  if !(← withinDepth depth) || !(← spend) then return none
  let comparison ← instantiateMVars (← inferType fact.proof)
  let normalized? ← if comparison.hasMVar then pure none
    else some <$> normalizeComparisonOperands comparison spend
  if let some normalized := normalized? then
    if known.contains normalized then return none
  if let some proof ← attemptProof none do
      let some proof ← solveArguments comparison fact depth | return none
      if let some inScope := inScope? then
        for parameter in fact.pending do
          let argument ← instantiateMVars parameter
          unless inScope argument || (← isProp (← inferType argument)) do return none
      let comparison ← match normalized? with
        | some normalized => pure normalized
        | none => normalizeComparisonOperands (← instantiateMVars comparison) spend
      if known.contains comparison then return none
      if (← inferType proof) == comparison then return some proof
      return some (← mkAppOptM ``id #[some comparison, some proof]) then
    return some proof
  for pending in fact.pending do
    let pending ← instantiateMVars pending
    unless pending.isMVar do continue
    let type ← instantiateMVars (← inferType pending)
    if type.hasMVar || (← isProp type) then continue
    for argument in arguments do
      if let some proof ← attemptProof none do
          unless ← spend do return none
          unless ← withReducible (isDefEq (← inferType argument) type) do return none
          pending.mvarId!.assign argument
          completeLinearFact fact arguments known (depth + 1) inScope? then
        return some proof
    return none
  return none

private partial def specializeLinearFamily (templates : Array ScopedTemplate)
    (arguments : Array Expr) (facts : LinearFacts) (depth : Nat) : SearchM (Option Expr) := do
  for template in templates do
    if let some proof ← attemptProof none do
        completeLinearFact (← template.openFact) arguments facts.byType depth
          (some facts.indexInScope) then
      return some proof
  return none

-- Consume the offered ranges in one traversal. A comparison can prove the goal
-- while its auxiliary declarations are available. Retained comparisons stay in
-- the caller's environment and local context.
private partial def linearWithRanges (goal : Expr) (linear : LinearFacts)
    (depth : Nat) : SearchM (Option Expr) := do
  let some ranges := (← read).ranges | return none
  if !(← withinDepth depth) || !(← spend) then return none
  let connected ← linear.focusedComparisons goal
  let sources := #[goal] ++ (← connected.mapM fun proof => do inferType proof)
  let anchors ← comparisonTargets sources (closedRangeAnchors := true)
  let caller ← getLCtx
  let environment ← getEnv
  let collected ← IO.mkRef linear
  let result ← attempt goal <| withComparisonSearch .direct <| withReader
      (fun context => { context with facts := context.facts ++ linear.proofs }) <|
    controlAt MetaM fun run =>
      ranges sources (fun premise => run (proveCore premise (depth + 1))) (fun fact => run do
        let type ← inferType fact
        unless (← isProp type) && (← Morew.Elab.Evidence.complete fact) do return none
        if linear.sourceTypes.contains type || linear.byType.contains type then return none
        let templates ← linearTemplates fact
        let prepared ← IO.mkRef (← collected.get)
        -- Reuse the insertion while both pools have the same proofs.
        let shared ← IO.mkRef true
        let accept (proof : Expr) : SearchM (Option Expr) := do
          unless (collectFVars {} proof).fvarIds.all caller.contains do return none
          let facts ← (← prepared.get).add proof
          prepared.set facts
          if proof.getUsedConstants.all environment.contains then
            let retained ← if ← shared.get then pure facts else (← collected.get).add proof
            collected.set retained
          else shared.set false
          return facts.byType[goal]?
        let known : SearchM (ExprMap Expr) := return (← prepared.get).byType
        for template in templates do
          if (← get).exhausted then break
          let fact ← template.openFact
          let result ← if template.arity == 0 then do
              let some proof ← completeLinearFact fact #[] (← known) depth | pure none
              accept proof
            else
              matchLinearFact anchors fact known depth (some linear.indexInScope) (accept := accept)
          if result.isSome then return result
        let retained ← collected.get
        let (result, checked) ← tryFocusedLinearFacts goal (← prepared.get)
        collected.set (if retained.proofs == checked.proofs then checked else retained)
        return result)
  if result.isSome then return result
  return (← tryFocusedLinearFacts goal (← collected.get)).1

-- Remember completed arithmetic trials for the connected pool. A denied or
-- interrupted trial leaves the pool available to a later pass.
private partial def tryFocusedLinearFacts (goal : Expr) (linear : LinearFacts)
    (checkThresholds : Bool := true) :
    SearchM (Option Expr × LinearFacts) := do
  if let some proof := linear.byType[goal]? then return (some proof, linear)
  if linear.proofs.isEmpty then return (none, linear)
  let structural := (← read).intrinsic?.any (·.pass == .structural)
  if structural && checkThresholds then
    if let some proof ← tryClosedThreshold goal linear.proofs then return (some proof, linear)
  let relevant ← linear.focusedComparisons goal
  if relevant.isEmpty || relevant == linear.focusedArithmetic then return (none, linear)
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
    return (proof, { linear with focusedArithmetic := relevant })
  let some intrinsic := (← read).intrinsic? | return ← compare
  let wasConnected ← intrinsic.connectedArithmetic.get
  intrinsic.connectedArithmetic.set true
  let result ← compare
  if result.1.isNone then intrinsic.connectedArithmetic.set wasConnected
  return result

-- Specialize scoped bounds at typed terms of the goal, then try their connected
-- comparisons before extending the search to other expressions.
private partial def specializeLocalComparisons (goal : Expr) (initialTargets : Array Expr)
    (initial : LinearFacts) (depth : Nat) (followLinks : Bool := true) :
    SearchM (Option Expr × LinearFacts) := do
  if initial.families.isEmpty || initialTargets.isEmpty then return (none, initial)
  withComparisonSearch .direct do
    let structural := (← read).intrinsic?.any (·.pass == .structural)
    let templates := initial.families.foldl (· ++ ·) #[]
    let graph ← if followLinks then initial.comparisonGraph (← comparisonGraphView?) else pure {}
    -- Follow links at known indices. A new bound can connect another term at
    -- an existing index, but repeatedly generating indices can starve ranges.
    let mut linear := initial
    let mut targets := initialTargets
    let mut scheduled : ExprSet := targets.foldl (·.insert ·) {}
    let mut visited : Std.HashSet Nat := {}
    let mut cursor := 0
    let mut compared := 0
    let mut nextBatch := 2
    while let some target := targets[cursor]? do
      cursor := cursor + 1
      Core.checkSystem "DCP scoped comparison relevance"
      let key := comparisonTermKey target
      let mut neighbors := #[]
      -- A target can enter the complete comparisons through any specialized bound.
      for index in graph.occurrences[key]?.getD #[] do
        if visited.contains index then continue
        visited := visited.insert index
        for term in graph.terms[index]! do
          neighbors := neighbors.push term.expr
      if cursor ≤ initialTargets.size || hasLocalHead target then
        for template in templates do
          if (← get).exhausted then break
          if let some comparison ← attemptProof none do
              matchLinearFact #[target] (← template.openFact) (pure linear.byType) depth
                (some linear.indexInScope) (endpointsOnly := !followLinks) then
            linear ← linear.add comparison
            if structural then
              if let some proof := linear.byType[goal]? then return (some proof, linear)
              if let some proof ← tryClosedThreshold goal #[comparison] then
                return (some proof, linear)
            if followLinks then
              if linear.graph.view?.isSome then
                -- Matching skips known types, so this comparison is last in the index.
                for term in linear.graph.terms.back! do
                  neighbors := neighbors.push term.expr
              else
                neighbors := neighbors ++
                  (← comparisonTerms (← inferType comparison) (opaqueNonlinear := true))
      for endpoint in neighbors do
        if !scheduled.contains endpoint then
          scheduled := scheduled.insert endpoint
          targets := targets.push endpoint
      let count := linear.proofs.size - initial.proofs.size
      -- A link can expose its own bound. Try the connected pool when the
      -- queue drains, or in wider batches when additional targets keep arriving.
      if followLinks && compared < count && (cursor == targets.size || nextBatch ≤ count) then
        let (proof, focused) ← tryFocusedLinearFacts goal linear (checkThresholds := !structural)
        if proof.isSome then return (proof, focused)
        linear := focused
        compared := count
        nextBatch := 2 * count
      if (← get).exhausted then break
    return (none, linear)

-- A MapsTo obligation has already opened its evaluation point and domain hypothesis.
-- Specialize checked ranges there and add each relevant comparison once.
private partial def collectCheckedLinear (goal : Expr) (initial : LinearFacts) :
    SearchM (Option Expr × LinearFacts) := do
  let context ← read
  let some ranges := context.checkedRanges | return (none, initial)
  let some (point, domain) := context.evaluation? | return (none, initial)
  let membership ← mkAppM ``Membership.mem #[domain, point]
  let (facts, byType) ← availableFacts
  let some hypothesis := byType[membership]? | return (none, initial)
  let pointType ← inferType point
  let collected ← IO.mkRef initial
  let width ← comparisonWidth goal initial.proofs
  let next ← IO.mkRef (if width ≤ 1 then 1 else 2 * width)
  let core ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - core.initHeartbeats
  let allowance := (core.maxHeartbeats - elapsed) / 2
  if allowance == 0 then return (none, initial)
  let limit := elapsed + allowance
  let reserve? ← liftM (m := MetaM) <|
    context.remaining?.mapM fun remaining => return (← remaining) / 2
  let proceed : MetaM Bool := do
    if let some reserve := reserve? then
      if let some remaining := context.remaining? then
        if (← remaining) ≤ reserve then return false
    return (← IO.getNumHeartbeats) - core.initHeartbeats < limit
  let inspect {α : Type} (action : SearchM α) : MetaM α :=
    ((action.run { context with charge := do
      if ← proceed then context.charge else pure false }).run' {})
  let result ← controlAt MetaM fun run => State.withIsolatedMVars do
    try
      let retained ← IO.mkRef (← saveState)
      let seen ← IO.mkRef initial.sourceTypes
      let useRange := fun range => do
        let linear? ← inspect do
          let sourceType ← inferType range
          if (← seen.get).contains sourceType ||
              !(← Morew.Elab.Evidence.complete range) then return none
          let type ← Expr.reduceStructure sourceType
          unless type.isAppOfArity ``Set.MapsTo 5 && type.getAppArgs[3]! == domain do return none
          let mut linear ← collected.get
          let templates ← linearTemplates (mkApp2 range point hypothesis)
          for template in templates do
            if template.arity == 0 then
              let type ← inferType template.proof
              linear ← linear.addGroundComparison template.proof type type
              linear := { linear with indexSources := linear.indexSources.push type }
          if ← proceed then
            seen.modify (·.insert sourceType)
            if templates.all (·.arity == 0) then
              linear := { linear with sourceTypes := linear.sourceTypes.insert sourceType }
          return some linear
        let some linear := linear? | return none
        retained.set (← saveState)
        collected.set linear
        -- Use wider batches as more comparisons arrive.
        let count := linear.proofs.size - initial.proofs.size
        if count < (← next.get) then return none
        next.set (2 * count)
        let (proof, updated) ← withTheReader Core.Context
          (fun context => { context with maxHeartbeats := core.maxHeartbeats })
          (run (tryFocusedLinearFacts goal linear))
        collected.set updated
        return proof
      let enumerate := ranges proceed
        (fun function => inspect (checkedSpecializations goal function point pointType facts))
        (fun specializations range => do
          for arguments in specializations do
            unless ← proceed do break
            if let some proof ← useRange (mkAppN range arguments) then return some proof
          return none)
      let proof? ← tryCatchRuntimeEx
        (withTheReader Core.Context (fun context => { context with maxHeartbeats := limit }) enumerate)
        fun exception => do
          unless exception.isMaxHeartbeat || exception.isMaxRecDepth do throw exception
          let saved ← retained.get
          saved.restore
          setEnv saved.core.env
          Core.checkSystem "DCP checked range evidence"
          return none
      let linear ← collected.get
      if let some proof := proof? then return .ok (some proof, linear)
      return .ok (← run (tryFocusedLinearFacts goal linear))
    catch exception =>
      if exception.isInterrupt || exception.isMaxRecDepth || exception.isMaxHeartbeat then
        throw exception
      return .error ()
  return result.toOption.getD (none, initial)

-- Subtraction and negation reverse the sign that helps at an operand.
private partial def preferredTermSign (term source : Expr) (negative : Bool) : Option Bool := do
  if source == term then return negative
  let (head, operands) ← arithmeticApplication? source
  for index in [:operands.size] do
    let reverse := head == ``Neg.neg || (head == ``HSub.hSub && index == 1)
    if let some sign := preferredTermSign term operands[index]! (negative != reverse) then
      return sign
  none

-- Prove signs from the fixed local pool. The resulting proofs are only inputs
-- to comparison search, so one sign request cannot cause other requests to retry.
private partial def collectGoalSigns (goal : Expr) (initial : LinearFacts) (depth : Nat) :
    SearchM (Option Expr × LinearFacts) := do
  let connected ← initial.focusedComparisons goal
  let comparisons := #[goal] ++ (← connected.mapM fun proof => do inferType proof)
  let mut seen : ExprSet := {}
  let mut terms : Array (Expr × Bool) := #[]
  for comparison in comparisons do
    let order? ← signSearchOrder comparison
    for term in ← comparisonTerms comparison (opaqueNonlinear := true) do
      if seen.contains term then continue
      seen := seen.insert term
      unless hasNonnegativeSignRule term || hasGeneralSignRule term do continue
      unless ← isDefEq (← inferType term) q(ℝ) do continue
      let negative := (order?.bind fun order =>
        (preferredTermSign term order.left true).orElse fun _ =>
          preferredTermSign term order.right false).getD false
      terms := terms.push (term, hasGeneralSignRule term && negative)
  if terms.isEmpty then return (none, initial)
  let checkpoint ← IO.mkRef (initial, ← (saveState : MetaM SavedState))
  let collected? ← withIntrinsicBudget initial do
    let mut linear := initial
    for opposite in #[false, true] do
      for strict in #[false, true] do
        for (term, negative) in terms do
          if (← get).exhausted then break
          if opposite && !hasGeneralSignRule term then continue
          let sign : Sign := match negative != opposite, strict with
            | true, true => .negative
            | true, false => .nonpos
            | false, true => .positive
            | false, false => .nonneg
          let premise := signGoal sign term
          if premise == goal || linear.byType.contains premise ||
              linear.byType.contains (signGoal .positive term) ||
              linear.byType.contains (signGoal .negative term) then continue
          let proof? ← attempt premise <| withReader (fun context => {
            context with
            comparisonSearch := .direct
            intrinsic? := context.intrinsic?.map ({ · with pass := .structural }) })
            (proveStructural premise (depth + 1))
          if let some proof := proof? then
            let proof ← if (← inferType proof) == premise then pure proof
              else mkAppOptM ``id #[some premise, some proof]
            linear ← linear.add proof
            checkpoint.set (linear, ← (saveState : MetaM SavedState))
    return some linear
  let linear ← match collected? with
    | some linear => pure linear
    | none => do
      let (linear, saved) ← checkpoint.get
      saved.restore
      setEnv saved.core.env
      pure linear
  tryFocusedLinearFacts goal linear

-- Read local comparison proofs and the scopes in which their templates apply.
private partial def localLinearFacts (goal originalGoal : Expr) (facts : Array Expr) (depth : Nat) :
    SearchM LinearFacts := do
  let provided ← (← read).indexFacts.mapM fun proof => do inferType proof
  let mut indexSources := #[originalGoal, goal] ++ provided
  let mut localValues := #[]
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail ||
        !(← Morew.Elab.Evidence.complete declaration.toExpr) do
      if ← isProp declaration.type then
        indexSources := indexSources.push declaration.type
      else
        localValues := localValues.push declaration.toExpr
  let mut linear : LinearFacts := { indexSources, localValues }
  let exactProofs ← IO.mkRef ({} : ExactProofs)
  for fact in facts do
    let type ← inferType fact
    if linear.sourceTypes.contains type then continue
    let indexSource := linear.indexSources.contains type
    linear := { linear with sourceTypes := linear.sourceTypes.insert type }
    let mut family := #[]
    for template in ← linearTemplates fact (exactProofs? := some exactProofs) do
      if template.arity == 0 then
        if let some proof ← completeLinearFact { proof := template.proof } #[] linear.byType depth then
          linear ← linear.add proof
          if indexSource then
            linear := { linear with indexSources := linear.indexSources.push (← inferType proof) }
      else
        family := family.push template
    unless family.isEmpty do
      linear := { linear with families := linear.families.push family }
  return { linear with exactProofs := ← exactProofs.get }

-- Specialization uses the local sources before any ranges are added.
private partial def groundLinearFacts (goal : Expr) (initial : LinearFacts) (depth : Nat) :
    SearchM (Option Expr × LinearFacts) := do
  if initial.families.isEmpty then return (none, initial)
  let targets ← comparisonTargets #[goal]
  let (result, scopedFacts) ← specializeLocalComparisons goal targets initial depth
  if result.isSome then return (result, scopedFacts)
  let arguments ← linearArguments (initial.localValues ++ initial.indexSources)
  let mut linear := scopedFacts
  for family in initial.families do
    if let some proof ← withComparisonSearch .direct <|
        specializeLinearFamily family arguments linear depth then
      linear ← linear.add proof
  tryFocusedLinearFacts goal linear

private partial def prepareLinear (goal originalGoal : Expr) (facts : Array Expr) (depth : Nat) :
    SearchM (Option Expr × LinearFacts) := do
  let linear ← localLinearFacts goal originalGoal facts depth
  let (result, complete) ← tryFocusedLinearFacts goal linear
  if result.isSome then return (result, complete)
  -- The initial structural attempt used direct premises. If the local pool
  -- exposes scoped bounds, allow its structural rule to specialize them.
  if !complete.families.isEmpty && (← signView? goal).isSome &&
      !(← tryLinearBeforeSignRules goal) then
    if let some proof ← tryIntrinsic goal depth complete then return (some proof, complete)
  let (result, signed) ← collectGoalSigns goal complete depth
  if result.isSome then return (result, signed)
  let (result, grounded) ← withReader (fun context => { context with checkedRanges := none }) <|
    groundLinearFacts goal signed depth
  if result.isSome then return (result, grounded)
  collectCheckedLinear goal grounded

private partial def proveLinear (goal originalGoal : Expr) (facts : Array Expr)
    (depth : Nat) (initial? : Option LinearFacts) : SearchM (Option Expr) := do
  if (← read).comparisonSearch == .direct then
    let context ← read
    -- Retained ranges under a structural binder can combine with locally
    -- specialized bounds. The bound pass uses the live scope and its own facts.
    if context.checkedRanges.isSome && context.evaluation?.isSome then
      let (result, linear) ← withReader (fun context => { context with checkedRanges := none }) do
        let linear ← localLinearFacts goal originalGoal facts depth
        let (result, linear) ← tryFocusedLinearFacts goal linear
        if result.isSome then return (result, linear)
        groundLinearFacts goal linear depth
      if result.isSome then return result
      return (← collectCheckedLinear goal linear).1
    -- Other structural premises can use their complete local comparisons.
    let mut linear : LinearFacts := {}
    let mut pending := facts.toList
    while let fact :: rest := pending do
      pending := rest
      unless ← spend do break
      let type ← inferType fact
      if type.isAppOfArity ``And 2 then
        pending := (← mkAppM ``And.left #[fact]) :: (← mkAppM ``And.right #[fact]) :: pending
        continue
      let some comparison ← realComparison? type | continue
      linear ← linear.addGroundComparison fact type comparison
    return (← tryFocusedLinearFacts goal linear).1
  let (result, initial) ← match initial? with
    | some linear => pure (none, linear)
    | none => prepareLinear goal originalGoal facts depth
  if let some proof := result then return some proof
  linearWithRanges goal initial depth

private partial def proveStructural (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  if goal.isAppOfArity ``LT.lt 4 then
    let args := goal.getAppArgs
    if args[0]!.isConstOf ``Nat && (← getNatValue? args[2]!) == some 0 then
      if let some proof ← attempt goal do
          unless ← spend do return none
          return some (← mkAppOptM ``Fin.pos' #[some args[3]!, none]) then
        return some proof
      if let some proof ← rule goal ``Nat.pos_of_ne_zero #[] depth then return some proof
  if goal.isAppOf ``Matrix.PosSemidef then
    let matrix := goal.getAppArgs.back!
    if matrix.isAppOf ``Neg.neg then
      let mut theorems : SimpTheorems := {}
      for name in #[``neg_neg, ``neg_zero] do
        theorems ← theorems.addConst name
      let context ← Simp.mkContext (simpTheorems := #[theorems])
      let (simplified, _) ← simp goal context
      if simplified.expr != goal then
        let some proof ← proveCore simplified.expr (depth + 1) | return none
        return some (← simplified.mkEqMPR proof)
    if let some proof ← rule goal ``posSemidefZero #[] depth then return some proof
    return ← rule goal ``posSemidefEmpty #[matrix] depth
  if goal.isAppOf ``Membership.mem then
    let simplified ← simp goal (← membershipContext)
    if simplified.1.expr != goal then
      if let some proof ← proveCore simplified.1.expr (depth + 1) then
        return some (← simplified.1.mkEqMPR proof)
    let reduced ← reduceMembership goal
    if reduced != goal then
      if let some proof ← proveCore reduced (depth + 1) then return some proof
  let reduced ← whnf goal
  if reduced.isConstOf ``True then return some (mkConst ``True.intro)
  if reduced.isAppOfArity ``And 2 then
    let args := reduced.getAppArgs
    let some left ← proveCore args[0]! (depth + 1) | return none
    let some right ← proveCore args[1]! (depth + 1) | return none
    return some (← mkAppM ``And.intro #[left, right])
  if let .forallE name type body info := reduced then
    let result ← attempt goal <| withLocalDecl name info type fun binding => do
        let search := proveCore (body.instantiate1 binding) (depth + 1)
        let result ← if goal.isAppOfArity ``Set.MapsTo 5 && (← read).checkedRanges.isSome then
            withReader (fun context => { context with
              evaluation? := some (binding, goal.getAppArgs[3]!) }) search
          else search
        let some proof := result | return none
        return some (← mkLambdaFVars #[binding] proof)
    if result.isSome then return result
    let typeShape ← whnf type
    if typeShape.isAppOfArity ``Fin 1 then
      if let some dimension ← getNatValue? (← whnf typeShape.getAppArgs[0]!) then
        if let some remaining := (← read).remaining? then
          if dimension > (← remaining) then
            modify fun state => { state with exhausted := true }
            return none
        -- Charge before allocating each coordinate; the caller owns the allowance.
        if let some proof ← attempt goal do
            let mut values := #[]
            for k in [:dimension] do
              unless ← spend do return none
              let index ← mkAppM ``Fin.ofNat #[mkNatLit dimension, mkNatLit k]
              let some proof ← proveCore (body.instantiate1 index) (depth + 1)
                | return none
              values := values.push proof
            let motive := Expr.lam name type body info
            return some (← mkFiniteFamily motive values) then
          return some proof
  if reduced.isAppOfArity ``Eq 3 then
    let args := reduced.getAppArgs
    if ← isDefEq args[1]! args[2]! then return some (← mkEqRefl args[1]!)
  -- Keep native operation instances intact when choosing elementary sign rules.
  let structural ← Expr.reduceStructure goal
  if let some (sign, value) ← signView? structural then
    if let some proof ← proveSign goal sign value depth then return some proof
  if structural.isAppOfArity ``Ne 3 then
    let args := structural.getAppArgs
    if ← isDefEq args[0]! q(ℝ) then
      let value : Q(ℝ) := args[1]!
      if ← isDefEq args[2]! q((0 : ℝ)) then
        for name in #[``nonzeroPositive, ``nonzeroNegative] do
          if let some proof ← rule goal name #[value] depth then return some proof
      else if ← isDefEq args[1]! q((0 : ℝ)) then
        if let some proof ← rule goal ``nonzeroSymmetric #[args[2]!] depth then
          return some proof
  proveNumeric goal

private partial def solveArguments (goal : Expr) (fact : ScopedFact)
    (depth : Nat) (transparency : TransparencyMode := .reducible) : SearchM (Option Expr) := do
  -- A scoped fact's index may occur only in a membership premise, rather than
  -- its conclusion. Infer such indices from complete facts in the current scope.
  for argument in fact.pending do
    let argument ← instantiateMVars argument
    if !argument.isMVar then continue
    let type ← instantiateMVars (← inferType argument)
    unless type.hasMVar && (← isProp type) do continue
    for candidate in (← availableFacts).1 do
      if let some result ← visitFact goal { proof := candidate } .complete fun candidate => do
          unless ← withTransparency transparency
              (isDefEq (← inferType candidate.proof) (← inferType argument)) do return none
          argument.mvarId!.assign candidate.proof
          solveArguments goal fact depth transparency then
        return some result
  for argument in fact.pending do
    let argument ← instantiateMVars argument
    if !argument.isMVar then continue
    let type ← instantiateMVars (← inferType argument)
    if type.hasMVar || !(← isProp type) then return none
    let some evidence ← proveCore type (depth + 1) | return none
    argument.mvarId!.assign evidence
  let proof ← instantiateMVars fact.proof
  if proof.hasMVar || !(← isDefEq (← inferType proof) goal) then return none
  return some proof

-- Matching and the remaining premise search share a transaction, while every
-- visited node consumes budget even when its alternative fails.
private partial def visitFact (goal : Expr) (fact : ScopedFact) (mode : FactMode)
    (accept : ScopedFact → SearchM (Option Expr)) : SearchM (Option Expr) := do
  unless ← spend do return none
  if let some result ← attempt goal (accept fact) then
    return some result
  let type ← whnf (← inferType fact.proof)
  if mode == .scoped then
    if let .forallE _ domain _ _ := type then
      let argument ← mkFreshExprMVar domain
      return ← visitFact goal (fact.apply argument) mode accept
  if type.isAppOfArity ``And 2 then
    for name in #[``And.left, ``And.right] do
      if let some result ← attempt goal do
          visitFact goal { fact with proof := ← mkAppM name #[fact.proof] } mode accept then
        return some result
  if mode == .scoped && type.isConstOf ``False then
    return ← attempt goal do
      accept { fact with proof := ← mkFalseElim goal fact.proof }
  return none

private partial def fromFact (goal fact : Expr) (depth : Nat)
    (transparency : TransparencyMode) : SearchM (Option Expr) :=
  attempt goal do
    visitFact goal { proof := fact } .scoped fun fact => do
      unless ← withTransparency transparency (isDefEq (← inferType fact.proof) goal) do
        return none
      solveArguments goal fact depth transparency

private partial def rule (goal : Expr) (name : Name) (values : Array Expr)
    (depth : Nat) : SearchM (Option Expr) :=
  attempt goal do
    unless ← spend do return none
    let mut fact : ScopedFact := { proof := ← mkAppM name values }
    for _ in [:16] do
      let type ← inferType fact.proof
      if ← isDefEq type goal then return ← solveArguments goal fact depth
      let .forallE _ domain _ _ ← whnf type | return none
      unless ← spend do return none
      let argument ← mkFreshExprMVar domain
      fact := fact.apply argument
    return none

-- Match a typed term, then discharge the source fact's actual premises. Accept
-- each complete proof until the consumer has its answer or the matches are exhausted.
private partial def matchLinearFact (targets : Array Expr) (fact : ScopedFact)
    (known : SearchM (ExprMap Expr)) (depth : Nat) (inScope? : Option (Expr → Bool) := none)
    (endpointsOnly : Bool := false)
    (accept : Expr → SearchM (Option Expr) := fun proof => pure (some proof)) :
    SearchM (Option Expr) := do
  let localContext ← getLCtx
  let inScope? := inScope?.map fun inScope (argument : Expr) =>
    inScope argument || (argument.isFVar &&
      (localContext.find? argument.fvarId!).any (!·.isImplementationDetail))
  let comparison ← inferType fact.proof
  if (← known).contains comparison then return none
  let endpoints := comparisonEndpoints comparison
  let matchTerms (terms : Array Expr) : SearchM (Option Expr) := do
    for target in targets do
      for term in terms do
        unless ← spend do return none
        if endpointsOnly && target.getAppFn.constName? != term.getAppFn.constName? then continue
        let proof? ← attemptProof none <| controlAt MetaM fun run =>
          withoutModifyingMCtx <| run do
            unless ← withReducible (isDefEq target term) do return none
            if let some inScope := inScope? then
              let grounded ← fact.pending.allM fun parameter => do
                let parameter ← instantiateMVars parameter
                pure (parameter.hasMVar || inScope parameter)
              unless grounded do return none
            completeLinearFact fact #[] (← known) depth inScope?
        if let some proof := proof? then
          if let some result ← accept proof then return some result
    return none
  if let some proof ← matchTerms endpoints then return some proof
  if endpointsOnly || (← get).exhausted then return none
  let terms ← comparisonTerms comparison (opaqueNonlinear := true)
  matchTerms (terms.filter (!endpoints.contains ·))

private partial def proveDifferenceSign (sign : Sign) (a b : Q(ℝ))
    (depth : Nat) : SearchM (Option Expr) := do
  let some proof ← proveCore (differenceOrder sign a b).expr (depth + 1) | return none
  match sign with
  | .nonneg =>
    let proof : Q($b ≤ $a) := proof
    return some q(sub_nonneg.mpr $proof)
  | .positive =>
    let proof : Q($b < $a) := proof
    return some q(sub_pos.mpr $proof)
  | .nonpos =>
    let proof : Q($a ≤ $b) := proof
    return some q(sub_nonpos.mpr $proof)
  | .negative =>
    let proof : Q($a < $b) := proof
    return some q(sub_lt_zero.mpr $proof)

private partial def proveSign (goal : Expr) (sign : Sign) (source : Expr)
    (depth : Nat) : SearchM (Option Expr) := do
  let value ← reduceCoordinates source
  if value != source then
    if let some proof ← proveCore (signGoal sign value) (depth + 1) then return some proof
  let function := value.getAppFn
  let args := value.getAppArgs
  let head := function.constName?
  let mut rules : Array (Name × Array Expr) := #[]
  if head == some ``Neg.neg && args.size == 3 then
    let a : Q(ℝ) := args[2]!
    if ← canonical value q(-$a) 1 then
      rules := #[((match sign with
        | .nonneg => ``nonnegNeg | .nonpos => ``nonposNeg
        | .positive => ``positiveNeg | .negative => ``negativeNeg), #[a])]
  if args.size == 6 then
    let a : Q(ℝ) := args[4]!
    let b : Q(ℝ) := args[5]!
    let mut names : Array Name := #[]
    if head == some ``HAdd.hAdd && (← canonical value q($a + $b) 2) then
      if (← read).intrinsic?.any (·.pass == .structural) then
        let swap := isClosedExpression a
        if swap != isClosedExpression b then
          let openTerm : Q(ℝ) := if swap then b else a
          let offset : Q(ℝ) := if swap then a else b
          -- Compare the open summand with the negated closed offset.
          if let some proof ← attempt goal do
              let comparison := OrderGoal.ofShiftedSign sign openTerm offset
              let some proof ← proveCore comparison.expr (depth + 1) | return none
              return some (← sign.proveShifted openTerm offset swap proof) then
            return some proof
      names := match sign with
        | .nonneg => #[``nonnegAdd] | .nonpos => #[``nonposAdd]
        | .positive => #[``positiveAddLeft, ``positiveAddRight]
        | .negative => #[``negativeAddLeft, ``negativeAddRight]
    if head == some ``HSub.hSub && (← canonical value q($a - $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegSub] | .nonpos => #[``nonposSub]
        | .positive => #[``positiveSubLeft, ``positiveSubRight]
        | .negative => #[``negativeSubLeft, ``negativeSubRight]
      -- Try simple operand signs, then compare the operands before broadening
      -- either operand's search to scoped facts and ranges.
      if (← read).comparisonSearch == .full then
        for name in names do
          if let some proof ← withComparisonSearch .direct (rule goal name #[a, b] depth) then
            return some proof
      if let some proof ← proveDifferenceSign sign a b depth then return some proof
    if (head == some ``HMul.hMul && (← canonical value q($a * $b) 2)) ||
        (head == some ``HSMul.hSMul && (← canonical value q($a • $b) 2)) then
      names := match sign with
        | .nonneg => #[``nonnegMul, ``nonnegMulNegative]
        | .nonpos => #[``nonposMulLeft, ``nonposMulRight]
        | .positive => #[``positiveMul, ``positiveMulNegative]
        | .negative => #[``negativeMulLeft, ``negativeMulRight]
    if head == some ``HDiv.hDiv && (← canonical value q($a / $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegDiv, ``nonnegDivNegative]
        | .nonpos => #[``nonposDivLeft, ``nonposDivRight]
        | .positive => #[``positiveDiv, ``positiveDivNegative]
        | .negative => #[``negativeDivLeft, ``negativeDivRight]
    rules := rules ++ names.map (fun name => (name, (#[a, b] : Array Expr)))
    if head == some ``HPow.hPow && (← canonical value q($a ^ (2 : ℕ)) 2) &&
        (← isDefEq args[5]! q((2 : ℕ))) then
      if sign == .nonneg then rules := rules.push (``nonnegSquare, #[a])
      if sign == .positive then rules := rules.push (``positiveSquare, #[a])
  if head == some ``Inv.inv && args.size == 3 then
    let a : Q(ℝ) := args[2]!
    if ← canonical value q($a⁻¹) 1 then
      rules := rules.push ((match sign with
        | .nonneg => ``nonnegInv | .nonpos => ``nonposInv
        | .positive => ``positiveInv | .negative => ``negativeInv), #[a])
  if head == some ``abs && args.size == 4 then
    let a : Q(ℝ) := args[3]!
    if ← canonical value q(|$a|) 1 then
      if sign == .nonneg then rules := rules.push (``nonnegAbs, #[a])
      if sign == .positive then rules := rules.push (``positiveAbs, #[a])
  if head == some ``PosPart.posPart && args.size == 3 then
    let a : Q(ℝ) := args[2]!
    if ← canonical value q($a⁺) 1 then
      if sign == .nonneg then rules := rules.push (``nonnegPosPart, #[a])
      if sign == .positive then rules := rules.push (``positivePosPart, #[a])
  if args.size == 4 then
    let a : Q(ℝ) := args[2]!
    let b : Q(ℝ) := args[3]!
    let mut names : Array Name := #[]
    if head == some ``Max.max && (← canonical value q(max $a $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegMaxLeft, ``nonnegMaxRight]
        | .nonpos => #[``nonposMax]
        | .positive => #[``positiveMaxLeft, ``positiveMaxRight]
        | .negative => #[``negativeMax]
    if head == some ``Min.min && (← canonical value q(min $a $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegMin]
        | .nonpos => #[``nonposMinLeft, ``nonposMinRight]
        | .positive => #[``positiveMin]
        | .negative => #[``negativeMinLeft, ``negativeMinRight]
    rules := rules ++ names.map (fun name => (name, (#[a, b] : Array Expr)))
  if head == some ``Real.exp && args.size == 1 then
    if sign == .nonneg then rules := rules.push (``nonnegExp, #[args[0]!])
    if sign == .positive then rules := rules.push (``positiveExp, #[args[0]!])
  if head == some ``Real.sqrt && args.size == 1 then
    if sign == .nonneg then rules := rules.push (``nonnegSqrt, #[args[0]!])
    if sign == .positive then rules := rules.push (``positiveSqrt, #[args[0]!])
  if head == some ``Finset.sum && args.size == 5 then
    if sign == .nonneg then
      rules := rules ++ #[( ``nonnegEmptySum, #[args[3]!, args[4]!]),
        (``nonnegSum, #[args[3]!, args[4]!])]
    if sign == .nonpos then
      rules := rules ++ #[( ``nonposEmptySum, #[args[3]!, args[4]!]),
        (``nonposSum, #[args[3]!, args[4]!])]
  for (name, operands) in rules do
    if let some proof ← rule goal name operands depth then return some proof
  if sign == .nonneg || sign == .nonpos then
    -- Let the original nonstrict goal drive the comparison search. Its strict
    -- variant can still use the structural rules and supplied evidence.
    return ← withComparisonSearch .disabled <|
      rule goal (if sign == .nonneg then ``weakenPositive else ``weakenNegative) #[value] depth
  return none

end

/-- Prove an obligation using the supplied step authority. Speculative scheduling
slices and failed alternatives retain their shared charges. Caller state is preserved,
and local resource failures are distinguished from unavailable evidence. The optional
remaining allowance skips finite enumerations that cannot fit in the shared budget. -/
def proveWithBudget (goal : Expr) (spend : MetaM Bool) (facts : Array Expr := #[])
    (extra : Expr → MetaM (Option Expr) := fun _ => pure none)
    (rules : RuleProvider := fun _ _ _ => pure none)
    (ranges : Option RangeProvider := none)
    (remaining? : Option (MetaM Nat) := none)
    (checkedRanges : Option CheckedRanges := none) : MetaM (Except Failure Expr) := do
  let saved ← saveState
  tryCatchRuntimeEx
    (State.withIsolatedMVars do
      try
        unless (← isProp goal) && (← Morew.Elab.Evidence.complete goal) do
          return .error .unavailable
        for fact in facts do
          unless (← isProp (← inferType fact)) && (← Morew.Elab.Evidence.complete fact) do
            return .error .unavailable
        let context ← readThe Core.Context
        let localLimit := (← IO.getNumHeartbeats) - context.initHeartbeats + 2_000_000
        let limit := if context.maxHeartbeats == 0 then localLimit
          else min context.maxHeartbeats localLimit
        withTheReader Core.Context (fun context => { context with maxHeartbeats := limit }) do
          -- Speculative passes have local limits but share the caller's authority.
          let denied ← IO.mkRef false
          let charge : MetaM Bool := do
            if ← spend then return true
            denied.set true
            return false
          let (proof?, state) ← ((proveCore goal 0).run
            { facts, indexFacts := facts, extra, charge, remaining?, rules, ranges,
              checkedRanges }).run {}
          let some proof := proof? | return .error <|
            if state.exhausted || (← denied.get) then .steps
            else if state.depthLimited then .depth else .unavailable
          let proof ← instantiateMVars proof
          unless (← Morew.Elab.Evidence.complete proof) &&
              (← isDefEq (← inferType proof) goal) do return .error .unavailable
          checkWithKernel proof
          return .ok proof
      catch exception =>
        if exception.isInterrupt || exception.isMaxRecDepth || exception.isMaxHeartbeat then
          throw exception
        return .error .unavailable)
    fun exception => do
      saved.restore
      setEnv saved.core.env
      if exception.isMaxHeartbeat then
        Core.checkMaxHeartbeats "DCP domain evidence"
        return .error .heartbeats
      if exception.isMaxRecDepth then return .error .depth
      throw exception

private def proveWithContext? (goal : Expr) (facts : Array Expr)
    (extra : Expr → MetaM (Option Expr)) (maxSteps : Nat) (spend? : Option (MetaM Bool))
    (rules : RuleProvider) (ranges : Option RangeProvider) : MetaM (Option Expr) := do
  let remaining ← IO.mkRef maxSteps
  let charge : MetaM Bool := do
    let steps ← remaining.get
    if steps == 0 then return false
    if let some spend := spend? then
      unless ← spend do return false
    remaining.set (steps - 1)
    return true
  return (← proveWithBudget goal charge facts extra rules ranges
    (some remaining.get)).toOption

/-- Prove a supplied domain or sign obligation using bounded proof search.
Facts must be complete proofs. Atom ranges must already be proved on the evaluation
domain. Search shares `maxSteps` across fact matching and recursive obligations,
uses at most 64 nested obligations and 2,000,000 internal heartbeats, and preserves
caller metavariables. The optional evidence callback is checked like every other
proof. `spend?`, when supplied, also charges each search step to the caller's budget.
Additional `rules` share recursive search, cycle detection, and the same budget. -/
def proveWithRanges? (goal : Expr) (facts : Array Expr := #[])
    (extra : Expr → MetaM (Option Expr) := fun _ => pure none)
    (maxSteps : Nat := 4096) (spend? : Option (MetaM Bool) := none)
    (rules : RuleProvider := fun _ _ _ => pure none)
    (ranges : RangeProvider := fun _ _ _ => pure none) : MetaM (Option Expr) :=
  proveWithContext? goal facts extra maxSteps spend? rules (some ranges)

/-- Prove a supplied domain or sign obligation with the standard bounded search.
Additional rules share recursive search, cycle detection, and the same budget. -/
def prove? (goal : Expr) (facts : Array Expr := #[])
    (extra : Expr → MetaM (Option Expr) := fun _ => pure none)
    (maxSteps : Nat := 4096) (spend? : Option (MetaM Bool) := none)
    (rules : RuleProvider := fun _ _ _ => pure none) : MetaM (Option Expr) :=
  proveWithContext? goal facts extra maxSteps spend? rules none

end Morew.Elab.DCP.Evidence
