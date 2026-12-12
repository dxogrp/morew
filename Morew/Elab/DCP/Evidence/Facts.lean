/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Evidence.Rules
public import Morew.Elab.Evidence
public import Morew.Fn.Cvar
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith

public meta import Morew.Elab.DCP.Evidence.Comparison
public meta import Morew.Elab.Finite
public meta import Morew.Elab.RealOrder
public meta import Morew.Elab.DCP.Evidence.SearchContext

/-! Prepare scoped facts and typed comparison indexes for DCP evidence search. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Search

open Lean Lean.Meta Qq Comparison

/-- Check that an expression uses the expected operation and instances. -/
def canonical (source expected : Expr) (operands : Nat) : MetaM Bool := do
  return (← Expr.operationPrefixMismatch? source expected operands).isNone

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

/-- Preserve matrix predicates as whole obligations, including their operation instances. -/
def isMatrixPredicate (type : Expr) : Bool :=
  type.isAppOf ``Matrix.IsSymm || type.isAppOf ``Matrix.PosSemidef || type.isAppOf ``Matrix.PosDef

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

/-- Collect supplied and local proofs without repeating exact proposition types. -/
def availableFacts : SearchM (Array Expr × ExprMap Expr) := do
  let mut facts := #[]
  let mut byType : ExprMap Expr := {}
  for proof in (← read).facts do
    let type ← inferType proof
    unless byType.contains type do
      byType := byType.insert type proof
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
      facts := facts.push proof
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

/-- Match a PSD lower bound and return the scalar to check after specialization.
The sign remains a premise of the same scoped proof. -/
private def positiveMargin? (matrix premise : Expr) (fact : ScopedFact) :
    SearchM (Option (ScopedFact × Option Expr)) := do
  let bound ← Expr.reduceStructure premise.appArg!
  unless bound.isAppOfArity ``HSub.hSub 6 do return none
  unless ← isDefEq bound.getAppArgs[4]! matrix do return none
  let some dimension ← Expr.squareRealMatrixDimension? (← inferType matrix) | return none
  let lower ← Expr.reduceStructure bound.appArg!
  let unitMargin := q(fun (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) => P - 1)
  let expectedBound := unitMargin.beta #[dimension, matrix]
  unless ← canonical bound expectedBound 2 do return none
  if lower.isAppOf ``OfNat.ofNat then
    unless ← isDefEq lower expectedBound.appArg! do return none
    let proof ← mkAppM ``posDefOfUnitMargin #[matrix, fact.proof]
    return some ({ fact with proof }, none)
  unless lower.isAppOfArity ``HSMul.hSMul 6 do return none
  let epsilon : Q(ℝ) ← instantiateMVars lower.getAppArgs[4]!
  unless ← isDefEq (← inferType epsilon) q(ℝ) do return none
  let scale := q(fun (n : ℕ) (ε : ℝ) => ε • (1 : Matrix (Fin n) (Fin n) ℝ))
  let expected := scale.beta #[dimension, epsilon]
  unless (← canonical lower expected 2) && (← isDefEq lower expected) do return none
  let positive ← mkFreshExprMVar q(0 < $epsilon)
  let proof ← mkAppM ``Morew.Elab.Evidence.MatrixRules.posDefOfMargin
    #[matrix, epsilon, positive, fact.proof]
  return some ({ proof, pending := fact.pending.push positive }, some epsilon)

/-- Use a guard on the entire matrix before looking for symmetry of its parts.
The guard can be a membership proof whose predicate was exposed by reduction. -/
def matrixImplication? (goal premise : Expr) (fact : ScopedFact) :
    SearchM (Option (ScopedFact × Option Expr)) := do
  let matrix := goal.appArg!
  if goal.isAppOf ``Matrix.PosDef && premise.isAppOf ``Matrix.PosSemidef then
    return ← positiveMargin? matrix premise fact
  unless goal.isAppOf ``Matrix.IsSymm do return none
  let (bound, margin?) ← if premise.isAppOf ``Matrix.PosDef then
      unless ← isDefEq premise.appArg! matrix do return none
      pure (fact, none)
    else
      unless premise.isAppOf ``Matrix.PosSemidef do return none
      if ← isDefEq premise.appArg! matrix then
        let proof ← mkAppM ``isSymmOfPosSemidef #[matrix, fact.proof]
        return some ({ fact with proof }, none)
      let some bound ← positiveMargin? matrix premise fact | return none
      pure bound
  let psd ← mkAppM ``Matrix.PosDef.posSemidef #[bound.proof]
  let proof ← mkAppM ``isSymmOfPosSemidef #[matrix, psd]
  return some ({ bound with proof }, margin?)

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

/-- Read the two operands of a recognized comparison. -/
def comparisonEndpoints (comparison : Expr) : Array Expr :=
  let args := comparison.getAppArgs
  #[args[args.size - 2]!, args[args.size - 1]!]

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

/-- Whole-expression bounds can avoid recursive sign searches for operands. -/
def tryLinearBeforeSignRules (goal : Expr) : MetaM Bool := do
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
    if openTerm || hasClosedRangeAnchor term then
      terms := terms.push term
  return terms

/-- Collect typed endpoints and terms for matching scoped comparison templates. -/
def comparisonTargets (comparisons : Array Expr) (closedRangeAnchors : Bool := false) :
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

/-- Recognize a term headed by a local variable or projection. -/
def hasLocalHead (term : Expr) : Bool :=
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

/-- Insert a new comparison proof and update its typed connectivity index. -/
def LinearFacts.add (facts : LinearFacts) (proof : Expr) : MetaM LinearFacts := do
  let type ← inferType proof
  if facts.byType.contains type then return facts
  let view? ← comparisonGraphView?
  let graph ← if view?.isSome then (← facts.comparisonGraph view?).add type
    else pure {}
  return { facts with
    proofs := facts.proofs.push proof, byType := facts.byType.insert type proof, graph }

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

/-- Estimate the initial batch size from distinct terms without an existing bound. -/
def comparisonWidth (goal : Expr) (proofs : Array Expr) : MetaM Nat := do
  let mut bounded : ExprSet := {}
  for proof in proofs do
    let args := (← inferType proof).getAppArgs
    bounded := (bounded.insert args[args.size - 2]!).insert args[args.size - 1]!
  return (← comparisonTerms goal bounded).size

/-- Recognize expressions with a fixed nonnegativity rule. -/
def hasNonnegativeSignRule (value : Expr) : Bool :=
  #[``Real.exp, ``Real.sqrt, ``Real.rpow, ``abs, ``PosPart.posPart, ``HPow.hPow,
    ``Morew.Fn.geoMean, ``Morew.Fn.sumLargest, ``Morew.Fn.cvar].any
    (value.getAppFn.isConstOf ·)

/-- Recognize arithmetic expressions with sign-dependent structural rules. -/
def hasGeneralSignRule (value : Expr) : Bool :=
  #[``HMul.hMul, ``HSMul.hSMul, ``HDiv.hDiv, ``Inv.inv, ``Min.min, ``Max.max,
    ``Finset.sum, ``Finset.sup', ``Finset.inf'].any (value.getAppFn.isConstOf ·)

/-- Prove a closed numerical proposition after resolving local lets. -/
def proveNumeric (goal : Expr) : SearchM (Option Expr) := do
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

/-- Prove a predicate on explicit vector entries using the caller's proof search. -/
partial def proveLiteralEntries (predicate vector : Expr)
    (proveEntry : Expr → SearchM (Option Expr)) : SearchM (Option Expr) := do
  unless ← spend do return none
  if vector.isAppOfArity ``Matrix.vecEmpty 1 then
    let indexType := mkApp (mkConst ``Fin) (mkNatLit 0)
    return some (← withLocalDeclD `i indexType fun i => do
      let proof ← mkAppOptM ``Fin.elim0 #[some (mkApp predicate (mkApp vector i)), some i]
      mkLambdaFVars #[i] proof)
  unless vector.isAppOfArity ``Matrix.vecCons 4 do return none
  let args := vector.getAppArgs
  let some head ← proveEntry args[2]! | return none
  let some tail ← proveLiteralEntries predicate args[3]! proveEntry | return none
  return some (← mkAppOptM ``vecConsProperty
    #[some args[0]!, some args[1]!, some predicate, some args[2]!, some args[3]!,
      some head, some tail])

-- Subsequent indices, as in a matrix lookup, are handled in each selected row.
private partial def proveLiteralSign (sign : Sign) (value : Expr) : SearchM (Option Expr) := do
  let value ← Expr.reduceStructure value
  if let some lookup := matrixOfLookup? value then
    unless ← spend do return none
    return ← proveLiteralSign sign lookup
  let args := value.getAppArgs
  let vectorArity := if value.isAppOf ``Matrix.vecCons then 4
    else if value.isAppOf ``Matrix.vecEmpty then 1 else 0
  if vectorArity == 0 || args.size ≤ vectorArity then
    return ← proveNumeric (signGoal sign value)
  unless ← spend do return none
  if let some coordinate ← Expr.literalVectorCoordinate? value then
    return ← proveLiteralSign sign coordinate
  let remaining := args.extract (vectorArity + 1) args.size
  let predicate ← withLocalDeclD `entry args[0]! fun entry =>
    mkLambdaFVars #[entry] (signGoal sign (mkAppN entry remaining))
  let vector := mkAppN value.getAppFn (args.extract 0 vectorArity)
  let some proof ← proveLiteralEntries predicate vector
    (fun entry => proveLiteralSign sign (mkAppN entry remaining)) | return none
  return some (mkApp proof args[vectorArity]!)

/-- Prove a sign of an explicit numerical vector or matrix lookup. A known index
selects one entry, while a symbolic index requires the sign at every entry. -/
def proveLiteralCoordinateSign (goal : Expr) (sign : Sign) (value : Expr) :
    SearchM (Option Expr) := do
  unless value.isAppOf ``Matrix.vecCons || value.isAppOf ``Matrix.vecEmpty ||
      (matrixOfLookup? value).isSome do return none
  attempt goal (proveLiteralSign sign value)

/-- Check that an expression contains no free variables or unresolved arguments. -/
def isClosedExpression (value : Expr) : Bool :=
  !value.hasFVar && !value.hasMVar && !value.hasLooseBVars

/-- Express a difference sign as an order between its operands. -/
def differenceOrder (sign : Sign) (a b : Expr) : OrderGoal :=
  match sign with
  | .nonneg => ⟨b, a, false⟩
  | .positive => ⟨b, a, true⟩
  | .nonpos => ⟨a, b, false⟩
  | .negative => ⟨a, b, true⟩

/-- Determine which side of a comparison needs a sign, including signs of differences. -/
def signSearchOrder (goal : Expr) : MetaM (Option OrderGoal) := do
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

/-- Strengthen a known bound by comparing its closed endpoint with the requested
threshold. Keep general arithmetic for comparisons that need more facts. -/
def tryClosedThreshold (goal : Expr) (proofs : Array Expr) : SearchM (Option Expr) := do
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
