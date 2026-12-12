/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atoms.Risk
public import Morew.Elab.DCP.Evidence.Rules
public import Morew.Elab.Evidence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith

public meta import Morew.Elab.DCP.Evidence.DomainFacts
public meta import Morew.Elab.DCP.Evidence.Ranges
public meta import Morew.Elab.Finite

/-! Bounded proof search for DCP domain obligations.

The comparison search assembles local proofs, specializes scoped bounds at
observed indices, and collects structural signs and certified ranges. It uses
linear arithmetic on the resulting bounds connected to the goal. The search
shares the caller's allowance and returns checked proofs of the original
propositions. -/

public meta section

namespace Morew.Elab.DCP.Evidence

open Lean Lean.Meta Qq Comparison Search

private def literalComparisonLookup? (target index : Expr) : Option Expr := do
  guard (target.isAppOfArity ``LE.le 4 || target.isAppOfArity ``LT.lt 4)
  (target.getAppArgs.extract 2 4).find? fun operand =>
    operand.isAppOfArity ``Matrix.vecCons 5 && operand.appArg! == index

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
  if let some proof ← checkedRangeSign? goal then return some proof
  let structuralPass := intrinsic.pass == .structural
  let comparison? ← realComparison? goal
  if comparison?.isNone then
    if let some proof ← scopedExactProof goal intrinsic.linear then return some proof
    if let some proof ← intrinsic.linear.reducibleProof? goal then return some proof
  if structuralPass && !goal.hasFVar then
    if let some proof ← proveNumeric goal then return some proof
    unless comparison?.any (fun c => (comparisonEndpoints c).any hasComparisonAnchor) do
      return none
  let comparison? ← comparison?.mapM (normalizeComparisonOperands · spend)
  let structuralGoal := comparison?.getD goal
  let canDecompose ← if structuralPass then do
    match ← signView? structuralGoal with
    | some (_, value) => pure (!hasLocalHead (← Expr.reduceStructure value (preserveLets := true)))
    | none => pure comparison?.isNone
  else pure true
  let structural (linear : LinearFacts) : SearchM (Option Expr) := do
    unless canDecompose do return none
    -- Keep guards already selected for the premise when decomposing it.
    let added := linear.proofs.extract intrinsic.linear.proofs.size linear.proofs.size
    withReader (fun context => { context with
      intrinsic? := some { intrinsic with linear }
      facts := context.facts ++ added }) <|
      attempt goal (proveStructural structuralGoal depth)
  let some comparison := comparison? | return ← structural intrinsic.linear
  let linear ← extendDomainFacts comparison intrinsic.linear depth
  let (proof, linear) ← tryFocusedLinearFacts comparison linear
  if proof.isSome then return proof
  if linear.families.isEmpty then return ← structural linear
  if structuralPass && canDecompose then
    -- Check a bound on the whole premise before requesting signs of its operands.
    -- Reserve the rest of the intrinsic allowance for the structural rule.
    let endpoints := (comparisonEndpoints comparison).filter hasComparisonAnchor
    let matched ← withIntrinsicBudget linear (some <$>
      specializeLocalComparisons comparison endpoints linear depth (followLinks := false))
      (pass := .structural)
    if let some (some proof, _) := matched then return some proof
    if let some proof ← structural linear then return some proof
    let some (_, specialized) := matched | return none
    return (← tryFocusedLinearFacts comparison specialized (checkThresholds := false)).1
  let targets ← comparisonTargets #[comparison]
  -- Try known bounds at these indices before decomposing the expression.
  if targets.any isIndexedTarget then
    let (proof, specialized) ← specializeLocalComparisons comparison targets linear depth
    if proof.isSome then return proof
    if structuralPass then return none
    return ← structural specialized
  if let some proof ← structural linear then return some proof
  return (← specializeLocalComparisons comparison targets linear depth).1

private partial def proveCore (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  unless ← spend do return none
  unless ← withinDepth depth do return none
  let goal ← instantiateMVars goal
  if goal.hasMVar || (← read).active.contains goal then return none
  withReader (fun context => { context with active := context.active.insert goal }) do
    if let some intrinsic := (← read).intrinsic? then
      return ← proveIntrinsicPremise goal depth intrinsic
    let (facts, byType, localBounds) ← collectAvailableFacts (← read).domainFacts?.isSome
    if let some proof := byType[goal]? then return some proof
    if let some proof ← attempt goal do
        (← read).extra goal then
      return some proof
    if let some proof ← checkedMapsTo? goal facts then return some proof
    if let some proof ← checkedRangeSign? goal (pure (facts, byType)) then return some proof
    let (result, facts) ← DomainFacts.forGoal goal facts byType localBounds depth
    if let some proof := result then return some proof
    for fact in facts do
      if let some proof ← fromFact goal fact depth .reducible then return some proof
    -- A guard on a whole affine matrix can use different instance wrappers
    -- from the reified map. Match it before decomposing the matrix.
    if isMatrixPredicate goal then
      if let some proof ← fromPremiseAliases goal facts depth then return some proof
    let search := (← read).comparisonSearch
    let comparison? ← if search == .disabled then pure none else
      (← realComparison? goal).mapM (normalizeComparisonOperands · spend)
    let mut linear? := none
    if let some comparison := comparison? then
      if search == .full && (← tryLinearBeforeSignRules comparison) then
        let (result, linear) ← prepareLinear comparison goal facts depth
        if let some proof := result then return some proof
        linear? := some linear
    let structuralGoal := comparison?.getD goal
    let directStructural := attempt goal <| withComparisonSearch
      (if comparison?.isSome then .direct else search) (proveStructural structuralGoal depth)
    let structural ← match linear? with
      | some linear => do
        let proof ← tryIntrinsic structuralGoal depth linear
        let context ← read
        -- A structural rule can open binders where checked child ranges apply.
        if proof.isNone && context.checkedRanges.isSome && context.evaluation?.isSome then
          directStructural
        else pure proof
      | none => directStructural
    if let some proof := structural then return some proof
    let mode := if comparison?.isSome then .direct else search
    if let some proof ← withComparisonSearch mode (fromRules goal depth) then
      return some proof
    unless isMatrixPredicate goal do
      if let some proof ← withComparisonSearch mode (fromPremiseAliases goal facts depth) then
        return some proof
    let some comparison := comparison? | return none
    proveLinear comparison goal facts depth linear?

-- Complete a scoped comparison whose indices are determined by matching a term
-- or a premise. Check the inferred indices before retaining the proof.
private partial def completeLinearFact (fact : ScopedFact)
    (known : ExprMap Expr) (depth : Nat) (inScope? : Option (Expr → Bool) := none) :
    SearchM (Option Expr) := do
  if !(← withinDepth depth) || !(← spend) then return none
  let comparison ← instantiateMVars (← inferType fact.proof)
  let normalized? ← if comparison.hasMVar then pure none
    else some <$> normalizeComparisonOperands comparison spend
  if let some normalized := normalized? then
    if known.contains normalized then return none
  attemptProof none do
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
    return some (← mkAppOptM ``id #[some comparison, some proof])

-- Consume the offered ranges in one traversal. A comparison can prove the goal
-- while its auxiliary declarations are available. Retained comparisons stay in
-- the caller's environment and local context.
private partial def linearWithRanges (goal : Expr) (linear : LinearFacts)
    (depth : Nat) : SearchM (Option Expr) := do
  let some ranges := (← read).ranges | return none
  if !(← withinDepth depth) || !(← spend) then return none
  let connected ← linear.focusedComparisons goal
  let sources := #[goal] ++ (← connected.mapM fun proof => do inferType proof)
  let anchors ← comparisonTargets sources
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
              let some proof ← completeLinearFact fact (← known) depth | pure none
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

-- Specialize scoped bounds at typed terms of the goal, then try their connected
-- comparisons before extending the search to other expressions.
private partial def specializeLocalComparisons (goal : Expr) (initialTargets : Array Expr)
    (initial : LinearFacts) (depth : Nat) (followLinks : Bool := true) :
    SearchM (Option Expr × LinearFacts) := do
  if initial.families.isEmpty || initialTargets.isEmpty then return (none, initial)
  withComparisonSearch .direct do
    let structural := (← read).intrinsic?.any (·.pass == .structural)
    let mut templates := initial.families.foldl (· ++ ·) #[]
    let mut graph ← if followLinks then initial.comparisonGraph (← comparisonGraphView?) else pure {}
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
      -- A whole linked endpoint can anchor several indices at once. Match
      -- it as written, without forming combinations of its individual terms.
      for index in graph.occurrences[key]?.getD #[] do
        if visited.contains index then continue
        visited := visited.insert index
        for term in graph.terms[index]! do
          neighbors := neighbors.push term.expr
      let linkedEndpoint := cursor > initialTargets.size && !hasLocalHead target
      if !linkedEndpoint || target.isApp then
        for template in templates do
          if (← get).exhausted then break
          if let some comparison ← attemptProof none do
              matchLinearFact #[target] (← template.openFact) (pure linear.byType) depth
                (some linear.indexInScope) (endpointsOnly := !followLinks || linkedEndpoint) then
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
                neighbors := neighbors ++ (← comparisonTargets #[← inferType comparison])
              let previous := linear
              linear ← extendDomainFacts (← inferType comparison) linear depth
              if previous.proofs.size < linear.proofs.size then
                graph ← linear.comparisonGraph (← comparisonGraphView?)
              for i in [previous.families.size:linear.families.size] do
                templates := templates ++ linear.families[i]!
      for endpoint in neighbors do
        if !scheduled.contains endpoint then
          scheduled := scheduled.insert endpoint
          targets := targets.push endpoint
      let count := linear.proofs.size - initial.proofs.size
      -- A structural premise has a small allowance. Try the bounds matched
      -- at its own terms before following links to additional endpoints.
      let direct := structural && cursor == initialTargets.size
      if followLinks && compared < count &&
          (direct || cursor == targets.size || nextBatch ≤ count) then
        let (proof, focused) ← tryFocusedLinearFacts goal linear (checkThresholds := !structural)
        if proof.isSome then return (proof, focused)
        linear := focused
        compared := count
        nextBatch := 2 * count
      if (← get).exhausted then break
    return (none, linear)

-- Prove signs from the fixed local pool. The resulting proofs are only inputs
-- to comparison search, so one sign request cannot cause other requests to retry.
private partial def collectGoalSigns (goal : Expr) (initial : LinearFacts) (depth : Nat) :
    SearchM (Option Expr × LinearFacts) := do
  let terms ← signTargets goal initial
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

-- Prepare each newly reached guard once, with the same scope and charges
-- as the initial comparisons. Only complete guards can supply new indices.
private partial def addLinearSources (initial : LinearFacts) (facts : Array Expr) (depth : Nat) :
    SearchM LinearFacts := do
  let mut linear := initial
  let exactProofs ← IO.mkRef initial.exactProofs
  for fact in facts do
    let type ← inferType fact
    if linear.sourceTypes.contains type then continue
    linear := { linear with sourceTypes := linear.sourceTypes.insert type }
    let mut family := #[]
    for template in ← linearTemplates fact (exactProofs? := some exactProofs) do
      if template.arity == 0 then
        if let some proof ← completeLinearFact { proof := template.proof } linear.byType depth then
          linear ← linear.add proof
      else
        family := family.push template
    unless family.isEmpty do
      linear := { linear with families := linear.families.push family }
  return { linear with exactProofs := ← exactProofs.get }

private partial def extendDomainFacts (comparison : Expr) (initial : LinearFacts) (depth : Nat) :
    SearchM LinearFacts := do
  let facts ← DomainFacts.additional comparison initial
  if facts.isEmpty then return initial
  let linear ← addLinearSources initial facts depth
  let added := linear.proofs.extract initial.proofs.size linear.proofs.size
  let types ← added.mapM fun proof => do inferType proof
  return { linear with indexSources := initial.indexSources ++ types }

-- Read local comparison proofs and the scopes in which their templates apply.
private partial def localLinearFacts (goal originalGoal : Expr) (facts : Array Expr) (depth : Nat) :
    SearchM LinearFacts := do
  let mut localValues := #[]
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail ||
        !(← Morew.Elab.Evidence.complete declaration.toExpr) do
      unless ← isProp declaration.type do
        localValues := localValues.push declaration.toExpr
  let linear ← addLinearSources { localValues } facts depth
  let linear ← if !linear.proofs.isEmpty && #[``LT.lt, ``LE.le, ``Eq].any goal.isAppOf then
      extendDomainFacts goal linear depth
    else pure linear
  let memberships ← linear.exactProofs.byType.toArray.filterMapM fun (type, _) => do
    let type ← premiseShape type
    return if type.isAppOfArity ``Membership.mem 5 then some type.appArg! else none
  let localComparisons ← linear.proofs.mapM fun proof => do inferType proof
  return { linear with
    indexSources := #[originalGoal, goal] ++ memberships ++ localComparisons }

-- Specialization uses the local sources before any ranges are added.
private partial def groundLinearFacts (goal : Expr) (initial : LinearFacts) (depth : Nat) :
    SearchM (Option Expr × LinearFacts) := do
  if initial.families.isEmpty then return (none, initial)
  let targets ← comparisonTargets #[goal]
  let (result, scopedFacts) ← specializeLocalComparisons goal targets initial depth
  if result.isSome then return (result, scopedFacts)
  tryFocusedLinearFacts goal scopedFacts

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
    -- Structural premises can use scoped bounds at indices occurring in the goal.
    -- Checked ranges use the same live scope and local comparison pool.
    let checked := context.checkedRanges.isSome && context.evaluation?.isSome
    let hasAnchors ← if checked then pure true else do
      let targets ← comparisonTargets #[goal]
      pure (targets.any isIndexedTarget)
    if hasAnchors then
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
    for fact in ← DomainFacts.additional goal linear do
      let type ← inferType fact
      let some comparison ← realComparison? type | continue
      unless ← spend do break
      linear ← linear.addGroundComparison fact type comparison
    return (← tryFocusedLinearFacts goal linear).1
  let (result, initial) ← match initial? with
    | some linear => pure (none, linear)
    | none => prepareLinear goal originalGoal facts depth
  if let some proof := result then return some proof
  linearWithRanges goal initial depth

-- Prove a uniform comparison on the entries without reducing a lookup at each index.
private partial def proveLiteralComparison (goal body lookup : Expr) (depth : Nat) :
    SearchM (Option Expr) := do
  let vector := lookup.appFn!
  if vector.hasLooseBVars then return none
  let predicate? ← withLocalDeclD `entry body.getAppArgs[0]! fun entry => do
    let predicate := body.replace fun term => if term == lookup then some entry else none
    if predicate.hasLooseBVars then return none
    return some (← mkLambdaFVars #[entry] predicate)
  let some predicate := predicate? | return none
  attempt goal do
    let context ← read
    let linear? ← if context.intrinsic?.isSome || context.comparisonSearch != .direct then
        pure none
      else some <$> localLinearFacts goal goal (← availableFacts).1 depth
    proveLiteralEntries predicate vector fun entry => do
      let premise := predicate.beta #[entry]
      if let some linear := linear? then
        let linear := { linear with indexSources := linear.indexSources.push premise }
        let proof ← withReader (fun context => { context with checkedRanges := none }) <|
          withIntrinsicBudget linear (pass := .structural) do
            if let some proof ← attempt premise (proveStructural premise (depth + 1)) then
              return some proof
            proveCore premise (depth + 1)
        if proof.isSome then return proof
      proveCore premise (depth + 1)

-- Recover the parameters and algebra of a polymorphic matrix theorem from the
-- exact target, leaving its premises to ordinary bounded search.
private partial def matrixRule (goal : Expr) (name : Name) (depth : Nat) :
    SearchM (Option Expr) :=
  attempt goal do
    unless ← spend do return none
    let proof ← mkFreshExprMVar goal
    let rule ← mkConstWithFreshMVarLevels name
    -- A certified affine map can present matrix arithmetic through the
    -- canonical pointwise instances instead of Matrix's instance wrappers.
    let pending ← proof.mvarId!.apply rule
    solveArguments goal { proof, pending := pending.toArray.map mkMVar } depth

private partial def proveStructural (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  if goal.isAppOfArity ``LT.lt 4 then
    let args := goal.getAppArgs
    if args[0]!.isConstOf ``Nat && (← getNatValue? args[2]!) == some 0 then
      if let some proof ← attempt goal do
          unless ← spend do return none
          return some (← mkAppOptM ``Fin.pos' #[some args[3]!, none]) then
        return some proof
      if let some proof ← rule goal ``Nat.pos_of_ne_zero #[] depth then return some proof
  if goal.isAppOf ``Matrix.IsSymm then
    let matrix ← Expr.reduceStructure goal.appArg!
    for name in Morew.Elab.Evidence.MatrixRules.structuralRules matrix do
      if let some proof ← matrixRule goal name depth then return some proof
    return ← rule goal ``isSymmOfPosSemidef #[matrix] depth
  if goal.isAppOf ``Matrix.PosDef then
    let matrix ← Expr.reduceStructure goal.appArg!
    unless matrix.isAppOf ``OfNat.ofNat do return none
    let some n ← Expr.squareRealMatrixDimension? (← inferType matrix) | return none
    let n : Q(ℕ) := n
    unless ← isDefEq matrix q(1 : Matrix (Fin $n) (Fin $n) ℝ) do return none
    return ← matrixRule goal ``Matrix.PosDef.one depth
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
    if matrix.isAppOfArity ``Matrix.diagonal 5 then
      let args := matrix.getAppArgs
      if let some proof ← rule goal ``posSemidefDiagonal #[args[2]!, args[4]!] depth then
        return some proof
    if let some proof ← rule goal ``posSemidefZero #[] depth then return some proof
    if let some proof ← rule goal ``posSemidefEmpty #[matrix] depth then return some proof
    return ← matrixRule goal ``Matrix.PosDef.posSemidef depth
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
    let lookup? := literalComparisonLookup? body (.bvar 0)
    if let some lookup := lookup? then
      if let some proof ← proveLiteralComparison goal body lookup depth then return some proof
    let guardedCoordinate := match body with
      | .forallE _ membership target _ =>
        membership.isAppOfArity ``Membership.mem 5 &&
          membership.getAppArgs[1]!.isAppOfArity ``Finset 1 &&
          membership.appArg! == .bvar 0 && (literalComparisonLookup? target (.bvar 1)).isSome
      | _ => false
    let literalCoordinate := guardedCoordinate || lookup?.isSome
    let concreteCoordinates : SearchM (Option Expr) := do
      let typeShape ← whnf type
      unless typeShape.isAppOfArity ``Fin 1 do return none
      let some dimension ← getNatValue? (← whnf typeShape.getAppArgs[0]!) | return none
      if let some remaining := (← read).remaining? then
        if dimension > (← remaining) then
          modify fun state => { state with exhausted := true }
          return none
      -- Charge before allocating each coordinate; the caller owns the allowance.
      attempt goal do
        let linear? ← if literalCoordinate then do
            if let some intrinsic := (← read).intrinsic? then pure (some intrinsic.linear)
            else some <$> localLinearFacts goal goal (← availableFacts).1 depth
          else pure none
        let focused (premise : Expr) : SearchM (Option Expr) := do
          let some linear := linear? | return none
          let some comparison ← realComparison? premise | return none
          let comparison ← normalizeComparisonOperands comparison spend
          if ← tryLinearBeforeSignRules comparison then
            (·.1) <$> tryFocusedLinearFacts comparison linear
          else pure none
        let mut values := #[]
        for k in [:dimension] do
          unless ← spend do return none
          let index ← mkAppM ``Fin.ofNat #[mkNatLit dimension, mkNatLit k]
          let premise := body.instantiate1 index
          let proof? ← match premise with
            | .forallE name membership target info =>
              if guardedCoordinate then
                withLocalDecl name info membership fun hi => do
                  let target := target.instantiate1 hi
                  let proof? ← if let some absent ← proveFinsetMembership? membership (negated := true) then
                      some <$> mkFalseElim target (mkApp absent hi)
                    else focused target
                  proof?.mapM (mkLambdaFVars #[hi] ·)
              else pure none
            | _ => focused premise
          let some proof ← if proof?.isSome then pure proof? else proveCore premise (depth + 1)
            | return none
          values := values.push proof
        let motive := Expr.lam name type body info
        return some (← mkFiniteFamily motive values)
    if literalCoordinate then
      if let some proof ← concreteCoordinates then return some proof
    let result ← attempt goal <| withLocalDecl name info type fun binding => do
        let target := body.instantiate1 binding
        if let some excluded ← proveFinsetMembership? type (negated := true) then
          let proof ← mkFalseElim target (mkApp excluded binding)
          return some (← mkLambdaFVars #[binding] proof)
        let search := proveCore target (depth + 1)
        let result ← if goal.isAppOfArity ``Set.MapsTo 5 then
            withReader (fun context => { context with
              evaluation? := some (binding, goal.getAppArgs[3]!), membership? := none }) search
          else if let some index := (← read).domainFacts? then do
            let some (point, domain) := (← read).evaluation? | search
            if domain == index.domain && (← read).membership?.isNone &&
                (← isDefEq type (← mkAppM ``Set.Mem #[domain, point])) then
              withReader (fun context => { context with membership? := some binding }) search
            else search
          else search
        let some proof := result | return none
        return some (← mkLambdaFVars #[binding] proof)
    if result.isSome then return result
    unless literalCoordinate do
      if let some proof ← concreteCoordinates then return some proof
  if reduced.isAppOfArity ``Eq 3 then
    let args := reduced.getAppArgs
    -- For repeated off-diagonal blocks the transpose equality is symmetry
    -- of the block itself. Use its guards and structural rules.
    if args[1]!.isAppOf ``Matrix.transpose then
      let block := args[1]!.appArg!
      if ← withReducible (isDefEq block args[2]!) then
        let symmetric ← mkAppM ``Matrix.IsSymm #[block]
        if let some proof ← proveCore symmetric (depth + 1) then return some proof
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
    (depth : Nat) (transparency : TransparencyMode := .reducible)
    (fixedMargin? : Option Expr := none) : SearchM (Option Expr) := do
  -- An index omitted from the conclusion can come from membership in a fixed support.
  for argument in fact.pending do
    let argument ← instantiateMVars argument
    if !argument.isMVar then continue
    let type ← instantiateMVars (← inferType argument)
    unless type.hasMVar && (← isProp type) do continue
    let membership ← premiseShape type
    unless membership.isAppOfArity ``Membership.mem 5 && !membership.appFn!.hasMVar do
      continue
    for candidate in (← availableFacts).1 do
      if let some result ← visitFact goal { proof := candidate } .complete fun candidate => do
          let candidateType ← premiseShape (← inferType candidate.proof)
          unless candidateType.isAppOfArity ``Membership.mem 5 &&
              (← withTransparency transparency (isDefEq candidateType membership)) do
            return none
          argument.mvarId!.assign candidate.proof
          solveArguments goal fact depth transparency fixedMargin? then
        return some result
  -- A margin may depend on the support index, but never on the decision point.
  if let some margin := fixedMargin? then
    let margin ← instantiateMVars margin
    if margin.hasMVar then return none
    if let some (point, _) := (← read).evaluation? then
      if ← Expr.depends point margin then return none
  -- Check fixed bounds before spending the allowance on pointwise premises.
  let pending ← if fact.pending.size < 2 then pure fact.pending else do
    let mut fixedBounds := #[]
    let mut remaining := #[]
    for argument in fact.pending do
      let argument ← instantiateMVars argument
      if !argument.isMVar then continue
      let type ← instantiateMVars (← inferType argument)
      if (type.isAppOfArity ``LE.le 4 || type.isAppOfArity ``LT.lt 4) &&
          (← pointIndependent type) then
        fixedBounds := fixedBounds.push argument
      else
        remaining := remaining.push argument
    pure (fixedBounds ++ remaining)
  for argument in pending do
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
  let type ← inferType fact.proof
  if isMatrixPredicate type then return none
  let type ← if type.isAppOf ``Membership.mem then
      whnfHeadPred type fun type => pure (!isMatrixPredicate type)
    else whnf type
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

-- Match premise aliases by proposition head, including matrix-domain implications.
private partial def fromPremiseAliases (goal : Expr) (facts : Array Expr)
    (depth : Nat) : SearchM (Option Expr) := do
  let shape ← premiseShape goal
  let sameHead (type : Expr) :=
    let head := type.getAppFn
    match shape.getAppFn with
    | .const name _ => head.isConstOf name
    | .fvar id => head.isFVar && head.fvarId! == id
    | _ => shape.isForall && type.isForall
  for proof in facts do
    if let some proof ← visitFact goal { proof } .scoped fun fact => do
        let type ← inferType fact.proof
        let premise ← if isMatrixPredicate shape && type.isAppOf ``Membership.mem then
            reduceMembership type
          else premiseShape type sameHead
        if isMatrixPredicate shape && !sameHead premise then
          let some (bound, margin?) ← matrixImplication? shape premise fact | return none
          return ← solveArguments goal bound depth .default margin?
        unless sameHead premise && (← isDefEq premise shape) do return none
        solveArguments goal fact depth .default then
      return some proof
  return none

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
            completeLinearFact fact (← known) depth inScope?
        if let some proof := proof? then
          if let some result ← accept proof then return some result
    return none
  if let some proof ← matchTerms endpoints then return some proof
  if endpointsOnly || (← get).exhausted then return none
  let terms ← connectedTerms comparison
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

private partial def extremumWitness (goal indexType : Expr) (operands : Array Expr)
    (name : Name) (sign : Sign) (depth : Nat) : SearchM (Option Expr) := do
  let shape ← whnf indexType
  if shape.isAppOfArity ``Fin 1 then
    if let some dimension ← getNatValue? (← whnf shape.appArg!) then
      let enough : Bool ← match (← read).remaining? with
        | some remaining => pure (decide (dimension ≤ (← remaining)))
        | none => pure true
      if enough then
        let mut candidates := #[]
        for k in [:dimension] do
          unless ← spend do return none
          let i ← mkAppM ``Fin.ofNat #[mkNatLit dimension, mkNatLit k]
          let membership ← mkAppM ``Membership.mem #[operands[0]!, i]
          let some included ← proveFinsetMembership? membership | continue
          let args := operands ++ #[i, included]
          -- Test a numerical baseline before searching for signs of variable terms.
          let term ← reduceCoordinates (mkApp operands[2]! i)
          if let some proof ← attempt goal do
              let some signed ← proveNumeric (signGoal sign term) | return none
              return some (← mkAppM name (args.push signed)) then
            return some proof
          candidates := candidates.push args
        for args in candidates do
          if let some proof ← rule goal name args depth then return some proof
  -- The sign rule can also infer its witness from a supplied membership fact.
  rule goal name operands depth

private partial def proveSign (goal : Expr) (sign : Sign) (source : Expr)
    (depth : Nat) : SearchM (Option Expr) := do
  let value ← reduceCoordinates source
  if value != source then
    if let some proof ← proveCore (signGoal sign value) (depth + 1) then return some proof
  if let some proof ← proveLiteralCoordinateSign goal sign value then return some proof
  let mut rules ← simpleSignRules sign value
  let args := value.getAppArgs
  let head := value.getAppFn.constName?
  if args.size == 6 && (head == some ``HAdd.hAdd || head == some ``HSub.hSub) then
    let a : Q(ℝ) := args[4]!
    let b : Q(ℝ) := args[5]!
    let mut names : Array Name := #[]
    if head == some ``HAdd.hAdd && (← canonical value q($a + $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegAdd] | .nonpos => #[``nonposAdd]
        | .positive => #[``positiveAddLeft, ``positiveAddRight]
        | .negative => #[``negativeAddLeft, ``negativeAddRight]
      if names.size == 2 && (← pointIndependent b) && !(← pointIndependent a) then
        names := names.reverse
      if (← read).intrinsic?.any (·.pass == .structural) then
        let swap := isClosedExpression a
        if swap != isClosedExpression b then
          -- Use a fixed summand's sign before preparing a shifted comparison.
          if let some proof ← rule goal names[0]! #[a, b] depth then return some proof
          names := names.extract 1 names.size
          let openTerm : Q(ℝ) := if swap then b else a
          let offset : Q(ℝ) := if swap then a else b
          if let some proof ← attempt goal do
              let comparison := OrderGoal.ofShiftedSign sign openTerm offset
              let some proof ← proveCore comparison.expr (depth + 1) | return none
              return some (← sign.proveShifted openTerm offset swap proof) then
            return some proof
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
    rules := rules ++ names.map (fun name => (name, (#[a, b] : Array Expr)))
  if (head == some ``Finset.sup' || head == some ``Finset.inf') && args.size == 6 then
    let sup := head == some ``Finset.sup'
    let operands := args.extract 3 6
    let witness? := match sup, sign with
      | true, .nonneg => some ``nonnegSupOfMember
      | true, .positive => some ``positiveSupOfMember
      | false, .nonpos => some ``nonposInfOfMember
      | false, .negative => some ``negativeInfOfMember
      | _, _ => none
    if let some witness := witness? then
      if let some proof ← extremumWitness goal args[1]! operands witness sign depth then
        return some proof
    let name := match sup, sign with
      | true, .nonneg => ``nonnegSup
      | true, .nonpos => ``nonposSup
      | true, .positive => ``positiveSup
      | true, .negative => ``negativeSup
      | false, .nonneg => ``nonnegInf
      | false, .nonpos => ``nonposInf
      | false, .positive => ``positiveInf
      | false, .negative => ``negativeInf
    rules := rules.push (name, operands)
  for (name, operands) in rules do
    if let some proof ← rule goal name operands depth then return some proof
  if sign == .nonneg || sign == .nonpos then
    -- Let the original nonstrict goal drive the comparison search. Its strict
    -- variant can still use the structural rules and supplied evidence.
    return ← withComparisonSearch .disabled <|
      rule goal (if sign == .nonneg then ``weakenPositive else ``weakenNegative) #[value] depth
  return none

end

/-- Run the checker with its scoped evidence sources and shared charging authority. -/
def Search.prove (goal : Expr) (sources : Search.Context) : MetaM (Except Failure Expr) := do
  let saved ← saveState
  tryCatchRuntimeEx
    (State.withIsolatedMVars do
      try
        unless (← isProp goal) && (← Morew.Elab.Evidence.complete goal) do
          return .error .unavailable
        for fact in sources.facts do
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
            if ← sources.charge then return true
            denied.set true
            return false
          let (proof?, state) ← ((proveCore goal 0).run { sources with charge }).run {}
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

/-- Prove an obligation using the supplied step authority. Speculative scheduling
slices and failed alternatives retain their shared charges. Caller state is preserved,
and local resource failures are distinguished from unavailable evidence. The optional
remaining allowance skips finite enumerations that cannot fit in the shared budget. -/
def proveWithBudget (goal : Expr) (spend : MetaM Bool) (facts : Array Expr := #[])
    (extra : Expr → MetaM (Option Expr) := fun _ => pure none)
    (rules : RuleProvider := fun _ _ _ => pure none)
    (ranges : Option RangeProvider := none)
    (remaining? : Option (MetaM Nat) := none)
    (checkedRanges : Option CheckedRanges := none)
    (evaluation? : Option (Expr × Expr) := none) :
    MetaM (Except Failure Expr) :=
  Search.prove goal { facts, extra, charge := spend, remaining?, rules, ranges, checkedRanges, evaluation? }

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
