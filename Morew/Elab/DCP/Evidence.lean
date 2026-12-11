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

public meta import Morew.Elab.DCP.Evidence.Comparison
public meta import Morew.Elab.Finite
public meta import Morew.Elab.RealOrder
public meta import Morew.Elab.DCP.Evidence.Facts

/-! Bounded proof search for DCP domain obligations.

The comparison search assembles local proofs, specializes scoped bounds at
observed indices, and collects structural signs and certified ranges. It uses
linear arithmetic on the resulting bounds connected to the goal. The search
shares the caller's allowance and returns checked proofs of the original
propositions. -/

public meta section

namespace Morew.Elab.DCP.Evidence

open Lean Lean.Meta Qq Comparison Search

-- Specialize checked functions before opening their range certificates. The
-- resulting proofs must stay in the caller's context and cover its domain.
private def visitCheckedRanges (context : Search.Context) (goal point domain : Expr)
    (facts : Array Expr) (proceed : MetaM Bool) (use : Expr → MetaM (Option Expr))
    (exact : Bool := false) (excludePoint : Bool := false) : MetaM (Option Expr) := do
  let some ranges := context.checkedRanges | return none
  let pointType ← inferType point
  let scope ← getLCtx
  let probe := { context with charge := do if ← proceed then context.charge else pure false }
  let excluded? := if excludePoint then some point.fvarId! else none
  ranges proceed
    (fun function sourceDomain => do
      let specializations ←
        ((checkedSpecializations goal function point pointType facts exact excluded?).run probe).run' {}
      specializations.filterM fun arguments => do
        if ← proceed then isDefEq (mkAppN sourceDomain arguments) domain else pure false)
    (fun specializations range => do
      for arguments in specializations do
        unless ← proceed do break
        let proof ← instantiateMVars (mkAppN range arguments)
        unless (collectFVars {} proof).fvarIds.all scope.contains &&
            (← Morew.Elab.Evidence.complete proof) do continue
        let type ← Expr.reduceStructure (← inferType proof)
        unless type.isAppOfArity ``Set.MapsTo 5 &&
            (← isDefEq type.getAppArgs[3]! domain) do continue
        if let some result ← use proof then return some result
      return none)

-- A strict interval also certifies the weak interval with the same endpoint.
private def weakenCheckedInterval? (proof required : Expr) : MetaM (Option Expr) := do
  let certified ← Expr.reduceStructure (← inferType proof)
  let strict := certified.appArg!
  let weak := required.appArg!
  if weak.isAppOf ``Set.Ici then
    let a : Q(ℝ) := weak.appArg!
    if (← isDefEq strict q(Set.Ioi $a)) && (← isDefEq weak q(Set.Ici $a)) then
      let inclusion := q(show Set.Ioi $a ⊆ Set.Ici $a from Set.Ioi_subset_Ici_self)
      return some (← mkAppM ``Set.MapsTo.mono_right #[proof, inclusion])
  if weak.isAppOf ``Set.Iic then
    let a : Q(ℝ) := weak.appArg!
    if (← isDefEq strict q(Set.Iio $a)) && (← isDefEq weak q(Set.Iic $a)) then
      let inclusion := q(show Set.Iio $a ⊆ Set.Iic $a from Set.Iio_subset_Iic_self)
      return some (← mkAppM ``Set.MapsTo.mono_right #[proof, inclusion])
  return none

private def checkedMapsTo? (goal : Expr) (facts : Array Expr)
    (point? : Option Expr := none) : SearchM (Option Expr) := do
  let context ← read
  unless context.checkedRanges.isSome && goal.isAppOfArity ``Set.MapsTo 5 &&
      goal.getAppArgs[1]!.isConstOf ``Real do return none
  let args := goal.getAppArgs
  attempt goal <| controlAt MetaM fun _ => do
    let core ← readThe Core.Context
    let elapsed := (← IO.getNumHeartbeats) - core.initHeartbeats
    let allowance := if core.maxHeartbeats == 0 then 500_000
      else min 500_000 ((core.maxHeartbeats - elapsed) / 8)
    if allowance == 0 then return none
    let limit := elapsed + allowance
    let reserve? ← context.remaining?.mapM fun remaining => return (← remaining) / 2
    let proceed : MetaM Bool := do
      if let some remaining := context.remaining? then
        if (← remaining) ≤ reserve?.getD 0 then return false
      return (← IO.getNumHeartbeats) - core.initHeartbeats < limit
    let visit (point : Expr) : MetaM (Option Expr) := do
      let value ← Expr.reduceStructure (mkApp args[2]! point)
      visitCheckedRanges context value point args[3]! facts proceed (fun proof => do
        if point?.isNone && proof.containsFVar point.fvarId! then return none
        if ← isDefEq (← inferType proof) goal then return some proof
        let some proof ← weakenCheckedInterval? proof goal | return none
        return if ← isDefEq (← inferType proof) goal then some proof else none)
        (exact := true) (excludePoint := point?.isNone)
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun context => { context with maxHeartbeats := limit }) do
        if let some point := point? then visit point
        else withLocalDeclD `point args[0]! visit)
      fun exception => do
        if exception.isMaxRecDepth then return none
        unless exception.isMaxHeartbeat do throw exception
        Core.checkMaxHeartbeats "DCP checked range evidence"
        return none

-- Apply a checked range at the live evaluation point before searching for its sign.
private def checkedRangeSign? (goal : Expr)
    (localFacts : SearchM (Array Expr × ExprMap Expr) := availableFacts) :
    SearchM (Option Expr) := do
  let context ← read
  unless context.checkedRanges.isSome do return none
  let some (point, domain) := context.evaluation? | return none
  let some (sign, value) ← signView? goal | return none
  unless value.containsFVar point.fvarId! do return none
  let (facts, byType) ← localFacts
  let membership ← mkAppM ``Membership.mem #[domain, point]
  let some hypothesis := byType[membership]? | return none
  attempt goal do
    let target : Q(Set ℝ) := match sign with
      | .nonneg => q(Set.Ici 0)
      | .nonpos => q(Set.Iic 0)
      | .positive => q(Set.Ioi 0)
      | .negative => q(Set.Iio 0)
    let source ← mkLambdaFVars #[point] value
    let requested ← mkAppM ``Set.MapsTo #[source, domain, target]
    let some proof ← checkedMapsTo? requested facts (some point) | return none
    return some (mkApp2 proof point hypothesis)

private def pointIndependent (expr : Expr) : SearchM Bool := do
  let some (point, _) := (← read).evaluation? | return isClosedExpression expr
  if expr.hasMVar || expr.hasLooseBVars || expr.containsFVar point.fvarId! then
    return false
  let (dependent, unresolved) ← Expr.inspectLocals expr (some point.fvarId!)
  return !dependent && !unresolved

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
  let some comparison := comparison? | return ← structural
  let (proof, linear) ← tryFocusedLinearFacts comparison intrinsic.linear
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
    if let some proof ← attempt goal do
        (← read).extra goal then
      return some proof
    if let some proof ← checkedMapsTo? goal facts then return some proof
    if let some proof ← checkedRangeSign? goal (pure (facts, byType)) then return some proof
    for fact in facts do
      if let some proof ← fromFact goal fact depth .reducible then return some proof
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
  unless context.checkedRanges.isSome do return (none, initial)
  let some (point, domain) := context.evaluation? | return (none, initial)
  let membership ← mkAppM ``Membership.mem #[domain, point]
  let (facts, byType) ← availableFacts
  let some hypothesis := byType[membership]? | return (none, initial)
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
          if (← seen.get).contains sourceType then return none
          let mut linear ← collected.get
          let templates ← linearTemplates (mkApp2 range point hypothesis)
          for template in templates do
            if template.arity == 0 then
              let type ← inferType template.proof
              linear ← linear.addGroundComparison template.proof type type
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
      let enumerate := visitCheckedRanges context goal point domain facts proceed useRange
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
  let mut localValues := #[]
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail ||
        !(← Morew.Elab.Evidence.complete declaration.toExpr) do
      unless ← isProp declaration.type do
        localValues := localValues.push declaration.toExpr
  let mut linear : LinearFacts := { localValues }
  let exactProofs ← IO.mkRef ({} : ExactProofs)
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
  let exactProofs ← exactProofs.get
  let memberships ← exactProofs.byType.toArray.filterMapM fun (type, _) => do
    let type ← premiseShape type
    return if type.isAppOfArity ``Membership.mem 5 then some type.appArg! else none
  let localComparisons ← linear.proofs.mapM fun proof => do inferType proof
  return { linear with
    exactProofs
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
      pure (targets.any (fun term => term.isApp && hasLocalHead term))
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
    if matrix.isAppOfArity ``Matrix.diagonal 5 then
      let args := matrix.getAppArgs
      if let some proof ← rule goal ``posSemidefDiagonal #[args[2]!, args[4]!] depth then
        return some proof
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
    -- An explicit vector needs distinct proofs for its entries.
    let literalComparison (target index : Expr) :=
      (target.isAppOfArity ``LE.le 4 || target.isAppOfArity ``LT.lt 4) &&
      (target.getAppArgs.extract 2 4).any (fun operand =>
        operand.isAppOfArity ``Matrix.vecCons 5 && operand.appArg! == index)
    let guardedCoordinate := match body with
      | .forallE _ membership target _ =>
        membership.isAppOfArity ``Membership.mem 5 &&
          membership.getAppArgs[1]!.isAppOfArity ``Finset 1 &&
          membership.appArg! == .bvar 0 && literalComparison target (.bvar 1)
      | _ => false
    let literalCoordinate := guardedCoordinate || literalComparison body (.bvar 0)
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
        let result ← if goal.isAppOfArity ``Set.MapsTo 5 && (← read).checkedRanges.isSome then
            withReader (fun context => { context with
              evaluation? := some (binding, goal.getAppArgs[3]!) }) search
          else search
        let some proof := result | return none
        return some (← mkLambdaFVars #[binding] proof)
    if result.isSome then return result
    unless literalCoordinate do
      if let some proof ← concreteCoordinates then return some proof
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
          solveArguments goal fact depth transparency then
        return some result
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

-- Match ordinary premise aliases only against a goal with the same proposition head.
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
        let premise ← premiseShape type sameHead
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
    if names.size == 2 && (← pointIndependent b) && !(← pointIndependent a) then
      names := names.reverse
    rules := rules ++ names.map (fun name => (name, (#[a, b] : Array Expr)))
  if head == some ``Real.exp && args.size == 1 then
    if sign == .nonneg then rules := rules.push (``nonnegExp, #[args[0]!])
    if sign == .positive then rules := rules.push (``positiveExp, #[args[0]!])
  if head == some ``Real.sqrt && args.size == 1 then
    if sign == .nonneg then rules := rules.push (``nonnegSqrt, #[args[0]!])
    if sign == .positive then rules := rules.push (``positiveSqrt, #[args[0]!])
  if head == some ``Morew.Fn.geoMean && args.size == 2 then
    if sign == .nonneg then rules := rules.push (``Morew.Fn.geoMean_nonneg, #[args[1]!])
    if sign == .positive then rules := rules.push (``Morew.Fn.geoMean_pos, #[args[1]!])
  if sign == .nonneg && args.size == 3 then
    if head == some ``Morew.Fn.sumLargest then
      rules := rules.push (``Morew.DCP.Atoms.sumLargest_nonneg, #[args[1]!, args[2]!])
    if head == some ``Morew.Fn.cvar then
      rules := rules.push (``Morew.DCP.Atoms.cvar_nonneg, #[args[1]!, args[2]!])
  if sign == .nonneg || sign == .positive then
    let powerArgs? ←
      if head == some ``Real.rpow && args.size == 2 then pure (some args)
      else if head == some ``HPow.hPow && args.size == 6 then do
        let base : Q(ℝ) := args[4]!
        if ← canonical value q($base ^ (1 : ℝ)) 2 then pure (some #[base, args[5]!])
        else pure none
      else pure none
    if let some operands := powerArgs? then
      rules := rules.push ((if sign == .nonneg then ``nonnegRpow else ``positiveRpow), operands)
  if head == some ``Finset.sum && args.size == 5 then
    if sign == .nonneg then
      rules := rules ++ #[( ``nonnegEmptySum, #[args[3]!, args[4]!]),
        (``nonnegSum, #[args[3]!, args[4]!])]
    if sign == .nonpos then
      rules := rules ++ #[( ``nonposEmptySum, #[args[3]!, args[4]!]),
        (``nonposSum, #[args[3]!, args[4]!])]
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

/-- Prove an obligation using the supplied step authority. Speculative scheduling
slices and failed alternatives retain their shared charges. Caller state is preserved,
and local resource failures are distinguished from unavailable evidence. The optional
remaining allowance skips finite enumerations that cannot fit in the shared budget. -/
def proveWithBudget (goal : Expr) (spend : MetaM Bool) (facts : Array Expr := #[])
    (extra : Expr → MetaM (Option Expr) := fun _ => pure none)
    (rules : RuleProvider := fun _ _ _ => pure none)
    (ranges : Option RangeProvider := none)
    (remaining? : Option (MetaM Nat) := none)
    (checkedRanges : Option CheckedRanges := none) :
    MetaM (Except Failure Expr) := do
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
            { facts, extra, charge, remaining?, rules, ranges, checkedRanges }).run {}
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
