/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.Evidence.Facts

/-! Select checked ranges for DCP domain obligations, signs, and comparisons. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Search

open Lean Lean.Meta Qq Comparison

-- A sum's membership proof can determine an index absent from its summand.
private partial def completeRangeArguments (parameters facts : Array Expr) (excluded? : Option FVarId) :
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
      unless declaration.isImplementationDetail || excluded? == some declaration.fvarId do
        locals := locals.push declaration.toExpr
    pure locals.reverse
  -- Later premises can depend on this choice. Keep it only if it leads to a
  -- complete specialization.
  for candidate in candidates do
    unless ← spend do return none
    let completed ← controlAt MetaM fun run => withoutModifyingState <| run do
      unless ← withReducible (isDefEq type (← inferType candidate)) do return none
      parameter.mvarId!.assign candidate
      completeRangeArguments parameters facts excluded?
    if completed.isSome then return completed
  return none

/-- Match a closed range family at the current decision point. An exact lookup
matches only the requested value. An affine lookup also uses anchored subterms. -/
def checkedSpecializations (goal function point pointType : Expr) (facts : Array Expr)
    (exact : Bool := false) (excluded? : Option FVarId := none) : SearchM (Array (Array Expr)) := do
  unless ← spend do return #[]
  let type ← whnf (← inferType function)
  let .forallE _ input output _ := type | return #[]
  if output.isConstOf ``Real then
    unless ← withReducible (isDefEq input pointType) do return #[]
    let application ← Expr.reduceStructure (mkApp function point)
    if exact then
      return if ← isDefEq goal application then #[#[]] else #[]
    let value ← normalizeComparisonOperand application spend
    return if (goal.find? (· == value)).isSome then #[#[]] else #[]
  controlAt MetaM fun run => withoutModifyingState <| run do
    let (arguments, _, output) ← forallMetaTelescopeReducing type
    unless output.isConstOf ``Real && arguments.size > 1 do return #[]
    unless ← withReducible (isDefEq (← inferType arguments.back!) pointType) do return #[]
    let parameters := arguments.extract 0 (arguments.size - 1)
    let application ← Expr.reduceStructure (mkAppN function (parameters.push point))
    let value ← if exact then pure application else normalizeComparisonOperand application spend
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
          completeRangeArguments parameters facts excluded?
        if let some arguments := specialized then
          unless result.contains arguments do result := result.push arguments
      if exact then break
      match term with
      | .app .. => pending := term.getAppArgs.toList ++ pending
      | .proj _ _ value | .mdata _ value => pending := value :: pending
      | _ => pure ()
    return result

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

/-- Find a checked range that proves the requested domain obligation. -/
def checkedMapsTo? (goal : Expr) (facts : Array Expr)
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

/-- Apply a checked range at the live evaluation point to prove a sign. -/
def checkedRangeSign? (goal : Expr)
    (localFacts : SearchM (Array Expr × ExprMap Expr) := availableFacts) :
    SearchM (Option Expr) := do
  let context ← read
  unless context.checkedRanges.isSome do return none
  let some (point, domain) := context.evaluation? | return none
  unless goal.containsFVar point.fvarId! do return none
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

/-- Apply checked ranges at the live evaluation point and add their comparisons to the pool. -/
def collectCheckedLinear (goal : Expr) (initial : LinearFacts) :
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

end Morew.Elab.DCP.Evidence.Search
