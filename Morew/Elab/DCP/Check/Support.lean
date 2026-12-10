/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Rules
public meta import Morew.Elab.DCP.Check.Session
public meta import Morew.Elab.DCP.Match
public meta import Morew.Elab.Affine
public meta import Morew.Elab.RealOrder

/-! Certificate construction, evidence, and matching support for DCP checking. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

namespace Check

/-- Read a concrete curvature from its checked expression. -/
meta def readCurvature (value : Expr) : MetaM (Option Curvature) := do
  let value ← whnf value
  if value.isConstOf ``Curvature.constant then return some .constant
  if value.isConstOf ``Curvature.affine then return some .affine
  if value.isConstOf ``Curvature.convex then return some .convex
  if value.isConstOf ``Curvature.concave then return some .concave
  return none

/-- Construct an available weakening between two curvatures. -/
meta def weakening? (source target : Curvature) : MetaM (Option Expr) := do
  if source == target then return some (← mkAppM ``Morew.DCP.Curvature.WeakensTo.refl
    #[curvatureExpr source])
  match source, target with
  | .constant, .affine => return some (mkConst ``Morew.DCP.Curvature.WeakensTo.constantAffine)
  | .affine, .convex => return some (mkConst ``Morew.DCP.Curvature.WeakensTo.affineConvex)
  | .affine, .concave => return some (mkConst ``Morew.DCP.Curvature.WeakensTo.affineConcave)
  | .constant, .convex | .constant, .concave =>
    let tail := if target == .convex then ``Morew.DCP.Curvature.WeakensTo.affineConvex
      else ``Morew.DCP.Curvature.WeakensTo.affineConcave
    return some (← mkAppM ``Morew.DCP.Curvature.WeakensTo.trans
      #[mkConst ``Morew.DCP.Curvature.WeakensTo.constantAffine, mkConst tail])
  | _, _ => return none

/-- Validate a complete certificate against its exact typed source and domain. -/
meta def finish (ctx : Context) (point body certificate : Expr)
    (required : Curvature) (operandCount? : Option Nat := none) : CheckM Expr := do
  let certificate ← instantiateMVars certificate
  let type ← whnf (← inferType certificate)
  unless type.isAppOf ``Morew.DCP.Derivation do reject body "invalid derivation type"
  let args := type.getAppArgs
  let source := args.back!
  if let some count := operandCount? then
    let expected ← Expr.reduceStructure (mkApp source point)
    unless (← Expr.operationPrefixMismatch? body expected count).isNone do
      reject body "unsupported operation instance"
  let some actual ← readCurvature args[args.size - 2]!
    | reject body "unresolved curvature"
  let some weakening ← weakening? actual required
    | reject body m!"the rule does not establish the requested curvature"
  let result ← if actual == required then pure certificate
    else mkAppM ``Morew.DCP.Derivation.weaken #[certificate, weakening]
  let source ← mkLambdaFVars #[point] body
  let expected ← mkAppM ``Morew.DCP.Derivation
    #[ctx.domain.domain, curvatureExpr required, source]
  unless ← isDefEq (← inferType result) expected do
    reject body "the derivation does not describe the original typed function on the supplied domain"
  let result ← instantiateMVars result
  unless ← Morew.Elab.Evidence.complete result do
    reject body "the derivation contains unresolved evidence"
  return result

-- Exposing one optional list cell must leave resources for other evidence.
private meta def exposeRangeList? (list : MetaM Expr) : MetaM (Option Expr) := do
  Core.checkSystem "DCP range list exposure"
  let context ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - context.initHeartbeats
  let heartbeats := if context.maxHeartbeats == 0 then 100_000
    else min 100_000 ((context.maxHeartbeats - elapsed) / 4)
  let depth := context.currRecDepth
  let depthAllowance := if context.maxRecDepth == 0 then 256
    else min 256 ((context.maxRecDepth - depth) / 2)
  if heartbeats == 0 || depthAllowance == 0 then return none
  let saved ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun context => { context with
        maxHeartbeats := elapsed + heartbeats, maxRecDepth := depth + depthAllowance }) do
      let list ← whnf (← list)
      Core.checkSystem "DCP range list exposure"
      return some list)
    fun exception => do
      saved.restore
      setEnv saved.core.env
      if exception.isMaxRecDepth then return none
      unless exception.isMaxHeartbeat do throw exception
      Core.checkSystem "DCP range list exposure"
      return none

/-- Derive pointwise range facts from registered atoms when ordinary evidence is insufficient. -/
private meta def rangeFacts (ctx : Context) (sources : Array Expr)
    (provePremise useFact : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  -- Pointwise range proofs may use parameters depending on the bound evaluation point.
  -- This fresh point is used only for matching, never for source reduction.
  let discover : CheckM (Option Expr) := withLocalDeclD `_rangePoint (mkConst ``Unit) fun point => do
    let mut pending := sources.toList.flatMap (·.getAppArgs.toList)
    let mut seen : ExprSet := {}
    while let expression :: rest := pending do
      pending := rest
      if seen.contains expression || expression.hasLooseBVars then continue
      seen := seen.insert expression
      tick ctx expression .evidence
      if expression.isLambda || expression.isForall then continue
      let type ← inferType expression
      if (← isProp type) || (← isType expression) || (← isClass? type).isSome then continue
      for entry in ← Registry.candidateEntries expression (cacheReductions := true) do
        unless entry.mayHaveRanges do continue
        tick ctx expression .atom
        let candidate : CheckM (Option Expr) := do
          let .ok app ← liftM (m := MetaM) <|
              Match.declaration entry.declaration point expression provePremise
                ctx.session.config.maxSearchSteps (chargeCoordinates := fun n => charge ctx.session .atom n)
            | return none
          let some first ← exposeRangeList? (mkProjection app.atom `ranges) | return none
          let mut ranges := first
          unless ranges.isAppOf ``List.cons do return none
          let membershipGoal ← mkAppM ``Set.Mem #[app.domain, app.argument]
          let some membership ← provePremise membershipGoal | return none
          repeat
            unless ranges.isAppOf ``List.cons do break
            tick ctx expression .evidence
            let args := ranges.getAppArgs
            let sound ← mkProjection args[1]! `sound
            let fact := mkAppN sound #[app.argument, membership]
            if let some proof ← useFact fact then return some proof
            let some tail ← exposeRangeList? (pure args[2]!) | break
            ranges := tail
          return none
        let result ← liftM (m := MetaM) <| State.withIsolatedMVars do
          let .ok (some proof) ← candidate.runCatching expression | return .error ()
          return .ok proof
        if let .ok proof := result then return some proof
      match expression with
      | .app .. => pending := expression.getAppArgs.toList ++ expression.getAppFn :: pending
      | .proj _ _ value | .mdata _ value => pending := value :: pending
      | _ => pure ()
    return none
  match ← discover.run with
  | .ok proof => return proof
  | .error error => throwError error.reason

-- Leave time for arithmetic on checked ranges when direct matching tries unrelated terms.
private meta def directRange? (action : MetaM (Option Expr)) : MetaM (Option Expr) := do
  let context ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - context.initHeartbeats
  let allowance := (context.maxHeartbeats - elapsed) / 32
  if allowance == 0 then return none
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun context => { context with maxHeartbeats := elapsed + allowance }) action)
    fun exception => do
      if exception.isMaxRecDepth then return none
      unless exception.isMaxHeartbeat do throw exception
      Core.checkMaxHeartbeats "DCP direct range evidence"
      return none

/-- Search for evidence while preserving shared budget diagnostics. -/
meta def proveEvidence (ctx : Context) (goal : Expr) (facts : Array Expr := #[])
    (ranges : OutputRanges := none) : MetaM (Except Evidence.Failure Expr) := do
  let denials := (← denialMarker ctx.session)
  let discover := fun sources prove use => do
    if let some proof ← ranges.prove use then return some proof
    rangeFacts ctx sources prove use
  let direct := fun goal prove use =>
    if ranges.isSome then
      directRange? do
        if let some proof ← rangeFacts ctx #[goal] prove use then return some proof
        ranges.prove use
    else rangeFacts ctx #[goal] prove use
  let result ← Evidence.proveWithBudget goal (charge ctx.session .evidence) facts
    ctx.session.evidence.prove? direct (some discover)
    (remaining? := some ctx.session.remaining) (checkedRanges := ranges.map (·.useRelevant))
  match result with
  | .ok proof => return .ok proof
  | .error failure =>
    return .error (if (← denialMarker ctx.session) > denials then .steps else failure)

/-- Search for evidence, leaving ordinary failures unreported. -/
meta def proveEvidence? (ctx : Context) (goal : Expr) : MetaM (Option Expr) :=
  return (← proveEvidence ctx goal).toOption

-- Leave most of the caller's allowance for ordinary evidence search.
private meta def exactRange? (goal : Expr) (ranges : OutputRanges) : MetaM (Option Expr) := do
  let context ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - context.initHeartbeats
  let allowance := if context.maxHeartbeats == 0 then 500_000
    else min 500_000 ((context.maxHeartbeats - elapsed) / 8)
  if allowance == 0 then return none
  let result ← State.withIsolatedMVars <| tryCatchRuntimeEx
    (withTheReader Core.Context (fun context => { context with maxHeartbeats := elapsed + allowance }) do
      let some proof ← ranges.first? | return .error ()
      unless ← isDefEq (← inferType proof) goal do return .error ()
      let proof ← instantiateMVars proof
      unless ← Morew.Elab.Evidence.complete proof do return .error ()
      checkWithKernel proof
      return .ok proof)
    fun exception => do
      if exception.isMaxRecDepth then return .error ()
      unless exception.isMaxHeartbeat do throw exception
      Core.checkMaxHeartbeats "DCP exact range evidence"
      return .error ()
  return result.toOption

private def domainEvidenceTag : Name := `morew.dcp.domainEvidence
private def constantInputPremiseTag : Name := `morew.dcp.constantInputPremise

/-- Record that a missing premise arose before an incompatible atom's input was
shown to be constant. -/
meta def markConstantInputPremise (error : Expr.Error) : Expr.Error :=
  if Match.isMissingPremise error.reason then
    { error with reason := .tagged constantInputPremiseTag error.reason }
  else error

/-- Prefer domain obligations and premises of curvature-compatible atoms across
recognition alternatives. -/
meta def preferEvidenceFailure (preferred other : Expr.Error) : Expr.Error :=
  let priority (error : Expr.Error) : Nat :=
    if error.reason.hasTag (· == domainEvidenceTag) then 3
    else if error.reason.hasTag (· == constantInputPremiseTag) then 1
    else if Match.isMissingPremise error.reason then 2
    else 0
  if priority other > priority preferred then other else preferred

private meta def mapsTo (ctx : Context) (source argument target : Expr)
    (ranges : OutputRanges := none) : CheckM Expr := do
  if target.isAppOf ``Set.univ then
    return ← mkAppM ``Set.mapsTo_univ #[source, ctx.domain.domain]
  if let .lam _ _ (.bvar 0) _ := source then
    if target == ctx.domain.domain then
      return ← mkAppM ``Set.mapsTo_id #[target]
  let goal ← mkAppM ``Set.MapsTo #[source, ctx.domain.domain, target]
  -- Try one certified range directly before analyzing the argument's arithmetic.
  -- Charge only on success so unrelated ranges leave the ordinary search budget available.
  if ranges.isSome && (← ctx.session.remaining) > 0 then
    if let some proof ← exactRange? goal ranges then
      tick ctx argument .evidence
      return proof
  match ← proveEvidence ctx goal (ranges := ranges) with
  | .ok proof => return proof
  | .error failure =>
    let reason := match failure with
      | .unavailable => m!"missing domain evidence: {goal}"
      | failure => m!"{ctx.session.evidenceFailure failure} while proving {goal}"
    reject argument (.tagged domainEvidenceTag reason)

-- A different composition rule can bring new input ranges. Repeating the same
-- goal without any such ranges cannot help within this fixed domain and scope.
/-- Share a fixed atom-domain obligation across composition alternatives. -/
meta def inputRange (ctx : Context) (source : Expr) (app : Match.Application) :
    MetaM (OutputRanges → CheckM Expr) := do
  let failure ← IO.mkRef (none : Option Expr.Error)
  return fun ranges => do
    if let some error ← failure.get then
      unless ← ranges.mayHaveFact do throwThe Expr.Error error
    let result ← liftM (m := MetaM) ((mapsTo ctx source app.argument app.domain ranges).run)
    if let .error error := result then
      unless ← ranges.mayHaveFact do failure.set (some error)
    ExceptT.mk (pure result)

/-- Install source finite-index evidence while closing generated lets. -/
meta def withInstances (name : Name) (instances : List Expr)
    (action : CheckM Expr) : CheckM Expr := do
  match instances with
  | [] => action
  | inst :: rest =>
    mapLetDeclZeta name (← inferType inst) inst fun _ =>
      withInstances name rest action

/-- Internal choice between direct affine recognition and charged helper expansion. -/
meta inductive AffineMode where
  /-- Recognize the source without unfolding helpers. -/
  | direct
  /-- Allow helper unfolding at the inherited lexical depth. -/
  | expanding (depth : Nat)

/-- Run affine recognition with the selected helper-expansion policy. -/
meta def affine (ctx : Context) (source : Expr) (mode : AffineMode) :
    MetaM (Except Expr.Error Expr) :=
  (withInstances `_dcpFinite ctx.finiteInstances do
    let reductionPolicy := fun (reduction : Reduction) => ({
      reduce := fun point expression preserve => reduction.reduce point expression preserve
      substituteLet := fun _ => reduction.substituteLet } : Affine.SourceReduction)
    let policy : Affine.ReductionPolicy := {
      toSourceReduction := reductionPolicy ctx.reduction
      finiteInstances := Expr.sourceFiniteInstancesSyntax }
    let policy := match mode with
      | .direct => { policy with diagnoseOperands := false }
      | .expanding depth => { policy with
          expansionDepth := depth
          unfoldScoped? := some fun _ expression depth => do
            match ← ctx.reduction.unfoldStep? expression depth with
            | .ok (some step) =>
              return some (step.expression, reductionPolicy { ctx.reduction with helper? := some step.helper })
            | .ok none => return none
            | .error error => throwError error.reason
          prepare? := some fun point expression depth => do
            return (← Affine.Expansion.prepareWithSession expression
              (fun expression preserve => ctx.reduction.reduce point expression preserve)
              ctx.reduction.config ctx.reduction.session depth ctx.reduction.helper?).expression }
    let result ← liftM (m := MetaM) <|
      Affine.reifyAffineWith source policy { nonzeroEvidence? := some (proveEvidence? ctx) }
    match result with
    | .error error => throwThe Expr.Error error
    | .ok certificate =>
      return ← mkAppM ``Morew.Affine.Certified.mk #[certificate.map, certificate.pointwiseEquality]).run

-- Open optional atom ranges only when a parent needs evidence. Stop as soon as
-- a range closes the parent's obligation.
/-- Expose checked atom ranges lazily to enclosing compositions. -/
meta def outputRanges (ctx : Context) (source : Expr) (app : Match.Application)
    (range : Expr) : MetaM OutputRanges := do
  -- The atom and source are complete in this producer's scope. These views add
  -- no environment declarations, and `OutputRanges.bind` restores the scope.
  let isStable (expression : Expr) := !expression.hasMVar && !expression.hasLooseBVars
  let listCache ← IO.mkRef (none : Option Expr)
  let entries : MetaM (Option Expr) := do
    if let some list ← listCache.get then return some list
    let some list ← exposeRangeList? (mkProjection app.atom `ranges) | return none
    -- Check the exposed cell without inspecting the deferred tail for placeholders.
    let head? := if list.isAppOf ``List.cons then list.getAppArgs[1]?
      else if list.isAppOf ``List.nil then some list else none
    if isStable list && head?.any (!·.hasSorry) then
      listCache.set (some list)
    return some list
  let firstCell : MetaM (Option Expr) := do
    let some list ← entries | return none
    return if list.isAppOf ``List.cons then some list else none
  let functionCache ← IO.mkRef (none : Option Expr)
  let composed : MetaM Expr := do
    if let some function ← functionCache.get then return function
    let .forallE _ pointType _ _ ← whnf (← inferType source)
      | throwError "expected a function when composing a DCP range"
    let function ← withLocalDeclD `point pointType fun point =>
      mkLambdaFVars #[point] (app.function.beta #[source.beta #[point]])
    if isStable function && !function.hasSorry then functionCache.set (some function)
    return function
  let proveRange (function fact : Expr) : MetaM Expr := do
    let sound ← mkProjection fact `sound
    let target ← mkProjection fact `target
    let proof ← mkAppOptM ``Set.MapsTo.comp
      #[none, none, none, some ctx.domain.domain, some app.domain, some target,
        some source, some app.function, some sound, some range]
    -- Keep the application visible to comparison search and linear arithmetic.
    let type ← mkAppM ``Set.MapsTo #[function, ctx.domain.domain, target]
    mkAppOptM ``id #[some type, some proof]
  let visit := fun function initial proceed use => do
    let mut list : Expr := initial
    while list.isAppOf ``List.cons do
      unless ← charge ctx.session .evidence do return none
      let args := list.getAppArgs
      if let some result ← use (← proveRange function args[1]!) then return some result
      unless ← proceed do return none
      let some tail ← exposeRangeList? (pure args[2]!) | return none
      list := tail
    return none
  return some {
    mayHaveFact := do
      return !(← entries).any (·.isAppOf ``List.nil)
    first? := do
      let some list ← firstCell | return none
      return some (← proveRange (← composed) list.getAppArgs[1]!)
    use := fun use => do
      let some initial ← firstCell | return none
      visit (← composed) initial (pure true) use
    useRelevant := fun proceed specialize use => do
      if (← listCache.get).any (·.isAppOf ``List.nil) || !(← proceed) then return none
      let function ← composed
      let specializations ← specialize function
      unless !specializations.isEmpty && (← proceed) do return none
      let some initial ← firstCell | return none
      visit function initial proceed (use specializations) }

/-- Read the monotonicity relation and its proof from a matched atom. -/
meta def relation? (app : Match.Application) : MetaM (Option (Expr × Expr)) := do
  let evidence ← mkProjection app.atom `monotonicity
  let relation ← whnf (← mkProjection evidence `relation)
  let proof ← mkProjection evidence `sound
  if relation.isMVar then return none
  return some (relation, proof)

/-- Recognize a canonical scalar monotonicity direction. -/
meta def scalarDirection? (relation : Expr) : MetaM (Option Bool) := do
  let increasing : Q(ℝ → ℝ → Prop) := q(fun x y : ℝ => x ≤ y)
  let decreasing : Q(ℝ → ℝ → Prop) := q(fun x y : ℝ => y ≤ x)
  if ← isDefEq relation increasing then return some true
  if ← isDefEq relation decreasing then return some false
  return none

/-- Recognize complete coordinate monotonicity directions. -/
meta def argsDirections? (relation index : Expr) : MetaM (Option Expr) := do
  let directionsType ← mkArrow index (mkConst ``Morew.DCP.Monotonicity)
  let directions ← mkFreshExprMVar directionsType
  let vector ← mkArrow index (mkConst ``Real)
  let expected ← withLocalDeclD `a vector fun a => withLocalDeclD `b vector fun b => do
    let comparison ← withLocalDeclD `i index fun i => do
      mkForallFVars #[i] (← mkAppM ``Morew.DCP.Monotonicity.ArgumentOrder
        #[mkApp directions i, mkApp a i, mkApp b i])
    mkLambdaFVars #[a, b] comparison
  unless ← isDefEq relation expected do return none
  let directions ← instantiateMVars directions
  unless ← Morew.Elab.Evidence.complete directions do return none
  return some directions

/-- A matched atom and the auxiliary environment required by its evidence. -/
meta structure MatchedAtom where
  /-- Complete matched atom application. -/
  application : Match.Application
  /-- Environment retained only if composition succeeds. -/
  environment : Environment

-- A matched application's premises are independent of the composition rule.
-- Its auxiliary declarations follow it and are retained only on a successful branch.
/-- Match an atom while retaining its auxiliary environment transactionally. -/
meta def matchAtom (ctx : Context) (point body : Expr) (selection : AtomSelection) :
    CheckM (Except Expr.Error MatchedAtom) :=
  attempt ctx body do
    let environment ← getEnv
    try
      let proofProvider := fun goal => do
        if ← Expr.depends point goal then return none
        let some proof ← proveEvidence? ctx goal | return none
        if ← Expr.depends point proof then return none
        return some proof
      let reduce := fun expression => ctx.reduction.reduce point expression false
      let limit := ctx.session.config.maxSearchSteps
      let chargeCoordinates := fun n => charge ctx.session .atom n
      let matched ← liftM (m := MetaM) <| match selection with
        | .declaration name => Match.declaration name point body proofProvider limit reduce chargeCoordinates
        | .certificate atom => Match.certificate atom point body proofProvider limit reduce chargeCoordinates
      match matched with
      | .ok application => return { application, environment := ← getEnv }
      | .error error => throwThe Expr.Error error
    finally
      setEnv environment

end Check

end Morew.Elab.DCP
