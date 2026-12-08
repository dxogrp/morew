/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Rules
public meta import Morew.Elab.DCP.Check.Context
public meta import Morew.Elab.DCP.Match
public meta import Morew.Elab.DCP.Atoms
public meta import Morew.Elab.DCP.Evidence
public meta import Morew.Elab.Affine
public meta import Morew.Elab.Finite
public meta import Morew.Elab.DCP.Reduction
public meta import Morew.Elab.RealOrder

/-! Proof-producing DCP expression analysis on a supplied convex domain. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

/-- Explicit selection applies at the root; arguments are checked automatically. -/
meta inductive AtomSelection where
  /-- Instantiate the named atom, whether registered or not. -/
  | declaration (name : Name)
  /-- Use a complete, fully applied atom expression. -/
  | certificate (atom : Expr)

private meta inductive SearchPhase where
  | expression | atom | evidence | constraint

private meta structure SearchSteps where
  expression : Nat := 0
  atom : Nat := 0
  evidence : Nat := 0
  constraint : Nat := 0

private meta def SearchSteps.total (steps : SearchSteps) : Nat :=
  steps.expression + steps.atom + steps.evidence + steps.constraint

private meta def SearchSteps.charge (steps : SearchSteps) (count : Nat) : SearchPhase → SearchSteps
  | .expression => { steps with expression := steps.expression + count }
  | .atom => { steps with atom := steps.atom + count }
  | .evidence => { steps with evidence := steps.evidence + count }
  | .constraint => { steps with constraint := steps.constraint + count }

private meta structure Session where
  steps : SearchSteps := {}
  denials : Nat := 0
  deferredConstants : Nat := 0
  active : Array (Expr × Curvature) := #[]

initialize registerTraceClass `morew.dcp.search

/-- Resource accounting shared by expression, constraint, and domain analysis. -/
meta structure AnalysisSession where
  /-- Limits for this analysis. -/
  config : Config
  /-- The caller's checked evidence provider. -/
  evidence : EvidenceProvider
  private state : IO.Ref Session
  private reduction : Reduction
  private finiteInventory : DomainFiniteInventory

/-- Start an analysis whose failed alternatives retain their consumed resources. -/
meta def AnalysisSession.create (config? : Option Config := none)
    (evidence : EvidenceProvider := {}) : MetaM AnalysisSession := do
  let config := config?.getD (Config.ofOptions (← getOptions))
  return {
    config, evidence
    state := ← IO.mkRef {}
    reduction := ← Reduction.create config.expansion
    finiteInventory := ← DomainFiniteInventory.create }

/-- Read the finite-index evidence used by a domain in this analysis. -/
meta def AnalysisSession.finiteInstances (session : AnalysisSession) (domain : Expr) :
    MetaM (Array Expr) :=
  session.finiteInventory.finiteInstances domain

/-- Form a canonical domain intersection while sharing its finite-index inventory. -/
meta def AnalysisSession.intersectDomain (session : AnalysisSession) (left right : Expr) :
    MetaM Expr :=
  session.finiteInventory.intersect left right

/-- The remaining shared search steps for this analysis. -/
meta def AnalysisSession.remaining (session : AnalysisSession) : MetaM Nat :=
  return session.config.maxSearchSteps - (← session.state.get).steps.total

private meta def AnalysisSession.charge (session : AnalysisSession) (phase : SearchPhase)
    (count : Nat := 1) : MetaM Bool := do
  let state ← session.state.get
  if state.steps.total + count > session.config.maxSearchSteps then
    session.state.set { state with denials := state.denials + 1 }
    return false
  session.state.set { state with steps := state.steps.charge count phase }
  return true

/-- Charge one constraint search step, returning false when the shared limit is exhausted. -/
meta def AnalysisSession.spend (session : AnalysisSession) : MetaM Bool :=
  session.charge .constraint

/-- Report search-budget exhaustion without consuming another step. -/
meta def AnalysisSession.exhausted (session : AnalysisSession) : MetaM Bool := do
  return (← session.remaining) == 0

/-- Trace the combined search cost, including failed alternatives. -/
meta def AnalysisSession.traceSearch (session : AnalysisSession) : MetaM Unit := do
  if ← isTracingEnabledFor `morew.dcp.search then
    let state ← session.state.get
    let steps := state.steps
    let expansion ← session.reduction.session.get
    trace[morew.dcp.search]
      "{steps.total}/{session.config.maxSearchSteps} steps \
      (expression {steps.expression}, atom {steps.atom}, evidence {steps.evidence}, \
      constraint {steps.constraint}), {state.denials} denied; \
      {expansion.steps} helper unfoldings, {expansion.nodes} expansion nodes"

/-- Render the reason evidence search stopped, preserving resource diagnostics. -/
meta def AnalysisSession.evidenceFailure (session : AnalysisSession) :
    Evidence.Failure → MessageData
  | .unavailable => m!"no applicable evidence"
  | .steps => m!"exhausted morew.dcp.maxSearchSteps (limit {session.config.maxSearchSteps})"
  | .depth => m!"exhausted the DCP evidence recursion limit"
  | .heartbeats => m!"exhausted the local DCP evidence heartbeat limit"

/-- Reduce source structure through this analysis's shared expansion accounting. -/
meta def AnalysisSession.reduce (session : AnalysisSession) (point expression : Expr)
    (preserveLets : Bool := true) : MetaM Expr :=
  session.reduction.reduce point expression preserveLets

private meta structure RangeProducer where
  mayHaveFact : MetaM Bool
  use : (Expr → MetaM (Option Expr)) → MetaM (Option Expr)

private meta abbrev OutputRanges := Option RangeProducer

private meta def OutputRanges.join : OutputRanges → OutputRanges → OutputRanges
  | none, right => right
  | left, none => left
  | some left, some right => some {
    mayHaveFact := do if ← left.mayHaveFact then pure true else right.mayHaveFact
    use := fun use => do
      if let some proof ← left.use use then return some proof
      right.use use }

private meta def OutputRanges.mayHaveFact : OutputRanges → MetaM Bool
  | none => pure false
  | some provide => provide.mayHaveFact

private meta def OutputRanges.prove (ranges : OutputRanges) (use : Expr → MetaM (Option Expr)) :
    MetaM (Option Expr) :=
  match ranges with
  | none => pure none
  | some provide => provide.use use

-- Generate a bound range inside its original scope, then give the caller the
-- closed proof in its own local context, which may contain additional hypotheses.
private meta def OutputRanges.bind (ranges : OutputRanges) (close : Expr → MetaM Expr) :
    MetaM OutputRanges := do
  let some provide := ranges | return none
  let context ← getLCtx
  let instances ← getLocalInstances
  return some {
    mayHaveFact := withLCtx context instances provide.mayHaveFact
    use := fun use => do
      let caller ← getLCtx
      let callerInstances ← getLocalInstances
      withLCtx context instances <| provide.use fun proof => do
        let proof ← close proof
        withLCtx caller callerInstances (use proof) }

private meta structure Result where
  derivation : Expr
  ranges : OutputRanges := none
  /-- A constant or successful non-expanding affine probe; used only to schedule later probes. -/
  directlyAffine : Bool := false

private meta structure CachedDerivation where
  curvature : Curvature
  allowConstantInputs : Bool
  result : Result

private meta structure Context where
  domain : DomainContext
  session : AnalysisSession
  reduction : Reduction
  memo : IO.Ref (PersistentExprMap (List CachedDerivation))
  finiteInstances : List Expr := []
  allowConstantInputs : Bool := true
  /-- An ancestor already probed this additive suffix for affineness. -/
  skipCompoundAffine : Bool := false

private meta def Context.enterBinder (ctx : Context) : MetaM Context :=
  return { ctx with memo := ← IO.mkRef {}, skipCompoundAffine := false }

private meta abbrev CheckM := ExceptT Expr.Error MetaM

private meta def reject (expression : Expr) (reason : MessageData) : CheckM α := do
  throwThe Expr.Error { expression, reason := (← addMessageContext
    m!"cannot certify DCP expression {expression}: {reason}") }

private meta def tick (ctx : Context) (expression : Expr)
    (phase : SearchPhase := .expression) : CheckM Unit := do
  unless ← ctx.session.charge phase do
    reject expression m!"exhausted morew.dcp.maxSearchSteps (limit {ctx.session.config.maxSearchSteps})"

private meta def Context.deferConstantInputs (ctx : Context) : MetaM Unit :=
  ctx.session.state.modify fun state => { state with deferredConstants := state.deferredConstants + 1 }

private meta def Context.constantMarker (ctx : Context) : MetaM Nat :=
  return (← ctx.session.state.get).deferredConstants

private meta def CheckM.runCatching (action : CheckM α) (expression : Expr) :
    MetaM (Except Expr.Error α) := do
  try action.run
  catch error =>
    if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
    return .error { expression, reason := (← addMessageContext error.toMessageData) }

private meta def attempt (ctx : Context) (expression : Expr) (action : CheckM α) :
    CheckM (Except Expr.Error α) := do
  let saved ← ctx.memo.get
  let result ← liftM (m := MetaM) <| State.withIsolatedMVars (action.runCatching expression)
  if let .error _ := result then ctx.memo.set saved
  return result

private meta def readCurvature (value : Expr) : MetaM (Option Curvature) := do
  let value ← whnf value
  if value.isConstOf ``Curvature.constant then return some .constant
  if value.isConstOf ``Curvature.affine then return some .affine
  if value.isConstOf ``Curvature.convex then return some .convex
  if value.isConstOf ``Curvature.concave then return some .concave
  return none

private meta def weakening? (source target : Curvature) : MetaM (Option Expr) := do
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

private meta def finish (ctx : Context) (point body certificate : Expr)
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
      for entry in ← Registry.candidateEntries expression do
        unless entry.mayHaveRanges do continue
        tick ctx expression .atom
        let candidate : CheckM (Option Expr) := do
          let .ok app ← liftM (m := MetaM) <|
              Match.declaration entry.declaration point expression provePremise
                ctx.session.config.maxSearchSteps (chargeCoordinates := fun n => ctx.session.charge .atom n)
            | return none
          let mut ranges ← whnf (← mkProjection app.atom `ranges)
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
            ranges ← whnf args[2]!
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

private meta def proveEvidence (ctx : Context) (goal : Expr) (facts : Array Expr := #[])
    (ranges : OutputRanges := none) : MetaM (Except Evidence.Failure Expr) := do
  let denials := (← ctx.session.state.get).denials
  let discover := fun sources prove use => do
    if let some proof ← ranges.prove use then return some proof
    rangeFacts ctx sources prove use
  let result ← Evidence.proveWithBudget goal (ctx.session.charge .evidence) facts
    ctx.session.evidence.prove? (fun goal => discover #[goal]) (some discover)
    (remaining? := some ctx.session.remaining)
  match result with
  | .ok proof => return .ok proof
  | .error failure =>
    return .error (if (← ctx.session.state.get).denials > denials then .steps else failure)

private meta def proveEvidence? (ctx : Context) (goal : Expr) : MetaM (Option Expr) :=
  return (← proveEvidence ctx goal).toOption

private meta def mapsTo (ctx : Context) (source argument target : Expr)
    (ranges : OutputRanges := none) : CheckM Expr := do
  if target.isAppOf ``Set.univ then
    return ← mkAppM ``Set.mapsTo_univ #[source, ctx.domain.domain]
  if let .lam _ _ (.bvar 0) _ := source then
    if target == ctx.domain.domain then
      return ← mkAppM ``Set.mapsTo_id #[target]
  let goal ← mkAppM ``Set.MapsTo #[source, ctx.domain.domain, target]
  match ← proveEvidence ctx goal (ranges := ranges) with
  | .ok proof => return proof
  | .error .unavailable => reject argument m!"missing domain evidence: {goal}"
  | .error failure => reject argument m!"{ctx.session.evidenceFailure failure} while proving {goal}"

-- A different composition rule can bring new input ranges. Repeating the same
-- goal without any such ranges cannot help within this fixed domain and scope.
private meta def inputRange (ctx : Context) (source : Expr) (app : Match.Application) :
    MetaM (OutputRanges → CheckM Expr) := do
  let failure ← IO.mkRef (none : Option Expr.Error)
  return fun ranges => do
    if let some error ← failure.get then
      unless ← ranges.mayHaveFact do throwThe Expr.Error error
    let result ← liftM (m := MetaM) ((mapsTo ctx source app.argument app.domain ranges).run)
    if let .error error := result then
      unless ← ranges.mayHaveFact do failure.set (some error)
    ExceptT.mk (pure result)

private meta def withInstances (name : Name) (instances : List Expr)
    (action : CheckM Expr) : CheckM Expr := do
  match instances with
  | [] => action
  | inst :: rest =>
    mapLetDeclZeta name (← inferType inst) inst fun _ =>
      withInstances name rest action

private meta inductive AffineMode where
  | direct
  | expanding (depth : Nat)

private meta def affine (ctx : Context) (source : Expr) (mode : AffineMode) :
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
private meta def outputRanges (ctx : Context) (source : Expr) (app : Match.Application)
    (range : Expr) : MetaM OutputRanges := do
  let empty ← IO.mkRef false
  return some {
    mayHaveFact := do
      if ← empty.get then return false
      let list ← whnf (← mkProjection app.atom `ranges)
      if list.isAppOf ``List.nil then
        empty.set true
        return false
      return true
    use := fun use => do
      if ← empty.get then return none
      let mut list ← whnf (← mkProjection app.atom `ranges)
      if list.isAppOf ``List.nil then
        empty.set true
        return none
      while list.isAppOf ``List.cons do
        unless ← ctx.session.charge .evidence do return none
        let args := list.getAppArgs
        let fact := args[1]!
        let sound ← mkProjection fact `sound
        let target ← mkProjection fact `target
        let proof ← mkAppOptM ``Set.MapsTo.comp
          #[none, none, none, some ctx.domain.domain, some app.domain, some target,
            some source, some app.function, some sound, some range]
        if let some result ← use proof then return some result
        list ← whnf args[2]!
      return none }

private meta def relation? (app : Match.Application) : MetaM (Option (Expr × Expr)) := do
  let evidence ← mkProjection app.atom `monotonicity
  let relation ← whnf (← mkProjection evidence `relation)
  let proof ← mkProjection evidence `sound
  if relation.isMVar then return none
  return some (relation, proof)

private meta def scalarDirection? (relation : Expr) : MetaM (Option Bool) := do
  let increasing : Q(ℝ → ℝ → Prop) := q(fun x y : ℝ => x ≤ y)
  let decreasing : Q(ℝ → ℝ → Prop) := q(fun x y : ℝ => y ≤ x)
  if ← isDefEq relation increasing then return some true
  if ← isDefEq relation decreasing then return some false
  return none

private meta def argsDirections? (relation index : Expr) : MetaM (Option Expr) := do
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

private meta structure MatchedAtom where
  application : Match.Application
  environment : Environment

private meta structure DeferredAtom where
  entry : Registry.Entry
  matched? : Option MatchedAtom := none

-- A matched application's premises are independent of the composition rule.
-- Its auxiliary declarations follow it and are retained only on a successful branch.
private meta def matchAtom (ctx : Context) (point body : Expr) (selection : AtomSelection) :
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
      let chargeCoordinates := fun n => ctx.session.charge .atom n
      let matched ← liftM (m := MetaM) <| match selection with
        | .declaration name => Match.declaration name point body proofProvider limit reduce chargeCoordinates
        | .certificate atom => Match.certificate atom point body proofProvider limit reduce chargeCoordinates
      match matched with
      | .ok application => return { application, environment := ← getEnv }
      | .error error => throwThe Expr.Error error
    finally
      setEnv environment

private meta partial def reify (ctx : Context) (point original : Expr) (required : Curvature)
    (depth : Nat := 0) (selection? : Option AtomSelection := none) : CheckM Result := do
  tick ctx original
  -- Keep expansion costs per occurrence, including the substitutions of a helper body.
  if selection?.isSome || ctx.reduction.helper?.isSome then
    return ← analyze ctx point original required depth selection?
  let previous := ((← ctx.memo.get).find? original).getD []
  if let some cached := previous.find? fun entry =>
      entry.curvature == required && (!entry.allowConstantInputs || ctx.allowConstantInputs) then
    return cached.result
  let before ← ctx.reduction.session.get
  let result ← analyze ctx point original required depth selection?
  let after ← ctx.reduction.session.get
  if before.steps == after.steps && before.nodes == after.nodes then
    ctx.memo.modify fun memo => memo.insert original
      (⟨required, ctx.allowConstantInputs, result⟩ :: (memo.find? original).getD [])
  return result
where
  analyze (ctx : Context) (point original : Expr) (required : Curvature)
      (depth : Nat) (selection? : Option AtomSelection) : CheckM Result := do
    let state ← ctx.session.state.get
    if state.active.any (fun (e, c) => e == original && c == required) then
      reject original "cyclic atom composition"
    ctx.session.state.modify fun state => { state with active := state.active.push (original, required) }
    try
      let body ← ctx.reduction.reduce point original
      if let .letE name type value rest _ := body then
        -- A decision-dependent alias must stay inside the function's point binder.
        if (← Expr.depends point type) || (← Expr.depends point value) then
          let body ← ctx.reduction.substituteLet type value rest
          return ← reify ctx point body required depth selection?
        -- Certificate types can depend on source bindings, including nondependent `have` lets.
        return ← withLetDecl name type value fun binding => do
          let result ← reify (← ctx.enterBinder) point (rest.instantiate1 binding) required depth selection?
          let close := fun expression =>
            mkLetFVars #[binding] expression (generalizeNondepLet := false)
          return {
            derivation := ← close result.derivation
            ranges := ← result.ranges.bind close }
      let expand (selection? : Option AtomSelection) : CheckM (Option Result) := do
        let some step ← ExceptT.mk (ctx.reduction.unfoldStep? body depth) | return none
        let expanded := step.expression
        let instances ← Expr.sourceFiniteInstancesSyntax expanded
        let instances ← instances.filterM fun inst => do
          return !(← Expr.depends point inst)
        let expandedCtx := { ctx with
          skipCompoundAffine := false
          reduction := { ctx.reduction with helper? := some step.helper }
          finiteInstances := (ctx.finiteInstances ++ instances.toList).eraseDups }
        let result ← reify expandedCtx point expanded required (depth + 1) selection?
        return some { result with
          derivation := ← finish ctx point original result.derivation required
          directlyAffine := false }
      -- Recursive affine probes must not spend helper resources on speculative constancy.
      let phases := if ctx.allowConstantInputs then #[false, true] else #[false]
      let mut failure? : Option Expr.Error := none
      if let some selection := selection? then
        match ← matchAtom ctx point body selection with
        | .error error => failure? := some error
        | .ok matched =>
          let marker ← ctx.constantMarker
          for allowConstantInputs in phases do
            if allowConstantInputs && (← ctx.constantMarker) == marker then break
            let candidate ← attempt ctx body do
              setEnv matched.environment
              compose { ctx with allowConstantInputs } point body required depth matched.application
            match candidate with
            | .ok result => return result
            | .error error => failure? := some error
        -- Field selection retains the explicitly chosen atom through charged container unfolding.
        let head := body.getAppFn
        if head.isConstOf ``Morew.Problem.objective || head.isConstOf ``Morew.Problem.feasible ||
            (match head with | .proj ``Morew.Problem .. => true | _ => false) then
          if let some result ← expand selection? then return result
        if let some error := failure? then throwThe Expr.Error error
        reject body "the selected atom does not establish the requested curvature"
      -- Independent expressions are constant without any atom or domain premise.
      if !(← Expr.depends point body) then
        let certificate ← mkAppM ``Morew.DCP.Derivation.const #[ctx.domain.convexity, body]
        return { derivation := ← finish ctx point body certificate required, directlyAffine := true }
      let candidates ← Registry.candidateEntries body
      let mut pending : Array DeferredAtom := candidates.map fun entry => { entry }
      let mut retryNative := true
      for allowConstantInputs in phases do
        if pending.isEmpty && !retryNative then break
        let phaseCtx := { ctx with allowConstantInputs }
        let mut phaseFailure? : Option Expr.Error := none
        let mut deferred : Array DeferredAtom := #[]
        for { entry, matched? } in pending do
          unless allowConstantInputs do
            if let some curvature := entry.curvature? then
              if (← weakening? curvature required).isNone then
                ctx.deferConstantInputs
                deferred := deferred.push { entry }
                continue
          let matched ← if let some matched := matched? then pure (.ok matched)
            else do
              tick ctx body .atom
              matchAtom ctx point body (.declaration entry.declaration)
          let marker ← ctx.constantMarker
          let candidate ← match matched with
            | .error error => pure (.error error)
            | .ok matched => attempt ctx body do
              setEnv matched.environment
              compose { phaseCtx with skipCompoundAffine := false }
                point body required depth matched.application
          match candidate with
          | .ok result => return result
          | .error error =>
            if phaseFailure?.isNone then phaseFailure? := some error
            if !allowConstantInputs && (← ctx.constantMarker) != marker then
              deferred := deferred.push { entry, matched? := matched.toOption }
        if retryNative then
          let marker ← ctx.constantMarker
          match ← attempt ctx body (arithmetic phaseCtx point body required depth) with
          | .ok result => return result
          | .error error =>
            if phaseFailure?.isNone then phaseFailure? := some error
          retryNative := (← ctx.constantMarker) != marker
        pending := deferred
        if phaseFailure?.isSome then failure? := phaseFailure?
      if let some result ← expand none then return result
      -- Nested helpers in native affine operations become available only after ordinary DCP rules.
      -- Earlier affine shortcuts remain non-expanding so failed nonlinear alternatives consume no helpers.
      if (← weakening? .affine required).isSome then
        tick ctx body
        let source ← mkLambdaFVars #[point] body
        match ← liftM (m := MetaM) (affine ctx source (.expanding depth)) with
        | .ok certificate =>
          let certificate ← mkAppM ``Morew.DCP.Derivation.ofAffine
            #[certificate, ctx.domain.convexity]
          return { derivation := ← finish ctx point original certificate required }
        | .error error =>
          failure? := some error
      if let some error := failure? then throwThe Expr.Error error
      reject body "no applicable registered atom or arithmetic rule"
    finally
      ctx.session.state.modify fun state => { state with active := state.active.pop }

  compose (ctx : Context) (point body : Expr) (required : Curvature) (depth : Nat)
      (app : Match.Application) : CheckM Result := do
    let source ← mkLambdaFVars #[point] app.argument
    let domainProof ← inputRange ctx source app
    let composeArguments (constantInputs : Bool) : CheckM Result := do
      let inputCurvature := if constantInputs then Curvature.constant else .affine
      let (certificate, ranges, range) ← if ← isDefEq app.inputType (mkConst ``Real) then do
          let child ← reify ctx point app.argument inputCurvature depth
          let range ← domainProof child.ranges
          let certificate ← mkAppM (if constantInputs then
            ``Morew.DCP.Derivation.compConstantScalar else ``Morew.DCP.Derivation.compAffineScalar)
            #[app.atom, child.derivation, range]
          pure (certificate, child.ranges, range)
        else do
          let .forallE _ index scalar _ ← whnf app.inputType
            | reject app.argument "expected a scalar or family of real arguments"
          unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
            reject app.argument "expected a family of real arguments"
          let (family, ranges) ← argumentFamily ctx point app.argument index
            (fun _ => pure (curvatureExpr inputCurvature)) depth
          let range ← domainProof ranges
          let certificate ← mkAppM (if constantInputs then
            ``Morew.DCP.Derivation.compConstantArgs else ``Morew.DCP.Derivation.compAffineArgs)
            #[app.atom, ctx.domain.convexity, family, range]
          pure (certificate, ranges, range)
      return {
        derivation := ← finish ctx point body certificate required
        ranges := (← outputRanges ctx source app range).join ranges }
    -- Constant inputs can establish stronger curvature than the outer atom.
    -- Constant-input search follows ordinary composition, including explicit selection.
    unless (← weakening? app.curvature required).isSome do
      unless ctx.allowConstantInputs do
        ctx.deferConstantInputs
        reject body "the selected atom has incompatible curvature"
      return ← composeArguments (constantInputs := true)
    -- Constant outer atoms need only domain evidence; otherwise try exact affine inputs.
    let direct ← attempt ctx body do
      let (certificate, range) ← if app.curvature == .constant then
          let range ← domainProof none
          let certificate ← mkAppM ``Morew.DCP.Derivation.compConstantOuter
            #[app.atom, source, ctx.domain.convexity, range]
          pure (certificate, range)
        else if (← ctx.reduction.reduce point app.argument) == point then
          let range ← domainProof none
          let smaller ← withLocalDeclD `x (← inferType point) fun x => do
            let membership ← mkAppM ``Membership.mem #[ctx.domain.domain, x]
            withLocalDeclD `hx membership fun hx => do
              mkLambdaFVars #[x, hx] (mkApp2 range x hx)
          let certificate ← mkAppM ``Morew.DCP.Derivation.restrict
            #[← mkAppM ``Morew.DCP.Derivation.atom #[app.atom], smaller, ctx.domain.convexity]
          pure (certificate, range)
        else
          let .ok argument ← liftM (m := MetaM) (affine ctx source .direct)
            | reject app.argument "the atom argument is not affine"
          let range ← domainProof none
          let certificate ← mkAppM ``Morew.DCP.Derivation.compCertifiedAffine
            #[app.atom, argument, ctx.domain.convexity, range]
          pure (certificate, range)
      return {
        derivation := ← finish ctx point body certificate required
        ranges := ← outputRanges ctx source app range : Result }
    if let .ok result := direct then return result
    -- A supported monotone direction already admits affine children. Try it
    -- first so a chain of nonlinear atoms is not probed for affineness at every node.
    match ← attempt ctx body (composeMonotone ctx point body source required depth app domainProof) with
    | .ok result => return result
    | .error error =>
      if let .ok result ← attempt ctx body (composeArguments (constantInputs := false)) then
        return result
      throwThe Expr.Error error

  composeMonotone (ctx : Context) (point body source : Expr) (required : Curvature)
      (depth : Nat) (app : Match.Application) (domainProof : OutputRanges → CheckM Expr) :
      CheckM Result := do
    let app ← if app.curvature != required && (required == .convex || required == .concave) then do
        let some weakening ← weakening? app.curvature required
          | reject body "incompatible atom curvature"
        pure { app with
          atom := ← mkAppM ``Morew.DCP.Atom.weaken #[app.atom, weakening]
          curvature := required }
      else pure app
    unless app.curvature == .convex || app.curvature == .concave do
      reject app.argument "this atom requires an affine argument"
    let some (relation, monoProof) ← relation? app
      | reject body "monotonicity evidence is unavailable"
    if ← isDefEq app.inputType (mkConst ``Real) then
      let some increasing ← scalarDirection? relation
        | reject app.argument "this scalar atom has no supported monotonicity evidence"
      let childCurvature := if increasing then app.curvature else app.curvature.neg
      let constructor := match app.curvature, increasing with
        | .convex, true => ``Morew.DCP.Derivation.compConvexMonotone
        | .convex, false => ``Morew.DCP.Derivation.compConvexAntitone
        | _, true => ``Morew.DCP.Derivation.compConcaveMonotone
        | _, false => ``Morew.DCP.Derivation.compConcaveAntitone
      let function : Q(ℝ → ℝ) := app.function
      let domain : Q(Set ℝ) := app.domain
      let monoType := if increasing then RealOrder.monotoneOn function domain
        else RealOrder.antitoneOn function domain
      let monoProof ← if increasing then pure monoProof else do
        withLocalDeclD `a (mkConst ``Real) fun a => do
        let a : Q(ℝ) := a
        let haType ← mkAppM ``Membership.mem #[app.domain, a]
        withLocalDeclD `ha haType fun ha => do
        withLocalDeclD `b (mkConst ``Real) fun b => do
        let b : Q(ℝ) := b
        let hbType ← mkAppM ``Membership.mem #[app.domain, b]
        withLocalDeclD `hb hbType fun hb => do
        withLocalDeclD `h (RealOrder.le a b) fun h =>
          mkLambdaFVars #[a, ha, b, hb, h] (mkAppN monoProof #[b, hb, a, ha, h])
      unless ← isDefEq (← inferType monoProof) monoType do
        reject body "monotonicity evidence does not prove the required scalar relation"
      let child ← reify ctx point app.argument childCurvature depth
      let range ← domainProof child.ranges
      let result ← mkAppM constructor #[app.atom, child.derivation, range, monoProof]
      return {
        derivation := ← finish ctx point body result required
        ranges := (← outputRanges ctx source app range).join child.ranges }
    let input ← whnf app.inputType
    let .forallE _ index scalar _ := input | reject app.argument "unsupported nonlinear argument space"
    unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
      reject app.argument "expected a family of real arguments"
    let some directions ← argsDirections? relation index
      | reject body "no supported coordinate monotonicity evidence"
    let (family, ranges) ← argumentFamily ctx point app.argument index (fun i =>
      mkAppM (if app.curvature == .convex then
        ``Morew.DCP.Monotonicity.convexInput else ``Morew.DCP.Monotonicity.concaveInput)
        #[mkApp directions i]) depth
    let range ← domainProof ranges
    let result ← mkAppM (if app.curvature == .convex then
      ``Morew.DCP.Derivation.compArgsConvex else ``Morew.DCP.Derivation.compArgsConcave)
      #[app.atom, directions, ctx.domain.convexity, family, range, monoProof]
    return {
      derivation := ← finish ctx point body result required
      ranges := (← outputRanges ctx source app range).join ranges }

  argumentFamily (ctx : Context) (point argument index : Expr)
      (required : Expr → MetaM Expr) (depth : Nat) : CheckM (Expr × OutputRanges) := do
    let familyType ← withLocalDeclD `i index fun i => do
      let curvature ← required i
      let function ← mkLambdaFVars #[point] (mkApp argument i)
      mkLambdaFVars #[i] (← mkAppM ``Morew.DCP.Derivation #[ctx.domain.domain, curvature, function])
    let uniform ← attempt ctx argument <| withLocalDeclD `i index fun i => do
      let some curvature ← readCurvature (← required i)
        | reject argument "coordinate directions require a concrete finite index"
      let child ← reify (← ctx.enterBinder) point (mkApp argument i) curvature depth
      return (← mkLambdaFVars #[i] child.derivation,
        ← child.ranges.bind (mkLambdaFVars #[i] ·))
    match uniform with
      | .ok result => return result
      | .error error =>
        let indexShape ← whnf index
        unless indexShape.isAppOfArity ``Fin 1 do throwThe Expr.Error error
        let some n ← getNatValue? (← whnf indexShape.getAppArgs[0]!) | throwThe Expr.Error error
        if n > (← ctx.session.remaining) then
          reject argument "coordinate family exceeds the remaining search budget"
        let mut values := #[]
        let mut ranges : OutputRanges := none
        for k in [:n] do
          let i ← mkAppM ``Fin.ofNat #[mkNatLit n, mkNatLit k]
          let some curvature ← readCurvature (← required i)
            | reject argument "unresolved coordinate direction"
          let child ← reify ctx point (mkApp argument i) curvature depth
          values := values.push child.derivation
          ranges := ranges.join child.ranges
        return (← mkFiniteFamily familyType values, ranges)

  arithmetic (ctx : Context) (point body : Expr) (required : Curvature) (depth : Nat) : CheckM Result := do
    let args := body.getAppArgs
    let head := body.getAppFn.constName?
    let compound := ((head == some ``HAdd.hAdd || head == some ``HSub.hSub) && args.size == 6) ||
      (head == some ``Neg.neg && args.size == 3)
    if required != .constant && !(ctx.skipCompoundAffine && compound) then
      let source ← mkLambdaFVars #[point] body
      if let .ok certificate ← liftM (m := MetaM) (affine ctx source .direct) then
        let certificate ← mkAppM ``Morew.DCP.Derivation.ofAffine #[certificate, ctx.domain.convexity]
        return { derivation := ← finish ctx point body certificate required, directlyAffine := true }
    -- Other arithmetic can fail its affine probe because of scalar evidence,
    -- so its children still need their own affine shortcut.
    let ctx := { ctx with skipCompoundAffine := compound }
    if head == some ``Neg.neg && args.size == 3 then
      let value : Q(ℝ) := args[2]!
      unless (← Expr.operationPrefixMismatch? body q(-$value) 1).isNone do
        reject body "unsupported negation instance"
      let child ← reify ctx point args[2]! required.neg depth
      let result ← mkAppM ``Morew.DCP.Derivation.neg #[child.derivation]
      return { child with
        derivation := ← finish ctx point body result required (some 1)
        directlyAffine := false }
    if (head == some ``HAdd.hAdd || head == some ``HSub.hSub) && args.size == 6 then
      let left : Q(ℝ) := args[4]!
      let right : Q(ℝ) := args[5]!
      let expected := if head == some ``HSub.hSub then q($left - $right) else q($left + $right)
      unless (← Expr.operationPrefixMismatch? body expected 2).isNone do
        reject body "unsupported addition or subtraction instance"
      -- Keep the shortcut for affine subtrees on either side. Only an affine
      -- prefix makes another full probe of the remaining suffix redundant.
      let left ← reify { ctx with skipCompoundAffine := false } point args[4]! required depth
      let right ← reify { ctx with skipCompoundAffine := left.directlyAffine } point args[5]!
        (if head == some ``HSub.hSub then required.neg else required) depth
      let result ← mkAppM (if head == some ``HSub.hSub then ``Morew.DCP.Derivation.sub
        else ``Morew.DCP.Derivation.add) #[left.derivation, right.derivation]
      return {
        derivation := ← finish ctx point body result required (some 2)
        ranges := left.ranges.join right.ranges }
    if (head == some ``HMul.hMul || head == some ``HSMul.hSMul || head == some ``HDiv.hDiv) &&
        args.size == 6 then
      let left : Q(ℝ) := args[4]!
      let right : Q(ℝ) := args[5]!
      let expected := if head == some ``HMul.hMul then q($left * $right)
        else if head == some ``HDiv.hDiv then q($left / $right) else q($left • $right)
      unless (← Expr.operationPrefixMismatch? body expected 2).isNone do
        reject body "unsupported multiplication or division instance"
      let leftIndependent := !(← Expr.depends point args[4]!)
      let rightIndependent := !(← Expr.depends point args[5]!)
      let division := head == some ``HDiv.hDiv
      unless (division && rightIndependent) || (!division && (leftIndependent || rightIndependent)) do
        reject body "multiplication requires an independent scalar coefficient"
      let coefficient : Q(ℝ) := if division then args[5]!
        else if leftIndependent then args[4]! else args[5]!
      let value := if division || !leftIndependent then args[4]! else args[5]!
      let scalar : Q(ℝ) := if division then q($coefficient⁻¹) else coefficient
      let scaled : CheckM (Result × Expr) := do
        let mut failure? : Option Expr.Error := none
        -- Zero has both signs; a failed child check must leave the other rule available.
        for nonnegative in #[true, false] do
          let signed ← attempt ctx body do
            let goal := if nonnegative then RealOrder.le q(0) scalar else RealOrder.le scalar q(0)
            let some sign ← proveEvidence? ctx goal | return none
            let child ← reify ctx point value (if nonnegative then required else required.neg) depth
            let result ← mkAppM (if nonnegative then ``Morew.DCP.Derivation.smulNonneg
              else ``Morew.DCP.Derivation.smulNonpos) #[child.derivation, scalar, sign]
            return some (child, ← instantiateMVars result)
          match signed with
          | .ok (some result) => return result
          | .ok none => pure ()
          | .error error =>
            if failure?.isNone then failure? := some error
        if let some error := failure? then throwThe Expr.Error error
        let curvature := if required == .constant then Curvature.constant else .affine
        let child ← reify ctx point value curvature depth
        let result ← mkAppM (if required == .constant then ``Morew.DCP.Derivation.smulConstant
          else ``Morew.DCP.Derivation.smulAffine) #[child.derivation, scalar]
        pure (child, result)
      let (child, result) ← scaled
      -- Transport multiplication orientation and total division by a fixed scalar.
      let sourceFunction := (← inferType result).getAppArgs.back!
      let equality ← withLocalDeclD `x (← inferType point) fun x => do
        let original := body.replaceFVar point x
        let produced ← Expr.reduceStructure (mkApp sourceFunction x)
        let proof ← if division then
            let v : Q(ℝ) := value.replaceFVar point x
            let inverseProduct ← mkAppM ``mul_comm #[scalar, v]
            let divide ← mkAppM ``div_eq_mul_inv #[v, coefficient]
            mkAppM ``Eq.trans #[inverseProduct, ← mkAppM ``Eq.symm #[divide]]
          else if !leftIndependent then mkAppM ``mul_comm #[scalar, value.replaceFVar point x]
          else mkEqRefl produced
        unless ← isDefEq (← inferType proof) (← mkEq produced original) do
          throwError "unsupported multiplication or division instance"
        mkLambdaFVars #[x] proof
      let result ← mkAppM ``Morew.DCP.Derivation.transport #[result, equality]
      return { child with
        derivation := ← finish ctx point body result required
        directlyAffine := false }
    if head == some ``Finset.sum && args.size == 5 then
      let set := args[3]!
      if ← Expr.depends point set then reject set "the finite sum index set depends on a decision"
      let (family, ranges) ← withLocalDeclD `i args[0]! fun i => do
        let membership ← mkAppM ``Membership.mem #[set, i]
        withLocalDeclD `hi membership fun hi => do
          let child ← reify (← ctx.enterBinder) point (mkApp args[4]! i) required depth
          return (← mkLambdaFVars #[i, hi] child.derivation,
            ← child.ranges.bind (mkLambdaFVars #[i, hi] ·))
      let result ← mkAppM ``Morew.DCP.Derivation.sum #[set, ctx.domain.convexity, family]
      return { derivation := ← finish ctx point body result required (some 2), ranges }
    reject body "no applicable arithmetic rule"

private meta def AnalysisSession.context (session : AnalysisSession) (domain : DomainContext) :
    MetaM Context :=
  return { domain, session, reduction := session.reduction, memo := ← IO.mkRef {} }

/-- Prove a domain obligation using the same evidence and resource limits as derivation. -/
meta def AnalysisSession.proveWithReason (session : AnalysisSession) (domain : DomainContext)
    (goal : Expr) (facts : Array Expr := #[]) : MetaM (Except Evidence.Failure Expr) := do
  proveEvidence (← session.context domain) goal facts

/-- Prove a domain obligation, leaving proof failures unreported. -/
meta def AnalysisSession.prove (session : AnalysisSession) (domain : DomainContext)
    (goal : Expr) (facts : Array Expr := #[]) : MetaM (Option Expr) :=
  return (← session.proveWithReason domain goal facts).toOption

private meta def AnalysisSession.deriveCore (session : AnalysisSession) (source : Expr)
    (prepared : PreparedDomain) (required : Curvature) (selection? : Option AtomSelection) :
    CheckM Expr := do
  let type ← whnf (← inferType source)
  let .forallE _ input output _ := type | throwError "expected a real-valued function"
  unless (← isDefEq input prepared.input) && (← isDefEq output (mkConst ``Real)) do
    throwError "expected a real-valued function on the prepared decision space"
  let ctx ← session.context prepared.domain
  let instances := ((← Expr.sourceFiniteInstancesSyntax source) ++
    (← session.finiteInstances prepared.domain.domain)).toList.eraseDups
  let result ← prepared.withAlgebra do
    withInstances `_dcpFinite instances do
      withLocalDeclD `point prepared.input fun point => do
        return (← reify ctx point (mkApp source point) required 0 selection?).derivation
  let result ← instantiateMVars result
  let expected ← prepared.derivationType source required
  unless (← isDefEq (← inferType result) expected) && (← Morew.Elab.Evidence.complete result) do
    throwError "DCP analysis returned incomplete or mismatched evidence"
  checkWithKernel result
  return result

private meta def AnalysisSession.deriveInScope (session : AnalysisSession) (source : Expr)
    (action : CheckM Expr) : MetaM (Except Expr.Error Expr) := do
  if ← session.exhausted then
    let reason ← addMessageContext
      m!"cannot certify DCP expression {source}: {session.evidenceFailure .steps}"
    return .error { expression := source, reason }
  State.withIsolatedMVars do
    let denials := (← session.state.get).denials
    let result ← action.runCatching source
    if let .error error := result then
      if (← session.state.get).denials > denials then
        let reason ← addMessageContext
          m!"cannot certify DCP expression {source}: {session.evidenceFailure .steps}"
        return .error { error with reason }
    return result

/-- Check another source on an already validated domain and algebra. -/
meta def AnalysisSession.derivePrepared (session : AnalysisSession) (source : Expr)
    (prepared : PreparedDomain) (required : Curvature) : MetaM (Except Expr.Error Expr) :=
  session.deriveInScope source do
    unless ← Morew.Elab.Evidence.complete source do
      reject source "the source contains unresolved terms or proof placeholders"
    session.deriveCore source prepared required none

/-- Derive the exact source while retaining this analysis's accounting across attempts. -/
meta def AnalysisSession.derive (session : AnalysisSession) (source : Expr)
    (domain : DomainContext) (required : Curvature)
    (selection? : Option AtomSelection := none) : MetaM (Except Expr.Error Expr) :=
  session.deriveInScope source do
    let prepared ← ExceptT.mk (prepareDomain source domain)
    session.deriveCore source prepared required selection?

/-- Produce a kernel-checked derivation for the exact original function. No domain
inference or constraint insertion occurs. Explicit atom selection never falls back. -/
meta def derive (source : Expr) (domain : DomainContext) (required : Curvature)
    (config? : Option Config := none) (evidence : EvidenceProvider := {})
    (selection? : Option AtomSelection := none) : MetaM (Except Expr.Error Expr) := do
  let session ← AnalysisSession.create config? evidence
  try session.derive source domain required selection?
  finally session.traceSearch

end Morew.Elab.DCP
