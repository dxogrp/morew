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

/-- Search for evidence while preserving shared budget diagnostics. -/
meta def proveEvidence (ctx : Context) (goal : Expr) (facts : Array Expr := #[])
    (ranges : OutputRanges := none) (point? : Option Expr := none) :
    MetaM (Except Evidence.Failure Expr) := do
  let denials := (← denialMarker ctx.session)
  let domainFacts? ← if goal.isAppOf ``Set.MapsTo then ctx.session.domainFacts? ctx.domain.domain
    else pure none
  let result ← Evidence.Search.prove goal {
    facts, domainFacts?, extra := ctx.session.evidence.prove?
    charge := charge ctx.session .evidence, remaining? := some ctx.session.remaining
    checkedRanges := ranges.map (·.useRelevant), evaluation? := point?.map (·, ctx.domain.domain)
    rules := fun _ _ _ => pure none, ranges := none }
  match result with
  | .ok proof => return .ok proof
  | .error failure =>
    return .error (if (← denialMarker ctx.session) > denials then .steps else failure)

/-- Search for evidence, leaving ordinary failures unreported. -/
meta def proveEvidence? (ctx : Context) (goal : Expr) : MetaM (Option Expr) :=
  return (← proveEvidence ctx goal).toOption

private def domainEvidenceTag : Name := `morew.dcp.domainEvidence
private def matrixAffineTag : Name := `morew.dcp.matrixAffine
private def constantInputPremiseTag : Name := `morew.dcp.constantInputPremise
private def scalarSignTag : Name := `morew.dcp.scalarSign
private def curvatureTag : Name := `morew.dcp.curvature
private def operandTag : Name := `morew.dcp.operand
private def argumentTag : Name := `morew.dcp.argument

private def curvatureName : Curvature → String
  | .constant => "constant"
  | .affine => "affine"
  | .convex => "convex"
  | .concave => "concave"

/-- Report curvature only after matching the complete typed application. -/
meta def rejectCurvature (body : Expr) (required actual : Curvature) : CheckM α :=
  reject body (.tagged curvatureTag m!"expected {curvatureName required} curvature, \
    but the matched rule proves {curvatureName actual} curvature")

/-- The final affine probe can fail on a sibling already certified by a nonlinear rule. -/
meta def markOperandFailure (body : Expr) (error : Expr.Error) : Expr.Error :=
  if error.expression == body then error else
    { error with reason := .tagged operandTag error.reason }

/-- Record how many arguments this composition checked before failing. -/
meta def argumentFailure (checked : Nat) (error : Expr.Error) : Expr.Error :=
  if checked == 0 then error else
    { error with reason := .tagged (.num argumentTag checked) error.reason }

private def checkedArguments (error : Expr.Error) : Nat :=
  match error.reason with
  | .tagged (.num tag n) _ => if tag == argumentTag then n else 0
  | _ => 0

/-- Argument positions only compare alternatives for the same application. -/
meta def clearArgumentFailure (error : Expr.Error) : Expr.Error :=
  match error.reason with
  | .tagged (.num tag _) reason => if tag == argumentTag then { error with reason } else error
  | _ => error

/-- Record a sign obligation from a scaling rule after its unsigned fallback fails. -/
meta def scalarSignFailure (expression : Expr) (reason : MessageData) : MetaM Expr.Error :=
  return { expression, reason := .tagged scalarSignTag (← addMessageContext reason) }

/-- Record that a missing premise arose before an incompatible atom's input was
shown to be constant. -/
meta def markConstantInputPremise (error : Expr.Error) : Expr.Error :=
  if Match.isMissingPremise error.reason then
    { error with reason := .tagged constantInputPremiseTag error.reason }
  else error

private def evidencePriority (error : Expr.Error) : Nat :=
  if error.reason.hasTag (· == matrixAffineTag) then 6
  else if error.reason.hasTag (· == domainEvidenceTag) then 5
  else if error.reason.hasTag (· == constantInputPremiseTag) then 1
  else if Match.isMissingPremise error.reason then 4
  else if error.reason.hasTag (· == scalarSignTag) then 3
  else if Reduction.isExpansionLimit error.reason then 3
  else if error.reason.hasTag (· == curvatureTag) then 2
  else if error.reason.hasTag (· == operandTag) then 1
  else 0

/-- Prefer concrete evidence obligations across recognition alternatives. -/
meta def preferEvidenceFailure (preferred other : Expr.Error) : Expr.Error :=
  -- At the same application, a matched rule establishes the parameter regime.
  -- Premises of competing rules can be false in that regime.
  if preferred.expression == other.expression &&
      preferred.reason.hasTag (· == curvatureTag) && Match.isMissingPremise other.reason then
    preferred
  else if preferred.expression == other.expression &&
      other.reason.hasTag (· == curvatureTag) && Match.isMissingPremise preferred.reason then
    other
  else
    let a := evidencePriority preferred
    let b := evidencePriority other
    -- Among structural failures, prefer the rule that certified more inputs.
    -- Concrete evidence obligations still take precedence.
    if a ≤ 2 && b ≤ 2 && checkedArguments preferred != checkedArguments other then
      if checkedArguments other > checkedArguments preferred then other else preferred
    else if b > a then other else preferred

/-- Retain a symbolic premise for the same operand. Domain obligations can have
different targets even for the same operand, so keep the concrete obligation. -/
meta def preferUniformEvidenceFailure (uniform specialized : Expr.Error) : Expr.Error :=
  let sameTag (tag : Name) :=
    uniform.reason.hasTag (· == tag) && specialized.reason.hasTag (· == tag)
  if sameTag scalarSignTag || sameTag matrixAffineTag ||
      (Match.isMissingPremise uniform.reason && Match.isMissingPremise specialized.reason) then
    uniform
  else specialized

/-- Prove that the supplied function maps the evaluation domain into an atom's domain. -/
meta def mapsTo (ctx : Context) (goal argument : Expr)
    (ranges : OutputRanges := none) : CheckM Expr := do
  let_expr Set.MapsTo _ _ source domain target := goal
    | reject argument "expected an atom domain obligation"
  if target.isAppOf ``Set.univ then
    return ← mkAppM ``Set.mapsTo_univ #[source, domain]
  if let .lam _ _ (.bvar 0) _ := source then
    if target == domain then
      return ← mkAppM ``Set.mapsTo_id #[target]
  let result ← match ← ctx.session.guardProjection? domain source target with
    | some proof => do
      if ← charge ctx.session .evidence then return proof
      pure (.error Evidence.Failure.steps)
    | none => proveEvidence ctx goal (ranges := ranges)
  match result with
  | .ok proof => return proof
  | .error failure =>
    trace[morew.dcp.search] "unproved domain obligation: {goal}"
    let obligation := m!"Set.MapsTo {source} (evaluation domain) {target}"
    let reason := match failure with
      | .unavailable => m!"missing domain evidence: {obligation}"
      | failure => m!"{ctx.session.evidenceFailure failure} while proving {obligation}"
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
    let goal ← mkAppM ``Set.MapsTo #[source, ctx.domain.domain, app.domain]
    let result ← liftM (m := MetaM) ((mapsTo ctx goal app.argument ranges).run)
    if let .error error := result then
      unless ← ranges.mayHaveFact do failure.set (some error)
    ExceptT.mk (pure result)

/-- Internal choice between direct affine recognition and charged helper expansion. -/
meta inductive AffineMode where
  /-- Recognize the source without unfolding helpers. -/
  | direct
  /-- Allow helper unfolding at the inherited lexical depth. -/
  | expanding (depth : Nat)

/-- Run affine recognition with the selected helper-expansion policy. -/
meta def affine (ctx : Context) (source : Expr) (mode : AffineMode) :
    MetaM (Except Expr.Error Expr) :=
  (withInstances (m := CheckM) `_dcpFinite ctx.finiteInstances do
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
      -- A projection may retain a matrix alias inside a product. Use the
      -- source types for instance search, even if the map spells them differently.
      let .forallE _ input output _ ← whnf (← inferType source)
        | throwError "expected an affine function"
      let constructor ← mkAppOptM ``Morew.Affine.Certified.mk #[some input, some output]
      return ← mkAppM' constructor #[certificate.map, certificate.pointwiseEquality]).run

/-- Check an affine matrix argument under the enclosing expansion limits.
Keep its codomain instances available when building the enclosing certificate. -/
meta def withMatrixAffine (ctx : Context) (source argument : Expr) (depth : Nat)
    (action : Expr → CheckM Expr) : CheckM Expr := do
  let certify : CheckM Expr := do
    match ← liftM (m := MetaM) (affine ctx source (.expanding depth)) with
    | .ok certificate => action certificate
    | .error error =>
      reject argument (.tagged matrixAffineTag
        m!"matrix composition requires affine arguments. {error.reason}")
  let type ← inferType argument
  if type.isAppOf ``Matrix then return ← certify
  -- Matrix aliases and vector–matrix pairs need their own compatible algebra
  -- when the decision matrix already has local pointwise instances.
  let (group, module) ← Affine.Space.canonicalSpace type
  withInstances `_dcpMatrix [group, module] certify

-- Open optional atom ranges only when a parent needs evidence. Stop as soon as
-- a range closes the parent's obligation.
/-- Expose checked atom ranges lazily to enclosing compositions. -/
meta def outputRanges (ctx : Context) (point body source : Expr) (app : Match.Application)
    (range : Expr) : MetaM OutputRanges := do
  -- The checked source is complete in this producer's scope. Closing the function
  -- and exposing range cells add no environment declarations.
  let localContext ← getLCtx
  let instances ← getLocalInstances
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
    -- Coordinate reconstruction can change the structure of the application.
    -- Offer the exact checked expression so relevance can locate the source term.
    let function ← withLCtx localContext instances (mkLambdaFVars #[point] body)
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
    useRelevant := fun proceed specialize use => do
      if (← listCache.get).any (·.isAppOf ``List.nil) || !(← proceed) then return none
      let function ← composed
      let specializations ← specialize function ctx.domain.domain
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
        if let some proof ← Morew.Elab.Evidence.proveParameterBound? point goal
            (charge ctx.session .evidence) then
          return some proof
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
