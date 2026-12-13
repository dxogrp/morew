/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Rules
public meta import Morew.Elab.DCP.Evidence
public meta import Morew.Elab.DCP.Expression
public meta import Morew.Elab.DCP.Diagnostics
public meta import Morew.Elab.Affine
public meta import Morew.Elab.RealOrder

/-! Typed side conditions and metadata for expression analysis. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

namespace Check

/-- Search for evidence while preserving shared budget diagnostics. -/
meta def proveEvidence (ctx : Context) (goal : Expr) (facts : Array Expr := #[])
    (ranges : OutputRanges := {}) (point? : Option Expr := none) (deferSplits : Bool := false) :
    MetaM (Except Evidence.Failure Expr) := do
  let domainFacts? ← if goal.isAppOf ``Set.MapsTo then ctx.session.domainFacts? ctx.domain.domain
    else pure none
  Evidence.Search.prove goal {
    facts, domainFacts?, deferSplits := ranges.pending || deferSplits
    charge := charge ctx.session .evidence, remaining? := some ctx.session.remaining
    ranges := ranges.entries, evaluation? := point?.map (·, ctx.domain.domain) } ctx.parameters?

/-- Search for evidence, leaving ordinary failures unreported. -/
meta def proveEvidence? (ctx : Context) (goal : Expr) : MetaM (Option Expr) :=
  return (← proveEvidence ctx goal).toOption

/-- Prove that the supplied function maps the evaluation domain into an atom's domain. -/
meta def mapsTo (ctx : Context) (goal argument : Expr)
    (ranges : OutputRanges := {}) : CheckM Expr := do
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
    trace[morew.dcp.analysis] "unproved domain obligation: {goal}"
    let predicate ← mkAppM ``Set.Mem #[target, argument]
    let condition ← Evidence.Search.reduceMembership predicate
    let obligation ← describeCondition condition
    let reason := match failure with
      | .unavailable => missingDomainEvidence obligation ctx.session.hasSuppliedDomain
      | failure => m!"{ctx.session.evidenceFailure failure} while proving {obligation}"
    reject argument (.tagged domainEvidenceTag reason)

/-- Check the atom input using exactly the ranges available at this node. -/
meta def inputRange (ctx : Context) (source : Expr) (app : Match.Application)
    (ranges : OutputRanges) : CheckM Expr := do
  let goal ← mkAppM ``Set.MapsTo #[source, ctx.domain.domain, app.domain]
  mapsTo ctx goal app.argument ranges

/-- Recognize affine structure with the same reduction policy as the atom matcher. -/
meta def affine (ctx : Context) (source : Expr) : MetaM (Except Expr.Error Expr) :=
  (do
    let policy : Affine.ReductionPolicy := {
      reduce := fun point e keep => Normalize.reduce point e keep
      substituteLet := fun _ _ value body => pure (body.instantiate1 value)
      finiteInstances := Expr.sourceFiniteInstancesSyntax
      memoize := true
      diagnoseOperands := false }
    let result ← liftM (m := MetaM) <| Normalize.withSymbolicAggregates <|
      Affine.reifyAffineWith source policy { nonzeroEvidence? := some (proveEvidence? ctx) }
    match result with
    | .error error => throwThe Expr.Error error
    | .ok certificate =>
      -- A projection may retain a matrix alias inside a product. Use the
      -- source types for instance search, even if the map spells them differently.
      let .forallE _ input output _ ← whnf (← inferType source)
        | throwError "expected an affine function"
      let constructor ← mkAppOptM ``Morew.Affine.Certified.mk #[some input, some output]
      return ← mkAppM' constructor #[certificate.map, certificate.pointwiseEquality] : CheckM Expr).run

/-- Check an affine matrix argument directly.
Keep its codomain instances available when building the enclosing certificate. -/
meta def withMatrixAffine (ctx : Context) (source argument : Expr)
    (action : Expr → CheckM Expr) : CheckM Expr := do
  let certify : CheckM Expr := do
    match ← liftM (m := MetaM) (affine ctx source) with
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

-- A restricted atom maps its original list of ranges. Allow such reductions,
-- but leave the remaining evidence search intact if a computed tail is slow.
private meta def exposeRanges (list : Expr) : MetaM Expr := do
  if list.isAppOf ``List.cons || list.isAppOf ``List.nil then return list
  Core.checkSystem "DCP range list exposure"
  let ctx ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - ctx.initHeartbeats
  let allowance := if ctx.maxHeartbeats == 0 then 100_000
    else min 100_000 ((ctx.maxHeartbeats - elapsed) / 4)
  if allowance == 0 then return list
  let saved ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := elapsed + allowance })
      (whnf list))
    fun error => do
      saved.restore
      setEnv saved.core.env
      unless error.isMaxRecDepth || error.isMaxHeartbeat do throw error
      Core.checkSystem "DCP range list exposure"
      return list

/-- Project the proved ranges after validating the input domain. For a fixed
expression, check the domain only if a range would be available. -/
meta def outputRanges (ctx : Context) (point body source : Expr) (app : Match.Application)
    (range? : Option Expr := none)
    (fixedInputs : Context → CheckM OutputRanges := fun _ => pure {}) :
    CheckM OutputRanges := do
  if ctx.rangeLimit == 0 then return {}
  let mut list ← exposeRanges (← mkProjection app.atom `ranges)
  unless list.isAppOf ``List.cons do return {}
  -- Parameter signs require a proof independent of the evaluation domain.
  -- A domain-relative bound is still useful to a parent composition.
  let getRange : CheckM (Expr × Bool) := do
    if let some proof := range? then return (proof, false)
    let goal ← Evidence.Search.reduceMembership (← mkAppM ``Set.Mem #[app.domain, app.argument])
    if let some proof ← proveEvidence? ctx goal then return (proof, true)
    -- Only a nested fixed atom needs its children's ranges. Reuse those
    -- proofs for both the parameter check and the domain-relative fallback.
    let independent? (inputs : OutputRanges) : MetaM (Option Expr) := do
      let facts := inputs.independentProofs
      if facts.isEmpty then return none
      return (← proveEvidence ctx goal facts (deferSplits := inputs.pending)).toOption
    let mut request := ctx
    let mut inputs ← fixedInputs request
    while true do
      if let some proof ← independent? inputs then return (proof, true)
      if !inputs.pending || (← ctx.session.exhausted) then break
      request := request.moreRanges
      inputs ← fixedInputs request
    pure (← inputRange ctx source app inputs, false)
  let (range, independent) ← getRange
  let mut entries := #[]
  let mut seen : ExprSet := {}
  let function ← mkLambdaFVars #[point] body
  while list.isAppOf ``List.cons do
    unless ← charge ctx.session .evidence do break
    let args := list.getAppArgs
    let fact := args[1]!
    let target ← mkProjection fact `target
    if !seen.contains target then
      seen := seen.insert target
      let sound ← mkProjection fact `sound
      if independent then
        let type ← Evidence.Search.reduceMembership (← mkAppM ``Set.Mem #[target, body])
        let proof := mkExpectedPropHint (mkApp2 sound app.argument range) type
        entries := entries.push { proof, independent := true : Evidence.Search.Range }
      else
        let proof ← mkAppOptM ``Set.MapsTo.comp
          #[none, none, none, some ctx.domain.domain, some app.domain, some target,
            some source, some app.function, some sound, some range]
        let type ← mkAppM ``Set.MapsTo #[function, ctx.domain.domain, target]
        -- Matching already checked the complete source. Avoid unfolding it again.
        entries := entries.push { proof := mkExpectedPropHint proof type : Evidence.Search.Range }
    list ← exposeRanges args[2]!
  return { entries }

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

/-- Match a rule using only the fixed parameter facts and shared allowance. -/
meta def matchAtom (ctx : Context) (point body : Expr) (selection : AtomSelection) :
    CheckM Match.Application := do
  tick ctx body .atom
  let config : Match.Context := {
    parameters? := ctx.parameters?
    maxCoordinates := ctx.session.config.maxWork
    chargeCoordinates := fun n => charge ctx.session .atom n
    chargeEvidence := charge ctx.session .evidence }
  ExceptT.mk <| match selection with
    | .declaration name => Match.declaration name point body config
    | .certificate atom => Match.certificate atom point body config

end Check

end Morew.Elab.DCP
