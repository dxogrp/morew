/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Rules
public meta import Morew.Elab.DCP.Match
public meta import Morew.Elab.DCP.Atoms
public meta import Morew.Elab.DCP.Evidence
public meta import Morew.Elab.Affine
public meta import Morew.Elab.Finite
public meta import Morew.Elab.DCP.Reduction
public meta import Morew.Elab.RealOrder

/-! Proof-producing DCP expression analysis on a supplied convex domain. -/

public section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

/-- The caller supplies the evaluation domain and its convexity proof. -/
meta structure DomainContext where
  /-- The fixed evaluation set in the source decision space. -/
  domain : Expr
  /-- A complete proof of `Convex ℝ domain`. -/
  convexity : Expr
  deriving Inhabited

/-- Optional evidence for obligations on the supplied domain. -/
meta structure EvidenceProvider where
  /-- Return a proof of the exact obligation, or leave it to the built-in rules.
  Returned proofs are checked for completeness and checked by the kernel. -/
  prove? : Expr → MetaM (Option Expr) := fun _ => pure none

/-- Explicit selection applies at the root; arguments are checked automatically. -/
meta inductive AtomSelection where
  /-- Instantiate the named atom, whether registered or not. -/
  | declaration (name : Name)
  /-- Use a complete, fully applied atom expression. -/
  | certificate (atom : Expr)

/-- Limits shared by all branches and candidate attempts in one analysis.
Expansion bounds cover value-helper unfolding and the substitutions it exposes.
Type checking, proof normalization, and fixed-index evaluation use Lean's resource limits. -/
meta structure Config where
  /-- Maximum nested helper unfoldings; zero disables unfolding. -/
  maxExpansionDepth : Nat := 32
  /-- Maximum helper occurrences unfolded across all candidates. -/
  maxExpansionSteps : Nat := 1024
  /-- Maximum cumulative expanded size, charged before substitution. -/
  maxExpansionNodes : Nat := 100000
  /-- Shared bound on recursive checks, atom attempts, and evidence search. -/
  maxSearchSteps : Nat := 4096

end Morew.Elab.DCP

public meta section

/-- Maximum nested helper expansions during DCP analysis. -/
register_option morew.dcp.maxExpansionDepth : Nat := {
  defValue := 32
  descr := "Maximum nested helper expansions during DCP analysis (zero disables expansion)"
}
/-- Maximum helper occurrences unfolded during DCP analysis. -/
register_option morew.dcp.maxExpansionSteps : Nat := {
  defValue := 1024
  descr := "Maximum helper unfoldings shared by DCP analysis branches"
}
/-- Maximum cumulative expanded expression size during DCP analysis. -/
register_option morew.dcp.maxExpansionNodes : Nat := {
  defValue := 100000
  descr := "Maximum cumulative expanded expression size during DCP analysis"
}
/-- Maximum shared expression and evidence search work during DCP analysis. -/
register_option morew.dcp.maxSearchSteps : Nat := {
  defValue := 4096
  descr := "Maximum recursive checks, atom attempts, and evidence steps during DCP analysis"
}

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

/-- Read locally scoped resource options. -/
meta def Config.ofOptions (options : Options) : Config := {
  maxExpansionDepth := morew.dcp.maxExpansionDepth.get options
  maxExpansionSteps := morew.dcp.maxExpansionSteps.get options
  maxExpansionNodes := morew.dcp.maxExpansionNodes.get options
  maxSearchSteps := morew.dcp.maxSearchSteps.get options
}

private meta def Config.expansion (config : Config) : Expansion.Config := {
  depth := config.maxExpansionDepth
  steps := config.maxExpansionSteps
  nodes := config.maxExpansionNodes
  depthOption := `morew.dcp.maxExpansionDepth
  stepsOption := `morew.dcp.maxExpansionSteps
  nodesOption := `morew.dcp.maxExpansionNodes
  label := "DCP"
}

private meta structure Session where
  steps : Nat := 0
  active : Array (Expr × Curvature) := #[]

/-- Resource accounting shared by expression, constraint, and domain analysis. -/
meta structure AnalysisSession where
  /-- Limits for this analysis. -/
  config : Config
  /-- The caller's checked evidence provider. -/
  evidence : EvidenceProvider
  private state : IO.Ref Session
  private reduction : Reduction

/-- Start an analysis whose failed alternatives retain their consumed resources. -/
meta def AnalysisSession.create (config? : Option Config := none)
    (evidence : EvidenceProvider := {}) : MetaM AnalysisSession := do
  let config := config?.getD (Config.ofOptions (← getOptions))
  return { config, evidence, state := ← IO.mkRef {}, reduction := ← Reduction.create config.expansion }

/-- Charge one shared search step, returning false when the limit is exhausted. -/
meta def AnalysisSession.spend (session : AnalysisSession) : MetaM Bool := do
  let state ← session.state.get
  if state.steps ≥ session.config.maxSearchSteps then return false
  session.state.modify fun state => { state with steps := state.steps + 1 }
  return true

/-- Report search-budget exhaustion without consuming another step. -/
meta def AnalysisSession.exhausted (session : AnalysisSession) : MetaM Bool := do
  return (← session.state.get).steps ≥ session.config.maxSearchSteps

/-- Reduce source structure through this analysis's shared expansion accounting. -/
meta def AnalysisSession.reduce (session : AnalysisSession) (point expression : Expr)
    (preserveLets : Bool := true) : MetaM Expr :=
  session.reduction.reduce point expression preserveLets

private meta structure Context where
  domain : DomainContext
  config : Config
  evidence : EvidenceProvider
  session : IO.Ref Session
  reduction : Reduction
  finiteInstances : List Expr := []
  allowConstantInputs : Bool := true

private meta structure Result where
  derivation : Expr
  facts : Array Expr := #[]

private meta abbrev CheckM := ExceptT Expr.Error MetaM

private meta def reject (expression : Expr) (reason : MessageData) : CheckM α := do
  throwThe Expr.Error { expression, reason := (← addMessageContext
    m!"cannot certify DCP expression {expression}: {reason}") }

private meta def spendSearch (ctx : Context) : MetaM Bool := do
  let state ← ctx.session.get
  if state.steps ≥ ctx.config.maxSearchSteps then return false
  ctx.session.modify fun state => { state with steps := state.steps + 1 }
  return true

private meta def tick (ctx : Context) (expression : Expr) : CheckM Unit := do
  unless ← spendSearch ctx do
    reject expression m!"exhausted morew.dcp.maxSearchSteps (limit {ctx.config.maxSearchSteps})"

private meta def attempt (expression : Expr) (action : CheckM α) : CheckM (Except Expr.Error α) :=
  liftM <| State.withIsolatedMVars do
    try action.run
    catch error =>
      if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
      return .error { expression, reason := (← addMessageContext error.toMessageData) }

private meta def curvatureExpr : Curvature → Expr
  | .constant => mkConst ``Curvature.constant
  | .affine => mkConst ``Curvature.affine
  | .convex => mkConst ``Curvature.convex
  | .concave => mkConst ``Curvature.concave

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
    (provePremise useFact : Expr → MetaM (Option Expr))
    (chargeTraversal : Bool := false) : MetaM (Option Expr) := do
  -- Pointwise range proofs may use parameters depending on the bound evaluation point.
  -- This fresh point is used only for matching, never for source reduction.
  let result ← (withLocalDeclD `_rangePoint (mkConst ``Unit) fun point => do
    let mut pending := sources.toList.flatMap (·.getAppArgs.toList)
    let mut seen : ExprSet := {}
    while let expression :: rest := pending do
      pending := rest
      if seen.contains expression || expression.hasLooseBVars then continue
      seen := seen.insert expression
      if chargeTraversal then tick ctx expression
      if expression.isLambda || expression.isForall then continue
      let type ← inferType expression
      if (← isProp type) || (← isType expression) || (← isClass? type).isSome then continue
      for name in ← Registry.candidates expression do
        tick ctx expression
        let candidate ← attempt expression do
          let .ok app ← liftM (m := MetaM) <|
              Match.declaration name point expression provePremise ctx.config.maxSearchSteps
            | return none
          let mut ranges ← whnf (← mkProjection app.atom `ranges)
          unless ranges.isAppOf ``List.cons do return none
          let membershipGoal ← mkAppM ``Set.Mem #[app.domain, app.argument]
          let some membership ← provePremise membershipGoal | return none
          for _ in [:ctx.config.maxSearchSteps + 1] do
            unless ranges.isAppOf ``List.cons do break
            tick ctx expression
            let args := ranges.getAppArgs
            let sound ← mkProjection args[1]! `sound
            let fact := mkAppN sound #[app.argument, membership]
            if let some proof ← useFact fact then return some proof
            ranges ← whnf args[2]!
          return none
        if let .ok (some proof) := candidate then return some proof
      match expression with
      | .app function argument => pending := function :: argument :: pending
      | .proj _ _ value | .mdata _ value => pending := value :: pending
      | _ => pure ()
    return none : CheckM (Option Expr)).run
  match result with
  | .ok proof => return proof
  | .error error => throwError error.reason

private meta def rangeEvidence (ctx : Context) (goal : Expr)
    (provePremise useFact : Expr → MetaM (Option Expr)) : MetaM (Option Expr) :=
  rangeFacts ctx #[goal] provePremise useFact

private meta def proveEvidence (ctx : Context) (goal : Expr) (facts : Array Expr := #[]) :
    MetaM (Option Expr) :=
  Evidence.proveWithRanges? goal facts ctx.evidence.prove? ctx.config.maxSearchSteps
    (some (spendSearch ctx)) (rangeEvidence ctx) (rangeFacts ctx (chargeTraversal := true))

private meta def mapsTo (ctx : Context) (point argument target : Expr)
    (facts : Array Expr := #[]) : CheckM Expr := do
  let source ← mkLambdaFVars #[point] argument
  let goal ← mkAppM ``Set.MapsTo #[source, ctx.domain.domain, target]
  let some proof ← proveEvidence ctx goal facts | do
    if (← ctx.session.get).steps ≥ ctx.config.maxSearchSteps then
      reject argument m!"exhausted morew.dcp.maxSearchSteps (limit {ctx.config.maxSearchSteps})"
    reject argument m!"missing domain evidence: {goal}"
  return proof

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
    let policy : Affine.ReductionPolicy := {
      reduce := fun point expression preserve => ctx.reduction.reduce point expression preserve
      substituteLet := fun _ => ctx.reduction.substituteLet
      finiteInstances := Expr.sourceFiniteInstancesSyntax }
    let policy := match mode with
      | .direct => policy
      | .expanding depth => { policy with
          expansionDepth := depth
          unfold? := some fun _ expression depth => do
            match ← ctx.reduction.unfold? expression depth with
            | .ok expression => return expression
            | .error error => throwError error.reason
          prepare? := some fun point expression depth => do
            return (← Affine.Expansion.prepareWithSession expression
              (fun expression preserve => ctx.reduction.reduce point expression preserve)
              ctx.reduction.config ctx.reduction.session depth).expression }
    let result ← liftM (m := MetaM) <|
      Affine.reifyAffineWith source policy { nonzeroEvidence? := some (fun goal => proveEvidence ctx goal) }
    match result with
    | .error error => throwThe Expr.Error error
    | .ok certificate =>
      return ← mkAppM ``Morew.Affine.Certified.mk #[certificate.map, certificate.pointwiseEquality]).run

private meta def outputFacts (ctx : Context) (point : Expr) (app : Match.Application) (range : Expr) : CheckM (Array Expr) := do
  let mut list ← mkProjection app.atom `ranges
  let mut facts := #[]
  -- Metadata is optional; opaque tails contribute no additional facts.
  for _ in [:ctx.config.maxSearchSteps + 1] do
    let list' ← whnf list
    if list'.isAppOf ``List.nil then break
    unless list'.isAppOf ``List.cons do break
    tick ctx app.argument
    let args := list'.getAppArgs
    let fact := args[1]!
    let sound ← mkProjection fact `sound
    let target ← mkProjection fact `target
    let source ← mkLambdaFVars #[point] app.argument
    facts := facts.push (← mkAppOptM ``Set.MapsTo.comp
      #[none, none, none, some ctx.domain.domain, some app.domain, some target,
        some source, some app.function, some sound, some range])
    list := args[2]!
  return facts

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

private meta partial def reify (ctx : Context) (point original : Expr) (required : Curvature)
    (depth : Nat := 0) (selection? : Option AtomSelection := none) : CheckM Result := do
  tick ctx original
  let state ← ctx.session.get
  if state.active.any (fun (e, c) => e == original && c == required) then
    reject original "cyclic atom composition"
  ctx.session.modify fun state => { state with active := state.active.push (original, required) }
  try
    let body ← ctx.reduction.reduce point original
    if let .letE name type value rest _ := body then
      -- A decision-dependent alias must stay inside the function's point binder.
      if (← Expr.depends point type) || (← Expr.depends point value) then
        let body ← ctx.reduction.substituteLet type value rest
        return ← reify ctx point body required depth selection?
      -- Certificate types can depend on source bindings, including nondependent `have` lets.
      return ← withLetDecl name type value fun binding => do
        let result ← reify ctx point (rest.instantiate1 binding) required depth selection?
        return {
          derivation := ← mkLetFVars #[binding] result.derivation (generalizeNondepLet := false)
          facts := ← result.facts.mapM (mkLetFVars #[binding] · (generalizeNondepLet := false)) }
    let expand (selection? : Option AtomSelection) : CheckM (Option Result) := do
      let some expanded ← ExceptT.mk (ctx.reduction.unfold? body depth) | return none
      let instances ← Expr.sourceFiniteInstancesSyntax expanded
      let instances ← instances.filterM fun inst => do
        return !(← Expr.depends point inst)
      let expandedCtx := { ctx with
        finiteInstances := (ctx.finiteInstances ++ instances.toList).eraseDups }
      let result ← reify expandedCtx point expanded required (depth + 1) selection?
      return some { result with derivation := ← finish ctx point original result.derivation required }
    -- Recursive affine probes must not spend helper resources on speculative constancy.
    let phases := if ctx.allowConstantInputs then #[false, true] else #[false]
    let mut failure? : Option Expr.Error := none
    if let some selection := selection? then
      for allowConstantInputs in phases do
        let candidate ← attempt body <|
          selected { ctx with allowConstantInputs } point body required depth selection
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
    let candidates ← Registry.candidates body
    for allowConstantInputs in phases do
      let phaseCtx := { ctx with allowConstantInputs }
      let mut phaseFailure? : Option Expr.Error := none
      for name in candidates do
        tick ctx body
        let candidate ← attempt body <|
          selected phaseCtx point body required depth (.declaration name)
        match candidate with
        | .ok result => return result
        | .error error =>
          if (← ctx.session.get).steps ≥ ctx.config.maxSearchSteps then tick ctx body
          if phaseFailure?.isNone then phaseFailure? := some error
      let native ← attempt body <| arithmetic phaseCtx point body required depth
      if let .ok result := native then return result
      if let .error error := native then
        if phaseFailure?.isNone then phaseFailure? := some error
      failure? := phaseFailure?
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
    ctx.session.modify fun state => { state with active := state.active.pop }

where
  selected (ctx : Context) (point body : Expr) (required : Curvature) (depth : Nat)
      (selection : AtomSelection) : CheckM Result := do
    if let .certificate atom := selection then
      unless ← Morew.Elab.Evidence.complete atom do
        reject atom "the explicitly selected atom contains unresolved terms or proof placeholders"
    let proofProvider := fun goal => do
      if ← Expr.depends point goal then return none
      let proof ← proveEvidence ctx goal
      match proof with
      | some proof => if ← Expr.depends point proof then return none else return some proof
      | none => return none
    let matched ← liftM (m := MetaM) <| match selection with
      | .declaration name => Match.declaration name point body proofProvider ctx.config.maxSearchSteps
          (fun expression => ctx.reduction.reduce point expression false)
      | .certificate atom => Match.certificate atom point body proofProvider ctx.config.maxSearchSteps
          (fun expression => ctx.reduction.reduce point expression false)
    let app ← match matched with
      | .ok app => pure app
      | .error error => throwThe Expr.Error error
    let source ← mkLambdaFVars #[point] app.argument
    let composeArguments (constantInputs : Bool) : CheckM Result := do
      let inputCurvature := if constantInputs then Curvature.constant else .affine
      let (certificate, facts, range) ← if ← isDefEq app.inputType (mkConst ``Real) then do
          let child ← reify ctx point app.argument inputCurvature depth
          let range ← mapsTo ctx point app.argument app.domain child.facts
          let certificate ← mkAppM (if constantInputs then
            ``Morew.DCP.Derivation.compConstantScalar else ``Morew.DCP.Derivation.compAffineScalar)
            #[app.atom, child.derivation, range]
          pure (certificate, child.facts, range)
        else do
          let .forallE _ index scalar _ ← whnf app.inputType
            | reject app.argument "expected a scalar or family of real arguments"
          unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
            reject app.argument "expected a family of real arguments"
          let (family, facts) ← argumentFamily ctx point app.argument index
            (fun _ => pure (curvatureExpr inputCurvature)) depth
          let range ← mapsTo ctx point app.argument app.domain facts
          let certificate ← mkAppM (if constantInputs then
            ``Morew.DCP.Derivation.compConstantArgs else ``Morew.DCP.Derivation.compAffineArgs)
            #[app.atom, ctx.domain.convexity, family, range]
          pure (certificate, facts, range)
      return {
        derivation := ← finish ctx point body certificate required
        facts := facts ++ (← outputFacts ctx point app range) }
    -- Constant inputs can establish stronger curvature than the outer atom.
    -- Constant-input search follows ordinary composition, including explicit selection.
    unless (← weakening? app.curvature required).isSome do
      unless ctx.allowConstantInputs do
        reject body "the selected atom has incompatible curvature"
      return ← composeArguments (constantInputs := true)
    -- Constant outer atoms need only domain evidence; otherwise try exact affine inputs.
    let direct ← attempt body do
      let range ← mapsTo ctx point app.argument app.domain
      let certificate ← if app.curvature == .constant then
          mkAppM ``Morew.DCP.Derivation.compConstantOuter
            #[app.atom, source, ctx.domain.convexity, range]
        else if (← ctx.reduction.reduce point app.argument) == point then
          let smaller ← withLocalDeclD `x (← inferType point) fun x => do
            let membership ← mkAppM ``Membership.mem #[ctx.domain.domain, x]
            withLocalDeclD `hx membership fun hx => do
              mkLambdaFVars #[x, hx] (mkApp2 range x hx)
          mkAppM ``Morew.DCP.Derivation.restrict
            #[← mkAppM ``Morew.DCP.Derivation.atom #[app.atom], smaller, ctx.domain.convexity]
        else
          let .ok argument ← liftM (m := MetaM) (affine ctx source .direct)
            | reject app.argument "the atom argument is not affine"
          mkAppM ``Morew.DCP.Derivation.compCertifiedAffine
            #[app.atom, argument, ctx.domain.convexity, range]
      return {
        derivation := ← finish ctx point body certificate required
        facts := ← outputFacts ctx point app range : Result }
    if let .ok result := direct then return result
    let recursiveAffine ← attempt body <| composeArguments (constantInputs := false)
    if let .ok result := recursiveAffine then return result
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
      let child ← reify ctx point app.argument childCurvature depth
      let range ← mapsTo ctx point app.argument app.domain child.facts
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
      let result ← mkAppM constructor #[app.atom, child.derivation, range, monoProof]
      return {
        derivation := ← finish ctx point body result required
        facts := child.facts ++ (← outputFacts ctx point app range) }
    let input ← whnf app.inputType
    let .forallE _ index scalar _ := input | reject app.argument "unsupported nonlinear argument space"
    unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
      reject app.argument "expected a family of real arguments"
    let some directions ← argsDirections? relation index
      | reject body "no supported coordinate monotonicity evidence"
    let (family, facts) ← argumentFamily ctx point app.argument index (fun i =>
      mkAppM (if app.curvature == .convex then
        ``Morew.DCP.Monotonicity.convexInput else ``Morew.DCP.Monotonicity.concaveInput)
        #[mkApp directions i]) depth
    let range ← mapsTo ctx point app.argument app.domain facts
    let result ← mkAppM (if app.curvature == .convex then
      ``Morew.DCP.Derivation.compArgsConvex else ``Morew.DCP.Derivation.compArgsConcave)
      #[app.atom, directions, ctx.domain.convexity, family, range, monoProof]
    return {
      derivation := ← finish ctx point body result required
      facts := facts ++ (← outputFacts ctx point app range) }

  argumentFamily (ctx : Context) (point argument index : Expr)
      (required : Expr → MetaM Expr) (depth : Nat) : CheckM (Expr × Array Expr) := do
    let familyType ← withLocalDeclD `i index fun i => do
      let curvature ← required i
      let function ← mkLambdaFVars #[point] (mkApp argument i)
      mkLambdaFVars #[i] (← mkAppM ``Morew.DCP.Derivation #[ctx.domain.domain, curvature, function])
    let uniform ← attempt argument <| withLocalDeclD `i index fun i => do
      let some curvature ← readCurvature (← required i)
        | reject argument "coordinate directions require a concrete finite index"
      let child ← reify ctx point (mkApp argument i) curvature depth
      return (← mkLambdaFVars #[i] child.derivation,
        ← child.facts.mapM (mkLambdaFVars #[i] ·))
    match uniform with
      | .ok result => return result
      | .error error =>
        let indexShape ← whnf index
        unless indexShape.isAppOfArity ``Fin 1 do throwThe Expr.Error error
        let some n ← getNatValue? (← whnf indexShape.getAppArgs[0]!) | throwThe Expr.Error error
        if n > ctx.config.maxSearchSteps then reject argument "coordinate family exceeds the search budget"
        let mut values := #[]
        let mut facts := #[]
        for k in [:n] do
          let i ← mkAppM ``Fin.ofNat #[mkNatLit n, mkNatLit k]
          let some curvature ← readCurvature (← required i)
            | reject argument "unresolved coordinate direction"
          let child ← reify ctx point (mkApp argument i) curvature depth
          values := values.push child.derivation
          facts := facts ++ child.facts
        return (← mkFiniteFamily familyType values, facts)

  arithmetic (ctx : Context) (point body : Expr) (required : Curvature) (depth : Nat) : CheckM Result := do
    if !(← Expr.depends point body) then
      let certificate ← mkAppM ``Morew.DCP.Derivation.const #[ctx.domain.convexity, body]
      return { derivation := ← finish ctx point body certificate required }
    let source ← mkLambdaFVars #[point] body
    if let .ok certificate ← liftM (m := MetaM) (affine ctx source .direct) then
      let certificate ← mkAppM ``Morew.DCP.Derivation.ofAffine #[certificate, ctx.domain.convexity]
      if (← weakening? .affine required).isSome then
        return { derivation := ← finish ctx point body certificate required }
    let args := body.getAppArgs
    let head := body.getAppFn.constName?
    if head == some ``Neg.neg && args.size == 3 then
      let child ← reify ctx point args[2]! required.neg depth
      let result ← mkAppM ``Morew.DCP.Derivation.neg #[child.derivation]
      return { child with derivation := ← finish ctx point body result required (some 1) }
    if (head == some ``HAdd.hAdd || head == some ``HSub.hSub) && args.size == 6 then
      let left ← reify ctx point args[4]! required depth
      let right ← reify ctx point args[5]!
        (if head == some ``HSub.hSub then required.neg else required) depth
      let result ← mkAppM (if head == some ``HSub.hSub then ``Morew.DCP.Derivation.sub
        else ``Morew.DCP.Derivation.add) #[left.derivation, right.derivation]
      return {
        derivation := ← finish ctx point body result required (some 2)
        facts := left.facts ++ right.facts }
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
          let signed ← attempt body do
            let goal := if nonnegative then RealOrder.le q(0) scalar else RealOrder.le scalar q(0)
            let some sign ← proveEvidence ctx goal | return none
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
      return { child with derivation := ← finish ctx point body result required }
    if head == some ``Finset.sum && args.size == 5 then
      let set := args[3]!
      if ← Expr.depends point set then reject set "the finite sum index set depends on a decision"
      let (family, facts) ← withLocalDeclD `i args[0]! fun i => do
        let membership ← mkAppM ``Membership.mem #[set, i]
        withLocalDeclD `hi membership fun hi => do
          let child ← reify ctx point (mkApp args[4]! i) required depth
          return (← mkLambdaFVars #[i, hi] child.derivation,
            ← child.facts.mapM (mkLambdaFVars #[i, hi] ·))
      let result ← mkAppM ``Morew.DCP.Derivation.sum #[set, ctx.domain.convexity, family]
      return { derivation := ← finish ctx point body result required (some 2), facts }
    reject body "no applicable arithmetic rule"

/-- Validated domain and algebra shared by construction and final validation. -/
meta structure PreparedDomain where
  /-- The source's decision space. -/
  input : Expr
  /-- The validated evaluation domain. -/
  domain : DomainContext
  /-- Additive structure carried by the supplied convexity proof. -/
  group : Expr
  /-- Scalar action carried by the supplied convexity proof. -/
  module : Expr
  /-- Canonical real additive structure. -/
  realGroup : Expr
  /-- Canonical real scalar action. -/
  realModule : Expr

/-- Validate the supplied domain and recover its compatible vector-space structures. -/
private meta def prepareDomainCore (source : Expr) (domain : DomainContext) :
    CheckM PreparedDomain := do
  for term in #[source, domain.domain, domain.convexity] do
    unless ← Morew.Elab.Evidence.complete term do
      throwThe Expr.Error {
        expression := term
        reason := (← addMessageContext m!"DCP input contains unresolved terms or proof placeholders: {term}") }
  let type ← whnf (← inferType source)
  let .forallE _ input output _ := type | throwError "expected a real-valued function or predicate"
  unless !output.hasLooseBVars &&
      ((← isDefEq output (mkConst ``Real)) || output == mkSort .zero) do
    throwError "expected a real-valued function or predicate"
  let domainType ← inferType domain.convexity
  let domainShape? ← whnfUntil domainType ``Convex
  let matchesAlgebra := fun group module => do
    let expected ← mkAppOptM ``Convex #[some q(ℝ), some input,
      some q(inferInstance : Semiring ℝ), some q(inferInstance : PartialOrder ℝ),
      some (← mkAppOptM ``AddCommGroup.toAddCommMonoid #[some input, some group]),
      some (← mkProjection module `toSMul),
      some domain.domain]
    if let some actual := domainShape? then
      -- Convexity on `univ` can erase its algebra under definitional reduction.
      return (← Expr.operationPrefixMismatch? actual expected 0).isNone
    isDefEq domainType expected
  let moduleType := fun group => do
    mkAppOptM ``_root_.Module #[some q(ℝ), some input,
      some q(inferInstance : Semiring ℝ),
      some (← mkAppOptM ``AddCommGroup.toAddCommMonoid #[some input, some group])]
  -- Retain full structures carried beneath the supplied monoid and scalar-action
  -- projections, even when newer local instances shadow them.
  let collectAlgebra := fun (roots : List Expr) => do
    let mut pending := roots
    let mut seen : ExprSet := {}
    let mut groups := #[]
    let mut modules := #[]
    while let expression :: rest := pending do
      pending := rest
      if seen.contains expression || expression.hasLooseBVars then continue
      seen := seen.insert expression
      let type ← whnf (← inferType expression)
      if type.isAppOfArity ``AddCommGroup 1 then
        if ← isDefEq type.getAppArgs[0]! input then groups := groups.push expression
        continue
      if type.isAppOfArity ``_root_.Module 4 then
        if (← isDefEq type.getAppArgs[0]! q(ℝ)) &&
            (← isDefEq type.getAppArgs[1]! input) then
          modules := modules.push expression
          pending := type.getAppArgs[3]! :: pending
        continue
      match expression with
      | .app function argument => pending := function :: argument :: pending
      | .proj _ _ value | .mdata _ value => pending := value :: pending
      | .letE _ _ value body _ => pending := body.instantiate1 value :: pending
      | .fvar id =>
        if let some value := (← id.getDecl).value? (allowNondep := true) then
          pending := value :: pending
      | _ => pure ()
    return (groups, modules)
  let (suppliedGroups, suppliedModules) ← collectAlgebra <|
    match domainShape? with
    | some shape => [shape.getAppArgs[4]!, shape.getAppArgs[5]!]
    | none => []
  let canonical ← attempt input do
    return ← Affine.Space.canonicalSpace input
  let (groups, modules) := match canonical with
    | .ok (group, module) => (suppliedGroups.push group, suppliedModules.push module)
    | .error _ => (suppliedGroups, suppliedModules)
  let selectAlgebra := fun (groups modules : Array Expr) => do
    for group in groups do
      let expectedModule ← moduleType group
      for module in modules do
        unless ← isDefEq (← inferType module) expectedModule do continue
        if ← matchesAlgebra group module then return some (group, module)
    return none
  let mut algebra? ← selectAlgebra groups modules
  if algebra?.isNone then
    let mut locals := []
    for declaration in ← getLCtx do
      let type ← whnf declaration.type
      if type.isAppOfArity ``AddCommGroup 1 || type.isAppOfArity ``_root_.Module 4 then
        locals := declaration.toExpr :: locals
    let (localGroups, localModules) ← collectAlgebra locals.reverse
    algebra? ← selectAlgebra (groups ++ localGroups) (modules ++ localModules)
  let (group, module) ← match algebra? with
    | some algebra => pure algebra
    | none => do
      let group ← synthInstance (← mkAppM ``AddCommGroup #[input])
      pure (group, ← synthInstance (← moduleType group))
  unless ← matchesAlgebra group module do
    throwError "the supplied convexity proof has the wrong domain or vector-space structure"
  checkWithKernel domain.convexity
  let (realGroup, realModule) ← Affine.Space.canonicalSpace q(ℝ)
  return { input, domain, group, module, realGroup, realModule }

/-- Install canonical real algebra before the selected input algebra. -/
meta def PreparedDomain.withAlgebra [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (prepared : PreparedDomain)
    (action : m Expr) : m Expr :=
  install [prepared.realGroup, prepared.realModule, prepared.group, prepared.module]
where
  install : List Expr → m Expr
    | [] => action
    | inst :: rest => do
      mapLetDeclZeta `_dcpAlgebra (← inferType inst) inst fun _ => install rest

/-- Fix the expected certificate algebra without consulting ambient instances again. -/
meta def PreparedDomain.derivationType (prepared : PreparedDomain)
    (source : Expr) (required : Curvature) : MetaM Expr :=
  mkAppOptM ``Morew.DCP.Derivation #[some prepared.input, some prepared.group,
    some prepared.module, some prepared.domain.domain, some (curvatureExpr required), some source]

/-- Fix the expected constraint certificate without consulting ambient instances again. -/
meta def PreparedDomain.constraintType (prepared : PreparedDomain) (predicate : Expr) : MetaM Expr :=
  mkAppOptM ``Morew.DCP.ConstraintDerivation #[some prepared.input, some prepared.group,
    some prepared.module, some prepared.domain.domain, some predicate]

/-- Validate a real-valued function or predicate against its supplied domain and algebra. -/
meta def prepareDomain (source : Expr) (domain : DomainContext) :
    MetaM (Except Expr.Error PreparedDomain) :=
  State.withIsolatedMVars do
    try (prepareDomainCore source domain).run
    catch error =>
      if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
      return .error { expression := source, reason := (← addMessageContext error.toMessageData) }

private meta def AnalysisSession.context (session : AnalysisSession) (domain : DomainContext) :
    Context := {
  domain, config := session.config, evidence := session.evidence
  session := session.state, reduction := session.reduction }

/-- Prove a domain obligation using the same evidence and resource limits as derivation. -/
meta def AnalysisSession.prove (session : AnalysisSession) (domain : DomainContext)
    (goal : Expr) (facts : Array Expr := #[]) : MetaM (Option Expr) :=
  proveEvidence (session.context domain) goal facts

/-- Derive the exact source while retaining this analysis's accounting across attempts. -/
meta def AnalysisSession.derive (session : AnalysisSession) (source : Expr)
    (domain : DomainContext) (required : Curvature)
    (selection? : Option AtomSelection := none) : MetaM (Except Expr.Error Expr) :=
  State.withIsolatedMVars do
    try
      (do
        let prepared ← prepareDomainCore source domain
        let type ← whnf (← inferType source)
        let .forallE _ _ output _ := type | throwError "expected a real-valued function"
        unless ← isDefEq output (mkConst ``Real) do throwError "expected a real-valued function"
        let ctx := session.context prepared.domain
        let instances := ((← Expr.sourceFiniteInstancesSyntax source) ++
          (← Expr.sourceFiniteInstancesSyntax prepared.domain.domain)).toList.eraseDups
        let result ← prepared.withAlgebra do
          withInstances `_dcpFinite instances do
            withLocalDeclD `point prepared.input fun point => do
              return (← reify ctx point (mkApp source point) required 0 selection?).derivation
        let result ← instantiateMVars result
        let expected ← prepared.derivationType source required
        unless (← isDefEq (← inferType result) expected) && (← Morew.Elab.Evidence.complete result) do
          throwError "DCP analysis returned incomplete or mismatched evidence"
        checkWithKernel result
        return result : CheckM Expr).run
    catch error =>
      if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
      return .error { expression := source, reason := (← addMessageContext error.toMessageData) }

/-- Produce a kernel-checked derivation for the exact original function. No domain
inference or constraint insertion occurs. Explicit atom selection never falls back. -/
meta def derive (source : Expr) (domain : DomainContext) (required : Curvature)
    (config? : Option Config := none) (evidence : EvidenceProvider := {})
    (selection? : Option AtomSelection := none) : MetaM (Except Expr.Error Expr) := do
  (← AnalysisSession.create config? evidence).derive source domain required selection?

end Morew.Elab.DCP
