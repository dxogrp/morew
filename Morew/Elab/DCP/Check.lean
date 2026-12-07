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
public meta import Morew.Elab.Expansion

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

/-- Limits shared by all branches and candidate attempts for one expression. -/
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
  expansion : Expansion.Session := {}
  steps : Nat := 0
  active : Array (Expr × Curvature) := #[]

private meta structure Context where
  domain : DomainContext
  config : Config
  evidence : EvidenceProvider
  session : IO.Ref Session
  finiteInstances : List Expr := []

private meta structure Result where
  derivation : Expr
  facts : Array Expr := #[]

private meta abbrev CheckM := ExceptT Expr.Error MetaM

private meta def reject (expression : Expr) (reason : MessageData) : CheckM α := do
  throwThe Expr.Error { expression, reason := (← addMessageContext
    m!"cannot certify DCP expression {expression}: {reason}") }

private meta def tick (ctx : Context) (expression : Expr) : CheckM Unit := do
  let state ← ctx.session.get
  if state.steps ≥ ctx.config.maxSearchSteps then
    reject expression m!"exhausted morew.dcp.maxSearchSteps (limit {ctx.config.maxSearchSteps})"
  ctx.session.modify fun state => { state with steps := state.steps + 1 }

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

private meta def prove (ctx : Context) (goal : Expr) (facts : Array Expr := #[]) :
    MetaM (Option Expr) :=
  Evidence.prove? goal facts ctx.evidence.prove? ctx.config.maxSearchSteps (some do
    let state ← ctx.session.get
    if state.steps ≥ ctx.config.maxSearchSteps then return false
    ctx.session.modify fun state => { state with steps := state.steps + 1 }
    return true)

private meta def mapsTo (ctx : Context) (point argument target : Expr)
    (facts : Array Expr := #[]) : CheckM Expr := do
  let source ← mkLambdaFVars #[point] argument
  let goal ← mkAppM ``Set.MapsTo #[source, ctx.domain.domain, target]
  let some proof ← prove ctx goal facts | do
    if (← ctx.session.get).steps ≥ ctx.config.maxSearchSteps then
      reject argument m!"exhausted morew.dcp.maxSearchSteps (limit {ctx.config.maxSearchSteps})"
    reject argument m!"missing domain evidence: {goal}"
  return proof

private meta def withFiniteInstances (instances : List Expr) (action : CheckM Expr) : CheckM Expr := do
  match instances with
  | [] => action
  | inst :: rest =>
    mapLetDeclZeta `_dcpFinite (← inferType inst) inst fun _ =>
      withFiniteInstances rest action

private meta def expandM (ctx : Context) (action : Expansion.ExpandM α) : CheckM α := do
  let state ← ctx.session.get
  match ← Expansion.run action state.expansion with
  | .error error => throwThe Expr.Error {
      expression := error.expression
      reason := (← addMessageContext (error.toMessageData "DCP")) }
  | .ok (value, expansion) =>
    ctx.session.modify fun state => { state with expansion }
    return value

-- A selected vector coordinate can expose another beta redex from a helper body.
-- Feed it back through the same accounting before constructing its substitution.
private meta partial def reduceBody (ctx : Context) (point expression : Expr) : CheckM Expr := do
  let expression ← expandM ctx <| Expansion.reduceChecked expression
    (fun expression preserve => Expr.reduceStructure expression preserve (some point)) ctx.config.expansion
  let arguments := expression.getAppArgs
  if expression.isAppOfArity ``Matrix.vecCons 5 then
    let some index ← getNatValue? (← whnf (← mkAppM ``Fin.val #[arguments[4]!]))
      | return expression
    if index == 0 then return ← reduceBody ctx point arguments[2]!
    let tailIndex ← mkAppM ``Fin.ofNat #[arguments[1]!, mkNatLit (index - 1)]
    return ← reduceBody ctx point (mkApp arguments[3]! tailIndex)
  return expression

-- Normalize value operands before the affine checker can reduce them outside the
-- DCP session. Keep named helpers closed and preserve types, proofs, and instances.
private meta partial def prepareAffine (ctx : Context) (point expression : Expr) : CheckM Expr := do
  if !(← Expr.depends point expression) then return expression
  let type ← inferType expression
  if (← isProp type) || (← isType expression) || (← isClass? type).isSome then return expression
  let expression ← reduceBody ctx point expression
  let head := expression.getAppFn
  if (head.isConstOf ``Morew.Problem.objective || head.isConstOf ``Morew.Problem.feasible) &&
      expression.getAppNumArgs ≥ 3 then
    reject expression "the affine argument contains an unexpanded problem helper"
  if let .proj ``Morew.Problem .. := head then
    reject expression "the affine argument contains an unexpanded problem helper"
  match expression with
  | .letE name type value body nondep =>
    if (← Expr.depends point type) || (← Expr.depends point value) then
      if (← ctx.session.get).expansion.steps > 0 then
        expandM ctx <| Expansion.chargeBeta (.lam name type body .default) #[value] ctx.config.expansion
      return ← prepareAffine ctx point (body.instantiate1 value)
    withLetDecl name type value (nondep := nondep) fun binding => do
      mkLetFVars #[binding] (← prepareAffine ctx point (body.instantiate1 binding))
  | .lam name type body info =>
    withLocalDecl name info type fun binding => do
      mkLambdaFVars #[binding] (← prepareAffine ctx point (body.instantiate1 binding))
  | .app function argument =>
    let rebuilt := mkApp (← prepareAffine ctx point function) (← prepareAffine ctx point argument)
    if rebuilt == expression then return expression
    prepareAffine ctx point rebuilt
  | .proj name index value =>
    let rebuilt := Expr.proj name index (← prepareAffine ctx point value)
    if rebuilt == expression then return expression
    prepareAffine ctx point rebuilt
  | _ => return expression

private meta def affine (ctx : Context) (point source : Expr) : MetaM (Except Expr.Error Expr) :=
  (withFiniteInstances ctx.finiteInstances do
    -- This lambda was constructed by the checker, so opening it does not expand source syntax.
    let body ← prepareAffine ctx point (source.beta #[point])
    let source ← mkLambdaFVars #[point] body
    let result ← liftM (m := MetaM) <|
      withOptions (fun options => options.set `morew.affine.maxExpansionDepth (0 : Nat)) <|
        Affine.reifyAffine source { nonzeroEvidence? := some (fun goal => prove ctx goal) }
    match result with
    | .error error => throwThe Expr.Error error
    | .ok certificate =>
      return ← mkAppM ``Morew.Affine.Certified.mk #[certificate.map, certificate.pointwiseEquality]).run

private meta partial def unfoldContainer? (ctx : Context) (expression : Expr) (depth : Nat) :
    CheckM (Option Expr) := do
  if let some step ← expandM ctx <| Expansion.unfoldHead? ctx.config.expansion expression depth then
    return some step.expression
  let head := expression.getAppFn
  let arguments := expression.getAppArgs
  if (head.isConstOf ``Morew.Problem.objective || head.isConstOf ``Morew.Problem.feasible) &&
      arguments.size ≥ 3 then
    return (← unfoldContainer? ctx arguments[2]! depth).map fun problem =>
      mkAppN head (arguments.set! 2 problem)
  match expression with
  | .proj name index value =>
    return (← unfoldContainer? ctx value depth).map (.proj name index ·)
  | .app function argument =>
    if !head.isConst then
      return (← unfoldContainer? ctx function depth).map (mkApp · argument)
  | _ => pure ()
  return none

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

private meta def finiteFamily (index motive : Expr) (values : Array Expr) : MetaM Expr := do
  let rec go (n : Nat) (motive : Expr) (offset : Nat) : MetaM Expr := do
    match n with
    | 0 =>
      withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit 0]) fun i => do
        mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[some (mkApp motive i), some i])
    | n + 1 =>
      let restMotive ← withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit n]) fun i => do
        mkLambdaFVars #[i] (mkApp motive (← mkAppM ``Fin.succ #[i]))
      let rest ← go n restMotive (offset + 1)
      mkAppOptM ``Fin.cases #[some (mkNatLit n), some motive,
        some values[offset]!, some rest]
  let index ← whnf index
  let some n ← getNatValue? (← whnf index.getAppArgs[0]!) | throwError "expected a concrete finite index"
  go n motive 0

private meta partial def reify (ctx : Context) (point original : Expr) (required : Curvature)
    (depth : Nat := 0) (selection? : Option AtomSelection := none) : CheckM Result := do
  tick ctx original
  let state ← ctx.session.get
  if state.active.any (fun (e, c) => e == original && c == required) then
    reject original "cyclic atom composition"
  ctx.session.modify fun state => { state with active := state.active.push (original, required) }
  try
    let body ← reduceBody ctx point original
    if let .letE name type value rest nondep := body then
      -- A decision-dependent alias must stay inside the function's point binder.
      if (← Expr.depends point type) || (← Expr.depends point value) then
        -- Charge substitutions exposed by helper expansion, as structural reduction does.
        if (← ctx.session.get).expansion.steps > 0 then
          expandM ctx <| Expansion.chargeBeta (.lam name type rest .default) #[value]
            ctx.config.expansion
        return ← reify ctx point (rest.instantiate1 value) required depth selection?
      -- Keep independent local evidence and instances available while checking their body.
      return ← withLetDecl name type value (nondep := nondep) fun binding => do
        let result ← reify ctx point (rest.instantiate1 binding) required depth selection?
        return {
          derivation := ← mkLetFVars #[binding] result.derivation
          facts := ← result.facts.mapM (mkLetFVars #[binding] ·) }
    let expand (selection? : Option AtomSelection) : CheckM (Option Result) := do
      let some expanded ← unfoldContainer? ctx body depth | return none
      let instances ← Expr.sourceFiniteInstances expanded
        (fun expression => Morew.Elab.Rewrite.Registry.structural expression true)
      let instances ← instances.filterM fun inst => do
        return !(← Expr.depends point inst)
      let expandedCtx := { ctx with
        finiteInstances := (ctx.finiteInstances ++ instances.toList).eraseDups }
      let result ← reify expandedCtx point expanded required (depth + 1) selection?
      return some { result with derivation := ← finish ctx point original result.derivation required }
    if let some selection := selection? then
      let result ← attempt body <| selected ctx point body required depth selection
      match result with
      | .ok result => return result
      | .error error =>
        -- Field selection retains the explicitly chosen atom through charged container unfolding.
        let head := body.getAppFn
        if head.isConstOf ``Morew.Problem.objective || head.isConstOf ``Morew.Problem.feasible ||
            (match head with | .proj ``Morew.Problem .. => true | _ => false) then
          if let some result ← expand selection? then return result
        throwThe Expr.Error error
    let mut failure? : Option Expr.Error := none
    for name in ← Registry.candidates body do
      tick ctx body
      let candidate ← attempt body <| selected ctx point body required depth (.declaration name)
      match candidate with
      | .ok result => return result
      | .error error =>
        if (← ctx.session.get).steps ≥ ctx.config.maxSearchSteps then tick ctx body
        if failure?.isNone then failure? := some error
    let native ← attempt body <| arithmetic ctx point body required depth
    if let .ok result := native then return result
    if let .error error := native then
      if failure?.isNone then failure? := some error
    if let some result ← expand none then return result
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
      let proof ← prove ctx goal
      match proof with
      | some proof => if ← Expr.depends point proof then return none else return some proof
      | none => return none
    let matched ← liftM (m := MetaM) <| match selection with
      | .declaration name => Match.declaration name point body proofProvider ctx.config.maxSearchSteps
      | .certificate atom => Match.certificate atom point body proofProvider ctx.config.maxSearchSteps
    let app ← match matched with
      | .ok app => pure app
      | .error error => throwThe Expr.Error error
    unless (← weakening? app.curvature required).isSome do
      reject body "the selected atom has incompatible curvature"
    let source ← mkLambdaFVars #[point] app.argument
    -- Affine precomposition needs no monotonicity information.
    let direct ← attempt body do
      let range ← mapsTo ctx point app.argument app.domain
      let certificate ← if (← Expr.reduceStructure app.argument true (some point)) == point then
          let smaller ← withLocalDeclD `x (← inferType point) fun x => do
            let membership ← mkAppM ``Membership.mem #[ctx.domain.domain, x]
            withLocalDeclD `hx membership fun hx => do
              mkLambdaFVars #[x, hx] (mkApp2 range x hx)
          mkAppM ``Morew.DCP.Derivation.restrict
            #[← mkAppM ``Morew.DCP.Derivation.atom #[app.atom], smaller, ctx.domain.convexity]
        else
          let .ok argument ← liftM (m := MetaM) (affine ctx point source)
            | reject app.argument "the atom argument is not affine"
          mkAppM ``Morew.DCP.Derivation.compCertifiedAffine
            #[app.atom, argument, ctx.domain.convexity, range]
      return {
        derivation := ← finish ctx point body certificate required
        facts := ← outputFacts ctx point app range : Result }
    if let .ok result := direct then return result
    let recursiveAffine ← attempt body do
      let (certificate, facts, range) ← if ← isDefEq app.inputType (mkConst ``Real) then do
          let child ← reify ctx point app.argument .affine depth
          let range ← mapsTo ctx point app.argument app.domain child.facts
          let certificate ← mkAppM ``Morew.DCP.Derivation.compAffineScalar
            #[app.atom, child.derivation, range]
          pure (certificate, child.facts, range)
        else do
          let .forallE _ index scalar _ ← whnf app.inputType
            | reject app.argument "unsupported affine argument space"
          unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
            reject app.argument "expected a family of real arguments"
          let (family, facts) ← argumentFamily ctx point app.argument index
            (fun _ => pure (curvatureExpr .affine)) depth
          let range ← mapsTo ctx point app.argument app.domain facts
          let certificate ← mkAppM ``Morew.DCP.Derivation.compAffineArgs
            #[app.atom, ctx.domain.convexity, family, range]
          pure (certificate, facts, range)
      return {
        derivation := ← finish ctx point body certificate required
        facts := facts ++ (← outputFacts ctx point app range) : Result }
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
      let monoType := if increasing then q(MonotoneOn $function $domain)
        else q(AntitoneOn $function $domain)
      let monoProof ← if increasing then pure monoProof else do
        withLocalDeclD `a (mkConst ``Real) fun a => do
        let a : Q(ℝ) := a
        let haType ← mkAppM ``Membership.mem #[app.domain, a]
        withLocalDeclD `ha haType fun ha => do
        withLocalDeclD `b (mkConst ``Real) fun b => do
        let b : Q(ℝ) := b
        let hbType ← mkAppM ``Membership.mem #[app.domain, b]
        withLocalDeclD `hb hbType fun hb => do
        withLocalDeclD `h q($a ≤ $b) fun h =>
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
        return (← finiteFamily index familyType values, facts)

  arithmetic (ctx : Context) (point body : Expr) (required : Curvature) (depth : Nat) : CheckM Result := do
    if !(← Expr.depends point body) then
      let certificate ← mkAppM ``Morew.DCP.Derivation.const #[ctx.domain.convexity, body]
      return { derivation := ← finish ctx point body certificate required }
    let source ← mkLambdaFVars #[point] body
    if let .ok certificate ← liftM (m := MetaM) (affine ctx point source) then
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
            let goal := if nonnegative then q(0 ≤ $scalar) else q($scalar ≤ 0)
            let some sign ← prove ctx goal | return none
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

/-- Produce a kernel-checked derivation for the exact original function. No domain
inference or constraint insertion occurs. Explicit atom selection never falls back. -/
meta def derive (source : Expr) (domain : DomainContext) (required : Curvature)
    (config? : Option Config := none) (evidence : EvidenceProvider := {})
    (selection? : Option AtomSelection := none) : MetaM (Except Expr.Error Expr) :=
  State.withIsolatedMVars do
    try
      for term in #[source, domain.domain, domain.convexity] do
        unless ← Morew.Elab.Evidence.complete term do
          return .error {
            expression := term
            reason := (← addMessageContext m!"DCP input contains unresolved terms or proof placeholders: {term}") }
      let expectedConvex ← mkAppOptM ``Convex #[some q(ℝ), none, none,
        some q(inferInstance : PartialOrder ℝ), none, none, some domain.domain]
      unless ← isDefEq (← inferType domain.convexity) expectedConvex do
        throwError "the supplied convexity proof has the wrong domain"
      checkWithKernel domain.convexity
      let type ← whnf (← inferType source)
      let .forallE _ input output _ := type | throwError "expected a real-valued function"
      unless !output.hasLooseBVars && (← isDefEq output (mkConst ``Real)) do
        throwError "expected a real-valued function"
      let session ← IO.mkRef ({} : Session)
      let ctx : Context := {
        domain
        config := config?.getD (Config.ofOptions (← getOptions))
        evidence
        session }
      let instances ← Expr.collectSourceFiniteInstances #[source, domain.domain]
        (fun expression => Morew.Elab.Rewrite.Registry.structural expression true)
      let result ← (withFiniteInstances instances do
        withLocalDeclD `point input fun point => do
          return (← reify ctx point (mkApp source point) required 0 selection?).derivation).run
      let result ← match result with
        | .error error => return .error error
        | .ok result => pure result
      let result ← instantiateMVars result
      let expected ← mkAppM ``Morew.DCP.Derivation #[domain.domain, curvatureExpr required, source]
      unless (← isDefEq (← inferType result) expected) && (← Morew.Elab.Evidence.complete result) do
        throwError "DCP analysis returned incomplete or mismatched evidence"
      checkWithKernel result
      return .ok result
    catch error =>
      if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
      return .error { expression := source, reason := (← addMessageContext error.toMessageData) }

end Morew.Elab.DCP
