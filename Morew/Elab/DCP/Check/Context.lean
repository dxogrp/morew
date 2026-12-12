/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Derivation
public meta import Morew.Elab.Affine.Space
public meta import Morew.Elab.Evidence
public meta import Morew.Elab.Expansion

/-! Shared DCP configuration and validation of evaluation domains and their algebra. -/

public section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

/-- Explicit selection applies at the root; arguments are checked automatically. -/
meta inductive AtomSelection where
  /-- Instantiate the named atom, whether registered or not. -/
  | declaration (name : Name)
  /-- Use a complete, fully applied atom expression. -/
  | certificate (atom : Expr)

/-- The caller supplies the evaluation domain and its convexity proof. -/
meta structure DomainContext where
  /-- The fixed evaluation set in the source decision space. -/
  domain : Expr
  /-- A complete proof of `Convex ℝ domain`. -/
  convexity : Expr
  deriving Inhabited

/-- Finite-index evidence for domains inspected within one analysis session. -/
-- The linter looks for public projection names, whereas the cache's only field is private.
@[nolint structureInType]
meta structure DomainFiniteInventory where
  private entries : IO.Ref (ExprMap (Array Expr × Array LocalDecl))

/-- Start an inventory for a new analysis. -/
meta def DomainFiniteInventory.create : MetaM DomainFiniteInventory :=
  return ⟨← IO.mkRef {}⟩

private meta def DomainFiniteInventory.inspect (inventory : DomainFiniteInventory) (domain : Expr) :
    MetaM (Array Expr × Option (Array LocalDecl)) := do
  let domain ← instantiateMVars domain
  let lctx ← getLCtx
  if let some (instances, locals) := (← inventory.entries.get)[domain]? then
    if locals.all fun saved =>
        (lctx.find? saved.fvarId).any fun current =>
          current.type == saved.type && current.value? (allowNondep := true) ==
            saved.value? (allowNondep := true) then
      return (instances, some locals)
  let instances ← Expr.sourceFiniteInstancesSyntax domain
  if domain.hasMVar then return (instances, none)
  let dependencies ← (Lean.collectFVars {} domain).addDependencies
  let locals := dependencies.fvarIds.filterMap lctx.find?
  if locals.size != dependencies.fvarIds.size || locals.any (fun decl =>
      decl.type.hasMVar || (decl.value? (allowNondep := true)).any (·.hasMVar)) then
    return (instances, none)
  inventory.entries.modify (·.insert domain (instances, locals))
  return (instances, some locals)

/-- Read finite-index evidence in source order from the instantiated domain. -/
meta def DomainFiniteInventory.finiteInstances (inventory : DomainFiniteInventory) (domain : Expr) :
    MetaM (Array Expr) :=
  return (← inventory.inspect domain).1

/-- Extend a growing domain's inventory in syntax order, including its input type. -/
meta def DomainFiniteInventory.intersect (inventory : DomainFiniteInventory) (left right : Expr) :
    MetaM Expr := do
  let domain ← instantiateMVars (← mkAppM ``Set.inter #[left, right])
  unless domain.hasMVar do
    let (inputInstances, inputLocals?) ← inventory.inspect domain.getAppArgs[0]!
    let (leftInstances, leftLocals?) ← inventory.inspect left
    let (rightInstances, rightLocals?) ← inventory.inspect right
    if let (some inputLocals, some leftLocals, some rightLocals) :=
        (inputLocals?, leftLocals?, rightLocals?) then
      let instances := (inputInstances ++ leftInstances ++ rightInstances).toList.eraseDups.toArray
      let mut seen : FVarIdSet := {}
      let mut locals := #[]
      for declaration in inputLocals ++ leftLocals ++ rightLocals do
        unless seen.contains declaration.fvarId do
          seen := seen.insert declaration.fvarId
          locals := locals.push declaration
      inventory.entries.modify (·.insert domain (instances, locals))
  return domain

/-- Optional evidence for obligations on the supplied domain. -/
meta structure EvidenceProvider where
  /-- Return a proof of the exact obligation, or leave it to the built-in rules.
  Returned proofs are checked for completeness and checked by the kernel. -/
  prove? : Expr → MetaM (Option Expr) := fun _ => pure none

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

/-- Translate analysis limits into the bounded helper-expansion configuration. -/
meta def Config.expansion (config : Config) : Expansion.Config := {
  depth := config.maxExpansionDepth
  steps := config.maxExpansionSteps
  nodes := config.maxExpansionNodes
  depthOption := `morew.dcp.maxExpansionDepth
  stepsOption := `morew.dcp.maxExpansionSteps
  nodesOption := `morew.dcp.maxExpansionNodes
  label := "DCP"
}

/-- Construct the expression for a curvature constructor. -/
meta def curvatureExpr : Curvature → Expr
  | .constant => mkConst ``Curvature.constant
  | .affine => mkConst ``Curvature.affine
  | .convex => mkConst ``Curvature.convex
  | .concave => mkConst ``Curvature.concave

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
    ExceptT Expr.Error MetaM PreparedDomain := do
  for term in #[source, domain.domain, domain.convexity] do
    unless ← Morew.Elab.Evidence.complete term do
      throwThe Expr.Error {
        expression := term
        reason := (← addMessageContext m!"DCP input contains unresolved terms or proof placeholders: {term}") }
  let type ← whnf (← inferType source)
  let .forallE _ input output _ := type | throwError "expected a real-valued function or predicate"
  unless !output.hasLooseBVars &&
      ((← isDefEq output q(ℝ)) || (← isDefEq output q(Prop))) do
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
  let canonical : Except Unit (Expr × Expr) ← liftM (m := MetaM) <| State.withIsolatedMVars do
    try return .ok (← Affine.Space.canonicalSpace input)
    catch error =>
      if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
      return .error ()
  let (groups, modules) := match canonical with
    | .ok (group, module) => (suppliedGroups.push group, suppliedModules.push module)
    | .error _ => (suppliedGroups, suppliedModules)
  let selectAlgebra := fun (groups modules : Array Expr) => do
    for group in groups do
      let expectedModule ← moduleType group
      for module in modules do
        -- The pair will be installed as local instances. Their additive monoids
        -- must agree at instance transparency, including inside matrix products.
        unless ← withTransparency .instances (isDefEq (← inferType module) expectedModule) do
          continue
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

/-- Close temporary instance bindings while leaving metavariable instantiation to
the enclosing derivation or constraint check. -/
meta def Check.withInstances [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (name : Name) (instances : List Expr) (action : m Expr) : m Expr := do
  match instances with
  | [] => action
  | inst :: rest =>
    mapLetDeclZeta name (← inferType inst) inst fun _ =>
      Check.withInstances name rest action

/-- Install canonical real algebra before the selected input algebra. -/
meta def PreparedDomain.withAlgebra [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m]
    (prepared : PreparedDomain) (action : m Expr) : m Expr :=
  Check.withInstances `_dcpAlgebra
    [prepared.realGroup, prepared.realModule, prepared.group, prepared.module] action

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

end Morew.Elab.DCP
