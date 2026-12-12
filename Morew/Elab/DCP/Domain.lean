/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.Constraint

/-! Construct a common convex evaluation domain from independent guards.
Only projection proofs use original feasibility. All other rows are certified
on the completed domain and cannot supply evidence to each other. -/

public meta section

namespace Morew.Elab.DCP.Domain

open Lean Lean.Meta Qq

/-- A guard together with its independent projection from original feasibility. -/
structure Guard where
  /-- The complete, closed guard predicate. -/
  predicate : Expr
  /-- Original feasibility implies this predicate. -/
  included : Expr
  /-- Presentation label retained in diagnostics. -/
  label : Name
  /-- Original named predicate, before structural decomposition. -/
  source : Expr := predicate
  /-- An explicit constraint certificate supplies this complete named row. -/
  manual? : Option Nat := none
  /-- Structural guards of a manually certified row are optional. -/
  required : Bool := true
  deriving Inhabited

/-- An explicit certificate whose domain must cover original feasibility. -/
structure Manual where
  /-- The certificate's own convex domain. -/
  domain : DomainContext
  /-- Its expression or constraint derivation. -/
  derivation : Expr
  /-- Source expression for diagnostics. -/
  source : Expr
  /-- Description of the objective or constraint. -/
  label : MessageData
  deriving Inhabited

/-- The fixed evaluation domain, independent inclusion, and row derivations. -/
structure Result where
  /-- Common convex evaluation domain. -/
  domain : DomainContext
  /-- Original feasibility implies membership in the common domain. -/
  included : Expr
  /-- Successfully certified guards, in input order. -/
  guards : Array (Option Expr)
  /-- The final domain is contained in every explicit certificate's domain. -/
  manualSubsets : Array Expr

-- Both inclusions refer to the original feasible set. Supply all set arguments
-- explicitly so adding a guard does not traverse the accumulated proof again.
private def intersect (session : AnalysisContext) (feasibleSet : Expr) (current : DomainContext)
    (included target convexity membership : Expr) : MetaM (DomainContext × Expr) := do
  let domain ← session.intersectDomain current.domain target
  let included ← mkAppOptM ``Set.subset_inter
    #[none, some current.domain, some target, some feasibleSet, some included, some membership]
  return ({ domain, convexity }, included)

-- A manual domain must contain the independently certified domain. The identity
-- MapsTo obligation gives the evidence checker exactly the same membership facts
-- as a domain check for an atom.
private def manualInclusion (session : AnalysisContext) (input : Expr) (domain : DomainContext)
    (target : Expr) : MetaM (Except Evidence.Failure Expr) := do
  if ← isDefEq target (← mkAppOptM ``Set.univ #[some input]) then
    return .ok (← mkAppM ``Set.subset_univ #[domain.domain])
  let identity ← withLocalDeclD `x input fun x => mkLambdaFVars #[x] x
  let goal ← mkAppM ``Set.MapsTo #[identity, domain.domain, target]
  session.proveWithReason domain goal

-- Project the final intersections in reverse, sharing the common prefix of
-- each subset proof. The first entry in domains is the independent base.
private def manualSubsets (domains : Array Expr) (manuals : Array Manual) : MetaM (Array Expr) := do
  let mut subset ← mkAppM ``Set.Subset.refl #[domains.back!]
  let mut subsets := #[]
  for i in [:manuals.size] do
    let index := manuals.size - i - 1
    let args := #[none, some domains[index]!, some manuals[index]!.domain.domain]
    let right ← mkAppOptM ``Set.inter_subset_right args
    subsets := subsets.push (← mkAppM ``Set.Subset.trans #[subset, right])
    let left ← mkAppOptM ``Set.inter_subset_left args
    subset ← mkAppM ``Set.Subset.trans #[subset, left]
  return subsets.reverse

/-- Collect affine guards on the whole space, check all manual inclusions
against one common base, then certify the remaining rows on the fixed domain. -/
def infer (session : AnalysisContext) (input feasible : Expr)
    (guards : Array Guard) (manuals : Array Manual)
    (supplied? : Option (DomainContext × Expr) := none) : MetaM (Except Expr.Error Result) := do
  -- Parent instances in the local context can shadow the selected algebra.
  let semiring := q(inferInstance : Semiring ℝ)
  let group ← synthInstance (← mkAppM ``AddCommGroup #[input])
  let monoid ← mkAppOptM ``AddCommGroup.toAddCommMonoid #[some input, some group]
  let module ← synthInstance (← mkAppOptM ``_root_.Module
    #[some q(ℝ), some input, some semiring, some monoid])
  let smul ← mkProjection module `toSMul
  let convexArgs := #[some q(ℝ), some input, some semiring,
    some q(inferInstance : PartialOrder ℝ), some monoid, some smul]
  let univ : DomainContext := {
    domain := ← mkAppOptM ``Set.univ #[some input]
    convexity := ← mkAppOptM ``convex_univ convexArgs }
  let restrict ← mkAppOptM ``Morew.DCP.ConstraintDerivation.restrict
    #[some input, some group, some module, some univ.domain]
  let onSubset := fun (domain : DomainContext) predicate proof => do
    let subset ← mkAppM ``Set.subset_univ #[domain.domain]
    return mkAppN restrict #[domain.domain, predicate, proof, subset, domain.convexity]
  let intersectConvex := fun (a b : DomainContext) =>
    mkAppOptM ``Convex.inter
      (convexArgs ++ #[some a.domain, some b.domain, some a.convexity, some b.convexity])

  -- Defer non-affine guards. No objective or nonlinear expression is checked
  -- while deciding which facts may enter the evaluation domain.
  let mut primitive := #[]
  for guard in guards do
    let proof? ← if guard.manual?.isSome then pure none else do
      pure (← session.deriveConstraint guard.predicate univ (affineOnly := true)).toOption
    if ← session.exhausted then return .error (← session.limitError guard.source)
    primitive := primitive.push proof?
  let feasibleSet ← mkAppM ``Set.ofPred #[feasible]
  let mut current := univ
  let mut included ← mkAppM ``Set.subset_univ #[feasibleSet]
  if let some (supplied, membership) := supplied? then
    (current, included) ← intersect session feasibleSet current included supplied.domain
      (← intersectConvex current supplied) membership
  for guard in guards, proof? in primitive do
    let some proof := proof? | continue
    let target ← mkAppM ``Set.ofPred #[guard.predicate]
    let restricted ← onSubset current guard.predicate proof
    let convex ← mkAppM ``Morew.DCP.ConstraintDerivation.sound #[restricted]
    (current, included) ← intersect session feasibleSet current included target convex guard.included

  -- Check every manual domain before adjoining any of them.
  let mut memberships := #[]
  for manual in manuals do
    -- An explicit inclusion also works for an opaque domain with no recognizable guards.
    if let some (supplied, membership) := supplied? then
      if ← isDefEq supplied.domain manual.domain.domain then
        memberships := memberships.push membership
        continue
    match ← manualInclusion session input current manual.domain.domain with
    | .ok subset =>
      let membership ← mkAppOptM ``Set.Subset.trans #[none, some feasibleSet, some current.domain,
        some manual.domain.domain, some included, some subset]
      memberships := memberships.push membership
    | .error failure =>
      let obligation := m!"could not prove original feasibility implies membership in " ++
        m!"the supplied domain {manual.domain.domain}"
      let reason := match failure with
        | .unavailable => obligation
        | failure => m!"{obligation}\nDCP analysis {session.evidenceFailure failure}."
      return .error {
        expression := manual.source
        reason := ← addMessageContext m!"{manual.label}: {reason}" }
  let mut domains := #[current.domain]
  for manual in manuals, membership in memberships do
    (current, included) ← intersect session feasibleSet current included manual.domain.domain
      (← intersectConvex current manual.domain) membership
    domains := domains.push current.domain
  let subsets ← manualSubsets domains manuals

  let mut checked := #[]
  for guard in guards, proof? in primitive do
    if let some index := guard.manual? then
      let proof ← mkAppM ``Morew.DCP.ConstraintDerivation.restrict
        #[manuals[index]!.derivation, subsets[index]!, current.convexity]
      checked := checked.push (some proof)
    else if !guard.required then
      checked := checked.push none
    else if let some proof := proof? then
      checked := checked.push (some (← onSubset current guard.predicate proof))
    else
      match ← session.deriveConstraint guard.predicate current with
      | .ok proof => checked := checked.push (some proof)
      | .error error =>
        let hint := if error.reason.hasTag (· == `morew.dcp.domainEvidence) then m!""
          else m!"\nSupply a constraint certificate with `dcp at {guard.label} using ...`."
        return .error {
          expression := guard.source
          reason := ← addMessageContext
            m!"constraint `{guard.label}` ({guard.source}): {error.reason}{hint}" }
  return .ok { domain := current, included, guards := checked, manualSubsets := subsets }

end Morew.Elab.DCP.Domain
