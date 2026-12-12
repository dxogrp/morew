/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.Constraint

/-! Infer a convex evaluation domain from independently certified guards.
Feasibility is used only for inclusion proofs, never to certify a guard's curvature. -/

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
  /-- An explicit constraint certificate supplies this guard after its domain is admitted. -/
  manual? : Option Nat := none
  /-- An admitted manual row can additionally expose its normalized conjuncts. -/
  normalization? : Option Expr := none
  /-- A structural guard is optional once this enclosing guard is certified. -/
  coveredBy? : Option Nat := none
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

private structure Cached where
  proof : Expr
  stage : Nat

/-- The final domain, independent inclusion, and restricted cached guard evidence. -/
structure Result where
  /-- Common convex evaluation domain. -/
  domain : DomainContext
  /-- Original feasibility implies membership in the common domain. -/
  included : Expr
  /-- Successfully certified guards, in input order. -/
  guards : Array (Option Expr)
  /-- The final domain is contained in every explicit certificate's domain. -/
  manualSubsets : Array Expr

private def subsetStep (subset intersection : Expr) : MetaM Expr := do
  let shape := intersection.getAppArgs
  let left ← mkAppOptM ``Set.inter_subset_left #[none, some shape[1]!, some shape[2]!]
  mkAppM ``Set.Subset.trans #[subset, left]

private def subsetAt (domains : Array DomainContext) (stage : Nat) : MetaM Expr := do
  let mut subset ← mkAppM ``Set.Subset.refl #[domains.back!.domain]
  for index in [:(domains.size - 1 - stage)] do
    subset ← subsetStep subset domains[domains.size - 1 - index]!.domain
  return subset

-- Each subset proof extends the preceding proof by one intersection projection.
private def finalSubsets (domains : Array DomainContext) : MetaM (Array Expr) := do
  let mut subset ← mkAppM ``Set.Subset.refl #[domains.back!.domain]
  let mut subsets := #[subset]
  for index in [:domains.size - 1] do
    subset ← subsetStep subset domains[domains.size - 1 - index]!.domain
    subsets := subsets.push subset
  return subsets.reverse

private def intersect (session : AnalysisSession) (input feasible : Expr) (current : DomainContext)
    (included : Expr)
    (target convex membership : Expr) : MetaM (DomainContext × Expr) := do
  let domain ← session.intersectDomain current.domain target
  let included ← withLocalDeclD `point input fun point =>
    withLocalDeclD `feasible (mkApp feasible point) fun hypothesis => do
      let proof ← mkAppM ``And.intro
        #[mkApp2 included point hypothesis, mkApp2 membership point hypothesis]
      mkLambdaFVars #[point, hypothesis] proof
  return ({ domain, convexity := convex }, included)

private def manualInclusion (session : AnalysisSession) (input feasible : Expr)
    (domain : DomainContext) (included target : Expr) : MetaM (Except Evidence.Failure Expr) :=
  withLocalDeclD `point input fun point =>
    withLocalDeclD `feasible (mkApp feasible point) fun hypothesis => do
      let goal ← mkAppM ``Membership.mem #[target, point]
      let facts := #[hypothesis, mkApp2 included point hypothesis]
      match ← session.proveWithReason domain goal facts (point? := some point) with
      | .ok proof => return .ok (← mkLambdaFVars #[point, hypothesis] proof)
      | .error failure => return .error failure

private def admission (input feasible : Expr) (guard : Guard) (proof : Expr) :
    MetaM (Expr × Expr × Expr) := do
  let some normalization := guard.normalization? | return (guard.predicate, guard.included, proof)
  let normalized ← mkAppM ``Morew.DCP.ConstraintDerivation.transport #[proof, normalization]
  let joint ← mkAppM ``Morew.DCP.ConstraintDerivation.and #[proof, normalized]
  let included ← withLocalDeclD `point input fun point =>
    withLocalDeclD `feasible (mkApp feasible point) fun hypothesis => do
      let original := mkApp2 guard.included point hypothesis
      let normalized ← mkAppM ``Iff.mp #[mkApp normalization point, original]
      mkLambdaFVars #[point, hypothesis] (← mkAppM ``And.intro #[original, normalized])
  return ((← inferType joint).getAppArgs.back!, included, joint)

private def guardOrder (guards : Array Guard) : MetaM (Array Nat) := do
  let mut ranked : Array (Nat × Nat) := #[]
  let mut other := #[]
  for index in [:guards.size] do
    let guard := guards[index]!
    if guard.manual?.isSome then
      ranked := ranked.push (0, index)
    else if let some depth ← Constraint.guardDepth? guard.predicate then
      ranked := ranked.push (depth + 1, index)
    else
      other := other.push index
  let ordered := ranked.qsort fun (aDepth, aIndex) (bDepth, bIndex) =>
    aDepth < bDepth || (aDepth == bDepth && aIndex < bIndex)
  return ordered.map (·.2) ++ other

/-- Admit each independently certified guard once, retrying pending guards after progress.
Explicit domain inclusion may inspect original feasibility; curvature checks may not. -/
def infer (session : AnalysisSession) (input feasible : Expr)
    (guards : Array Guard) (manuals : Array Manual) : MetaM (Except Expr.Error Result) := do
  -- Use the selected decision algebra rather than synthesizing its weaker
  -- parent instances separately, since local instances can shadow those parents.
  let semiring := q(inferInstance : Semiring ℝ)
  let group ← synthInstance (← mkAppM ``AddCommGroup #[input])
  let monoid ← mkAppOptM ``AddCommGroup.toAddCommMonoid #[some input, some group]
  let module ← synthInstance (← mkAppOptM ``_root_.Module
    #[some q(ℝ), some input, some semiring, some monoid])
  let smul ← mkProjection module `toSMul
  let convexArgs := #[some q(ℝ), some input, some semiring,
    some q(inferInstance : PartialOrder ℝ), some monoid, some smul]
  let univ ← mkAppOptM ``Set.univ #[some input]
  let convex ← mkAppOptM ``convex_univ convexArgs
  let mut current : DomainContext := { domain := univ, convexity := convex }
  let mut included ← withLocalDeclD `point input fun point =>
    withLocalDeclD `feasible (mkApp feasible point) fun hypothesis =>
      mkLambdaFVars #[point, hypothesis] (mkConst ``True.intro)
  let mut domains := #[current]
  let mut checked : Array (Option Cached) := guards.map fun _ => none
  let mut admitted : Array (Option Cached) := manuals.map fun _ => none
  let mut errors : Array (Option (Nat × Expr.Error)) := guards.map fun _ => none
  let mut manualErrors : Array (Option (Nat × Evidence.Failure)) := manuals.map fun _ => none
  let order ← guardOrder guards
  repeat
    let startSize := domains.size
    for index in [:manuals.size] do
      if admitted[index]!.isSome || (manualErrors[index]!.map (·.1)) == some domains.size then continue
      let manual := manuals[index]!
      let membership ← match ← manualInclusion session input feasible current included
          manual.domain.domain with
        | .ok proof => pure proof
        | .error failure =>
          manualErrors := manualErrors.set! index (some (domains.size, failure))
          continue
      let convex ← mkAppOptM ``Convex.inter
        (convexArgs ++ #[none, none, some current.convexity, some manual.domain.convexity])
      let old := current.domain
      (current, included) ← intersect session input feasible current included manual.domain.domain
        convex membership
      domains := domains.push current
      let subset ← mkAppOptM ``Set.inter_subset_right
        #[none, some old, some manual.domain.domain]
      admitted := admitted.set! index (some ⟨subset, domains.size - 1⟩)
    for index in order do
      if checked[index]!.isSome || (errors[index]!.map (·.1)) == some domains.size then continue
      let guard := guards[index]!
      if guard.coveredBy?.any (fun index => checked[index]!.isSome) then continue
      let result ← match guard.manual? with
        | none => session.deriveConstraint guard.predicate current
        | some manualIndex => do
          let some cached := admitted[manualIndex]! | continue
          let subset ← mkAppM ``Set.Subset.trans
            #[← subsetAt domains cached.stage, cached.proof]
          pure (.ok (← mkAppM ``Morew.DCP.ConstraintDerivation.restrict
            #[manuals[manualIndex]!.derivation, subset, current.convexity]))
      match result with
      | .error error => errors := errors.set! index (some (domains.size, error))
      | .ok proof =>
        checked := checked.set! index (some ⟨proof, domains.size - 1⟩)
        let (predicate, membership, domainProof) ← admission input feasible guard proof
        let target ← mkAppM ``Set.ofPred #[predicate]
        let convex ← mkAppM ``Morew.DCP.ConstraintDerivation.sound #[domainProof]
        (current, included) ← intersect session input feasible current included target convex membership
        domains := domains.push current
    if startSize == domains.size then break
  for index in [:manuals.size] do
    if admitted[index]!.isNone then
      let manual := manuals[index]!
      let obligation := m!"could not prove original feasibility implies membership in " ++
        m!"the supplied domain {manual.domain.domain}"
      let reason := match (manualErrors[index]!.map (·.2)).getD .unavailable with
        | .unavailable => obligation
        | failure => m!"{obligation}\nDCP analysis {session.evidenceFailure failure}."
      return .error {
        expression := manual.source
        reason := ← addMessageContext m!"{manual.label}: {reason}" }
  for index in [:guards.size] do
    if guards[index]!.required && checked[index]!.isNone then
      let guard := guards[index]!
      let reason := (errors[index]!.map (·.2.reason)).getD m!"no constraint derivation was found"
      return .error {
        expression := guard.source
        reason := ← addMessageContext m!"constraint `{guard.label}` ({guard.source}): {reason}\n\
          Supply a constraint certificate with `dcp at {guard.label} using ...`." }
  let finalSubsets ← finalSubsets domains
  let restrict ← mkAppOptM ``Morew.DCP.ConstraintDerivation.restrict
    #[some input, some group, some module]
  -- Supply known domains and predicates without inferring them from growing proofs.
  let restricted := (checked.zip guards).map fun (cached, guard) => cached.map fun cached =>
    mkAppN restrict #[domains[cached.stage]!.domain, current.domain, guard.predicate,
      cached.proof, finalSubsets[cached.stage]!, current.convexity]
  let subsets ← admitted.mapM fun cached => do
    let some cached := cached | throwError "an explicit certificate domain was not admitted"
    mkAppM ``Set.Subset.trans #[finalSubsets[cached.stage]!, cached.proof]
  return .ok { domain := current, included, guards := restricted, manualSubsets := subsets }

end Morew.Elab.DCP.Domain
