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

private def subsetAt (domains : Array DomainContext) (stage : Nat) : MetaM Expr := do
  let mut result ← mkAppM ``Set.Subset.refl #[domains.back!.domain]
  for index in (List.range (domains.size - 1 - stage)).map (domains.size - 1 - ·) do
    let shape := domains[index]!.domain.getAppArgs
    let left ← mkAppOptM ``Set.inter_subset_left
      #[none, some shape[1]!, some shape[2]!]
    result ← mkAppM ``Set.Subset.trans #[result, left]
  return result

private def intersect (input feasible : Expr) (current : DomainContext) (included : Expr)
    (target convex membership : Expr) : MetaM (DomainContext × Expr) := do
  let domain ← mkAppM ``Set.inter #[current.domain, target]
  let included ← withLocalDeclD `point input fun point =>
    withLocalDeclD `feasible (mkApp feasible point) fun hypothesis => do
      let proof ← mkAppM ``And.intro
        #[mkApp2 included point hypothesis, mkApp2 membership point hypothesis]
      mkLambdaFVars #[point, hypothesis] proof
  return ({ domain, convexity := convex }, included)

private def manualInclusion (session : AnalysisSession) (input feasible : Expr)
    (domain : DomainContext) (included target : Expr) : MetaM (Option Expr) :=
  withLocalDeclD `point input fun point =>
    withLocalDeclD `feasible (mkApp feasible point) fun hypothesis => do
      let goal ← mkAppM ``Membership.mem #[target, point]
      let facts := #[hypothesis, mkApp2 included point hypothesis]
      let some proof ← session.prove domain goal facts | return none
      return some (← mkLambdaFVars #[point, hypothesis] proof)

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
  let mut errors : Array (Option Expr.Error) := guards.map fun _ => none
  let mut progress := true
  while progress do
    progress := false
    for index in [:manuals.size] do
      if admitted[index]!.isSome then continue
      let manual := manuals[index]!
      let some membership ← manualInclusion session input feasible current included
          manual.domain.domain | continue
      let convex ← mkAppOptM ``Convex.inter
        (convexArgs ++ #[none, none, some current.convexity, some manual.domain.convexity])
      let old := current.domain
      (current, included) ← intersect input feasible current included manual.domain.domain
        convex membership
      domains := domains.push current
      let subset ← mkAppOptM ``Set.inter_subset_right
        #[none, some old, some manual.domain.domain]
      admitted := admitted.set! index (some ⟨subset, domains.size - 1⟩)
      progress := true
    for index in [:guards.size] do
      if checked[index]!.isSome then continue
      let guard := guards[index]!
      let result ← match guard.manual? with
        | none => session.deriveConstraint guard.predicate current
        | some manualIndex => do
          let some cached := admitted[manualIndex]! | continue
          let subset ← mkAppM ``Set.Subset.trans
            #[← subsetAt domains cached.stage, cached.proof]
          pure (.ok (← mkAppM ``Morew.DCP.ConstraintDerivation.restrict
            #[manuals[manualIndex]!.derivation, subset, current.convexity]))
      match result with
      | .error error => errors := errors.set! index (some error)
      | .ok proof =>
        checked := checked.set! index (some ⟨proof, domains.size - 1⟩)
        let target ← mkAppM ``Set.ofPred #[guard.predicate]
        let convex ← mkAppM ``Morew.DCP.ConstraintDerivation.sound #[proof]
        (current, included) ← intersect input feasible current included target convex guard.included
        domains := domains.push current
        progress := true
  for index in [:manuals.size] do
    if admitted[index]!.isNone then
      let manual := manuals[index]!
      if ← session.exhausted then
        return .error { expression := manual.source, reason := ← addMessageContext m!"{manual.label}: exhausted morew.dcp.maxSearchSteps (limit {session.config.maxSearchSteps}) while proving domain inclusion" }
      return .error {
        expression := manual.source
        reason := ← addMessageContext m!"{manual.label}: could not prove original feasibility implies membership in the supplied domain {manual.domain.domain}" }
  for index in [:guards.size] do
    if guards[index]!.required && checked[index]!.isNone then
      let guard := guards[index]!
      let reason := (errors[index]!.map (·.reason)).getD m!"no constraint derivation was found"
      return .error {
        expression := guard.source
        reason := ← addMessageContext m!"constraint `{guard.label}` ({guard.source}): {reason}" }
  let restricted ← checked.mapM fun cached => cached.mapM fun cached => do
    mkAppM ``Morew.DCP.ConstraintDerivation.restrict
      #[cached.proof, ← subsetAt domains cached.stage, current.convexity]
  let subsets ← admitted.mapM fun cached => do
    let some cached := cached | throwError "an explicit certificate domain was not admitted"
    mkAppM ``Set.Subset.trans #[← subsetAt domains cached.stage, cached.proof]
  return .ok { domain := current, included, guards := restricted, manualSubsets := subsets }

end Morew.Elab.DCP.Domain
