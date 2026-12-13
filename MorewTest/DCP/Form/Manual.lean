/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import MorewTest.DCP.Form.Support

/-! Manual objective and constraint certificates on their own evaluation domains. -/

namespace MorewTest.DCP.Form

open Morew Morew.DCP
open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open MorewTest

noncomputable section

private def hiddenBound (x : ℝ) : Prop := 1 ≤ x

run_elab do
  assertFailure (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => hiddenBound x⟩))
  assertFailure (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => letI : LE ℝ := ⟨fun _ _ => True⟩; 1 ≤ x⟩))

-- Manual certificates are checked on their own domains, then restricted by assembly.
private def identityOn (d : CertifiedDomain (fun x : ℝ => 0 ≤ x)) : CertifiedMin (@id ℝ) where
  domain := d.domain
  domain_convex := d.domain_convex
  derivation := (Derivation.affine d.domain_convex (AffineMap.id ℝ ℝ)).weaken .affineConvex

-- A supplied domain can be opaque to automatic evidence discovery.
run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ ℝ from ⟨id, fun x => 0 ≤ x⟩))
  let presentation ← presentationFor source
  let objective ← Affine.elaborate (← `(identityOn))
  forallTelescope (← inferType objective) fun args _ => do
    let manual := mkApp objective args[0]!
    rejectForm presentation { objective? := some manual }
    discard <| requireForm presentation { objective? := some manual, domain? := some args[0]! }

private def manualObjective : CertifiedMax Real.log where
  domain := Set.Ioi 0
  domain_convex := convex_Ioi 0
  derivation := .atom Atoms.log

run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => x ∈ Set.Ioc 0 2⟩))
  let presentation ← presentationFor source .maximize
  let objective ← Affine.elaborate (← `(manualObjective))
  let type ← mkAppM ``PartialOrder #[mkConst ``Real]
  withLocalDecl `foreignOrder .instImplicit type fun _ => do
    discard <| requireForm presentation { objective? := some objective }

private def manualMinObjective : CertifiedMin (fun x : ℝ => -Real.log x) where
  domain := Set.Ioi 0
  domain_convex := convex_Ioi 0
  derivation := (Derivation.atom Atoms.log).neg

private def manualBound : CertifiedConstraint (fun x : ℝ => x ≤ 3) where
  domain := Set.Ici 0
  domain_convex := convex_Ici 0
  derivation := .le
    ((Derivation.affine (convex_Ici 0) (AffineMap.id ℝ ℝ)).weaken .affineConvex)
    ((Derivation.const (convex_Ici 0) 3).weaken
      (.trans .constantAffine .affineConcave))

private def narrowObjective : CertifiedMax Real.log where
  domain := Set.Ioi 1
  domain_convex := convex_Ioi 1
  derivation := (Derivation.atom Atoms.log).restrict
    (fun _ hx => zero_lt_one.trans hx) (convex_Ioi 1)

private def strictSqrtObjective : CertifiedMax Real.sqrt where
  domain := Set.Ioi 0
  domain_convex := convex_Ioi 0
  derivation := (Derivation.atom Atoms.sqrt).restrict Set.Ioi_subset_Ici_self (convex_Ioi 0)

run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => 1 ≤ x ∧ x ≤ 3⟩))
  let rows ← #[← `(fun x : ℝ => 1 ≤ x), ← `(fun x : ℝ => x ≤ 3)].mapM Affine.elaborate
  let presentation ← presentationFor source .maximize (some rows)
  let objective ← Affine.elaborate (← `(manualObjective))
  let bound ← Affine.elaborate (← `(manualBound))
  discard <| requireForm presentation { objective? := some objective, constraints := #[none, some bound] }
  let minimum ← Affine.elaborate (← `(show Problem ℝ ℝ from
    ⟨fun x => -Real.log x, fun x => 1 ≤ x ∧ x ≤ 3⟩))
  discard <| requireForm (← presentationFor minimum .minimize (some rows))
    { objective? := some (← Affine.elaborate (← `(manualMinObjective))),
      constraints := #[none, some bound] }
  rejectForm presentation { objective? := some (← Affine.elaborate (← `(narrowObjective))) }
  rejectForm { presentation with sense := .minimize } { objective? := some objective }
  rejectForm { presentation with objective := ← Affine.elaborate (← `(fun x : ℝ => Real.log x + 1)) }
    { objective? := some objective }
  rejectForm presentation { objective? := some bound }
  rejectForm presentation { constraints := #[some bound, none] }
  rejectForm presentation { constraints := #[some bound] }
  let unknown ← mkFreshExprMVar (← inferType objective)
  rejectForm presentation { objective? := some unknown }
  unless !(← unknown.mvarId!.isAssigned) do
    throwError "form assembly assigned an unresolved manual certificate"
  rejectForm (← presentationFor (← Affine.elaborate (← `(sqrtProblem))) .maximize)
    { objective? := some (← Affine.elaborate (← `(strictSqrtObjective))) }

-- Manual certificates retain their scalar-action instance even for constant objectives.
run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ ℝ from ⟨fun _ => 1, fun _ => True⟩))
  let presentation ← presentationFor source
  let (canonicalGroup, canonicalModule) ← Morew.Elab.Affine.Space.canonicalSpace (mkConst ``Real)
  withLocalDecl `foreignModule .instImplicit (← inferType canonicalModule) fun foreignModule => do
    let type ← mkAppOptM ``CertifiedMin #[some (mkConst ``Real), some canonicalGroup,
      some foreignModule, some presentation.objective]
    withLocalDeclD `certificate type fun certificate => do
      unless (← inferType certificate).containsFVar foreignModule.fvarId! do
        throwError "manual algebra regression did not retain the nonstandard module"
      rejectForm presentation { objective? := some certificate }

private def groupedCertificate : CertifiedConstraint (fun x : ℝ => 0 ≤ x ∧ x ≤ 3) where
  domain := Set.univ
  domain_convex := convex_univ
  derivation := .convexSet (by
    change Convex ℝ (Set.univ ∩ Set.Icc (0 : ℝ) 3)
    exact convex_univ.inter (convex_Icc 0 3))

run_elab do
  let presentation ← presentationFor (← Affine.elaborate (← `(boundedProblem)))
  discard <| requireForm presentation
    { constraints := #[some (← Affine.elaborate (← `(groupedCertificate)))] }

-- A manual row still supplies its affine guards. Exhaustion cannot silently drop them.
run_elab do
  let presentation ← presentationFor (mkConst ``boundedProblem)
  let objective ← Affine.elaborate (← `(show CertifiedMin (fun x : ℝ => x ^ 2) from
    ⟨Set.univ, convex_univ, .atom Atoms.square⟩))
  let manual : ManualCertificates :=
    { objective? := some objective, constraints := #[some (mkConst ``groupedCertificate)] }
  let session ← AnalysisContext.create
  let .ok _ ← session.decomposeConstraint presentation.constraints[0]!.predicate
    | throwError "could not measure row decomposition"
  let maxWork := session.config.maxWork - (← session.remaining)
  let before ← getMCtx
  let .error error ← buildForm presentation manual (some { maxWork })
    | throwError "manual certificates hid exhaustion during guard admission"
  assertExprMVarStateUnchanged before "guard admission at exhaustion"
  unless error.reason.hasTag (· == `morew.dcp.stepLimit) do
    throwError "lost the work limit failure: {error.reason}"
  discard <| requireForm presentation manual

private def groupedInterval (x : ℝ) : Prop := x ∈ Set.Icc 1 4 ∧ Real.log x = Real.log x

private def intervalCertificate : CertifiedConstraint groupedInterval where
  domain := Set.univ
  domain_convex := convex_univ
  derivation := .convexSet (by
    have same : {x | groupedInterval x} = Set.Icc (1 : ℝ) 4 := by ext x; simp [groupedInterval]
    rw [same, Set.univ_inter]
    exact convex_Icc _ _)

run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => x ∈ Set.Icc 1 4 ∧ Real.log x = Real.log x⟩))
  let certificate ← Affine.elaborate (← `(intervalCertificate))
  discard <| requireForm (← presentationFor source .maximize) { constraints := #[some certificate] }

-- A supplied certificate can retain a complete named predicate outside automatic syntax.
private def hiddenBoundCertificate : CertifiedConstraint hiddenBound where
  domain := Set.univ
  domain_convex := convex_univ
  derivation := .le
    ((Derivation.const convex_univ 1).weaken (.trans .constantAffine .affineConvex))
    ((Derivation.affine convex_univ (AffineMap.id ℝ ℝ)).weaken .affineConcave)

run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => 1 ≤ x ∧ hiddenBound x⟩))
  let rows ← #[← `(fun x : ℝ => 1 ≤ x), ← `(fun x : ℝ => hiddenBound x)].mapM Affine.elaborate
  let presentation ← presentationFor source .maximize (some rows)
  let certificate ← Affine.elaborate (← `(hiddenBoundCertificate))
  discard <| requireForm presentation { constraints := #[none, some certificate] }

end

end MorewTest.DCP.Form
