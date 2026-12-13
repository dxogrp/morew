/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public meta import Lean.Elab.Command
public import Morew.Reformulation.DCP
public import MorewTest.CommandSupport
import MorewTest.DiagnosticsSupport

/-! Invalid explicit evidence and terminal errors roll back declarations and presentations. -/

namespace MorewTest.Reformulation.TerminalDCPFailures

open Morew Morew.DCP
noncomputable section

elab "assert_dcp_atomic% " nested:command : command => do
  let target ← match nested with
    | `(command| reformulation $target:ident : $_source:ident
        $[certificate $_alias:ident]? := by $_steps:reformulationStep*) => pure target
    | `(command| reformulation $target:ident : ($_source:term)
        $[certificate $_alias:ident]? := by $_steps:reformulationStep*) => pure target
    | _ => Lean.throwError "expected a reformulation command"
  let before ← Lean.getEnv
  let name := (← Lean.getCurrNamespace) ++ target.getId
  MorewTest.elabNoNewDeclarations nested fun declaration =>
    m!"failed DCP step leaked declaration {declaration}"
  let after ← Lean.getEnv
  for name in #[name, Lean.mkPrivateName after name] do
    if (Syntax.getProblemView? before name).isNone && (Syntax.getProblemView? after name).isSome ||
        (Syntax.getProblemDisplayView? before name).isNone &&
          (Syntax.getProblemDisplayView? after name).isSome ||
        (Syntax.getProblemPrintPresentation? before name).isNone &&
          (Syntax.getProblemPrintPresentation? after name).isSome then
      Lean.throwError "failed DCP step leaked presentation metadata"

private def minimum :=
  problem (x : ℝ)
    minimize x
    subject to
      bound : 0 ≤ x

private def maximum := problem (x : ℝ) maximize x

private def sine := problem (x : ℝ) minimize Real.exp x + Real.sin x
private def sineCoordinate :=
  problem (x : ℝ) minimize ∑ i : Fin 2, (Real.exp x + ![Real.exp x, Real.sin x] i)
private def exponential := problem (x : ℝ) maximize Real.exp x
private def determinant :=
  problem (P : Matrix (Fin 2) (Fin 2) ℝ)
    minimize Fn.logDet P
    subject to
      positive : P.PosDef
private def squareBound :=
  problem (x y : ℝ)
    minimize x
    subject to
      bound : x ≤ y ^ 2

#guard_error_fragments ["objective", "Real.sin", "unsupported"] in
assert_dcp_atomic%
reformulation unsupportedSine : sine := by dcp

#guard_error_fragments ["objective", "Real.sin", "unsupported"] in
assert_dcp_atomic%
reformulation unsupportedCoordinate : sineCoordinate := by dcp

#guard_error_fragments ["objective", "Real.exp", "expected concave", "proves convex"] in
assert_dcp_atomic%
reformulation wrongExponentialCurvature : exponential := by dcp

#guard_error_fragments ["objective", "Fn.logDet", "expected convex", "proves concave"] in
assert_dcp_atomic%
reformulation wrongLogDetCurvature : determinant := by dcp

#guard_error_fragments ["constraint `bound`", "expected concave", "proves convex"] in
assert_dcp_atomic%
reformulation wrongBoundCurvature : squareBound := by dcp

private def logarithmOfRoot := problem (x : ℝ) maximize Real.log (Real.sqrt x + 1)

#guard_error_fragments ["objective", "missing domain evidence", "0 ≤", "dcp (domain := ...)"] in
assert_dcp_atomic%
reformulation missingRootDomain : logarithmOfRoot := by dcp

-- Both logarithms have guards. Only the second square root lacks one.
private def coordinateRoots :=
  problem (x y : Fin 2 → ℝ)
    maximize ∑ i, (Real.log (x i) + Real.sqrt (y i))
    subject to
      first : 0 < x 0
      second : 0 < x 1
      root : 0 ≤ y 0

#guard_error_fragments ["objective", "missing domain evidence", "0 ≤", "dcp (domain := ...)"] in
assert_dcp_atomic%
reformulation missingCoordinateRoot : coordinateRoots := by dcp

-- Denying a later search step preserves the selected obligation and its source.
open Morew.Elab.DCP in
run_elab do
  let session ← AnalysisSession.create (some { maxSearchSteps := 1 })
  let source := Lean.mkConst ``True
  let nested := Lean.mkConst ``False
  let .error error ← Check.runDerivation session source (do
    unless ← session.spend do Lean.throwError "expected the first search step to succeed"
    if ← session.spend then Lean.throwError "expected the second search step to be denied"
    throwThe Morew.Elab.Expr.Error {
      expression := nested
      reason := .tagged `test.obligation m!"missing domain evidence" })
    | Lean.throwError "expected the derivation to fail"
  unless error.expression == nested && error.reason.hasTag (· == `test.obligation) &&
      (← error.reason.toString).contains "morew.dcp.maxSearchSteps" do
    Lean.throwError "expected the selected obligation and the search limit"

private def logarithmAboveCosh :=
  problem (x y : ℝ)
    maximize Real.log y
    subject to
      bound : Real.cosh x ≤ y

-- A range for the left side of a constraint is local to that expression check.
#guard_error_fragments ["objective", "missing domain evidence", "0 <", "dcp (domain := ...)"] in
assert_dcp_atomic%
reformulation missingCoshRange : logarithmAboveCosh := by dcp

private def logarithmAboveCoshCert : CertifiedMax (fun p : ℝ × ℝ => Real.log p.2) := by
  have convexDomain : Convex ℝ {p : ℝ × ℝ | Real.cosh p.1 ≤ p.2} := by
    simpa only [Set.mem_univ, true_and] using Atoms.cosh.sound.convex_epigraph
  exact ⟨{p | Real.cosh p.1 ≤ p.2}, convexDomain,
    .compAffine Atoms.log (AffineMap.snd (k := ℝ) (P1 := ℝ) (P2 := ℝ))
      convexDomain (fun p hp => (Real.cosh_pos p.1).trans_le hp)⟩

reformulation certifiedLogarithmAboveCosh : logarithmAboveCosh := by
  dcp (domain := ⟨logarithmAboveCoshCert.domain, logarithmAboveCoshCert.domain_convex,
    fun _ h => h⟩) using logarithmAboveCoshCert

example : certifiedLogarithmAboveCosh.dcpForm.data.toProblem = logarithmAboveCosh :=
  certifiedLogarithmAboveCosh.dcpForm.represents

private def huberLoss (threshold : ℝ) :=
  problem (x : ℝ) minimize Fn.huber threshold x

private def logSumExpLoss (n : ℕ) :=
  problem (x : Fin n → ℝ) minimize Fn.logSumExp x

private def quadraticMinimum (Q : Matrix (Fin 2) (Fin 2) ℝ) :=
  problem (x : Fin 2 → ℝ) minimize Fn.quadForm x Q

private def quadraticMaximum (Q : Matrix (Fin 2) (Fin 2) ℝ) :=
  problem (x : Fin 2 → ℝ) maximize Fn.quadForm x Q

section
variable (threshold : ℝ) (n : ℕ) (Q : Matrix (Fin 2) (Fin 2) ℝ)

#guard_error_fragments ["objective", "missing evidence for atom premise", "0 ≤ threshold",
  "dcp using"] in
assert_dcp_atomic%
reformulation missingHuberThreshold : (huberLoss threshold) := by dcp

#guard_error_fragments ["objective", "missing evidence for atom premise", "0 < n"] in
assert_dcp_atomic%
reformulation missingLogSumExpDimension : (logSumExpLoss n) := by dcp

#guard_error_fragments ["objective", "missing evidence for atom premise Q.PosSemidef"] in
assert_dcp_atomic%
reformulation missingPositiveSemidefinite : (quadraticMinimum Q) := by dcp

#guard_error_fragments ["objective", "missing evidence for atom premise (-Q).PosSemidef"] in
assert_dcp_atomic%
reformulation missingNegativeSemidefinite : (quadraticMaximum Q) := by dcp

end

section
variable (s : Finset (Fin 2)) (w : Fin 2 → ℝ)
variable [DecidablePred (fun i => 0 ≤ w i)]

private def filteredPenalty :=
  problem (x : Fin 2 → ℝ)
    minimize (∑ i ∈ s.filter (fun i => 0 ≤ w i), w i * (x i) ^ 2) ^ 2

#guard_error_fragments ["objective", "missing scalar sign evidence", "0 ≤ w i", "dcp using"] in
assert_dcp_atomic%
reformulation missingFilteredSign : (filteredPenalty s w) := by dcp

section
variable (hw : ∀ i ∈ s.filter (fun i => 0 ≤ w i), 0 ≤ w i)

include hw in
reformulation certifiedFilteredPenalty : (filteredPenalty s w) := by dcp

example : (certifiedFilteredPenalty.dcpForm s w hw).data.toProblem = filteredPenalty s w :=
  (certifiedFilteredPenalty.dcpForm s w hw).represents

end
end

private def semidefiniteLogDet :=
  problem (P : Matrix (Fin 2) (Fin 2) ℝ)
    maximize Real.log P.det
    subject to
      weak : P.PosSemidef

#guard_error_fragments ["objective", "PosDef", "dcp (domain := ...)"] in
assert_dcp_atomic%
reformulation missingPositiveDefinite : semidefiniteLogDet := by dcp

private def variableMargin :=
  problem (x : Fin 2 → ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    minimize Fn.matFrac x P
    subject to
      positive : 0 < x 0
      margin : (P - x 0 • 1).PosSemidef

#guard_error_fragments ["objective", "supplied domain"] in
assert_dcp_atomic%
reformulation variableMarginInclusion : variableMargin := by
  dcp using ⟨_, convex_posDef.linear_preimage
    (LinearMap.snd ℝ (Fin 2 → ℝ) (Matrix (Fin 2) (Fin 2) ℝ)), .atom Atoms.matFrac⟩

private def unguardedEigenvalue :=
  problem (P : Matrix (Fin 2) (Fin 2) ℝ) minimize Fn.lambdaMax P

#guard_error_fragments ["objective", "IsSymm"] in
assert_dcp_atomic%
reformulation missingSymmetry : unguardedEigenvalue := by dcp

private def nonlinearMatrix :=
  problem (P : Matrix (Fin 2) (Fin 2) ℝ) minimize Fn.normNuc (P.transpose * P)

#guard_error_fragments ["objective", "matrix composition", "affine"] in
assert_dcp_atomic%
reformulation nonlinearArgument : nonlinearMatrix := by dcp

private def nonlinearMatrixGuard :=
  problem (P : Matrix (Fin 2) (Fin 2) ℝ)
    minimize P.trace
    subject to
      gram : (P.transpose * P).PosSemidef

#guard_error_fragments ["constraint `gram`", "affine", "dcp at gram using"] in
assert_dcp_atomic%
reformulation nonlinearGuard : nonlinearMatrixGuard := by dcp

private def nonnegativeDenominator :=
  problem (x y : ℝ)
    minimize x ^ 2 / y
    subject to
      nonnegative : 0 ≤ y

#guard_error_fragments ["objective", "missing domain evidence"] in
assert_dcp_atomic%
reformulation missingPositiveDenominator : nonnegativeDenominator := by dcp

private def nonnegativePowerDenominator :=
  problem (x y : ℝ)
    minimize x ^ 2 / Real.rpow y (1 / 2)
    subject to
      nonnegative : 0 ≤ y

#guard_error_fragments ["objective", "missing domain evidence"] in
assert_dcp_atomic%
reformulation missingPositivePowerDenominator : nonnegativePowerDenominator := by dcp

open Matrix in
private def distinctDotFactors :=
  problem (x y : Fin 2 → ℝ) (scale : ℝ)
    minimize (x ⬝ᵥ y) / scale
    subject to
      positive : 0 < scale

#guard_error_fragments ["objective"] in
assert_dcp_atomic%
reformulation mixedDotProductQuotient : distinctDotFactors := by dcp

private def nonzeroDenominator :=
  problem (x : ℝ)
    minimize x⁻¹
    subject to
      nonzero : x ≠ 0

#guard_error_fragments ["constraint `nonzero`"] in
assert_dcp_atomic%
reformulation nonconvexReciprocalDomain : nonzeroDenominator := by dcp

private def variableExponent :=
  problem (x p : ℝ)
    minimize Real.rpow x p
    subject to
      nonnegative : 0 ≤ x
      exponentRange : 1 < p

#guard_error_fragments ["objective"] in
assert_dcp_atomic%
reformulation decisionDependentExponent : variableExponent := by dcp

private def variableWeight :=
  problem (x y α : ℝ)
    maximize x ^ α * y ^ (1 - α)
    subject to
      firstDomain : 0 ≤ x
      secondDomain : 0 ≤ y
      positiveWeight : 0 < α
      weightUpperBound : α < 1

#guard_error_fragments ["objective"] in
assert_dcp_atomic%
reformulation decisionDependentWeight : variableWeight := by dcp

private def lower : CertifiedConstraint (fun x : ℝ => 0 ≤ x) :=
  ⟨Set.univ, convex_univ, .convexSet (by
    change Convex ℝ (Set.univ ∩ Set.Ici (0 : ℝ))
    exact convex_univ.inter (convex_Ici 0))⟩

private def narrowLower : CertifiedConstraint (fun x : ℝ => 0 ≤ x) :=
  ⟨Set.Ioi 0, convex_Ioi 0, lower.derivation.restrict (Set.subset_univ _) (convex_Ioi 0)⟩

private def upper : CertifiedConstraint (fun x : ℝ => x ≤ 0) :=
  ⟨Set.univ, convex_univ, .convexSet (by
    change Convex ℝ (Set.univ ∩ Set.Iic (0 : ℝ))
    exact convex_univ.inter (convex_Iic 0))⟩

private def otherSpace : CertifiedConstraint (fun _ : ℝ × ℝ => True) :=
  ⟨Set.univ, convex_univ, .truth convex_univ⟩

private def affine : CertifiedMin (fun x : ℝ => x) :=
  ⟨Set.univ, convex_univ,
    (Derivation.affine convex_univ (AffineMap.id ℝ ℝ)).weaken .affineConvex⟩

private def narrow : CertifiedMin (fun x : ℝ => x) :=
  ⟨Set.Ioi 0, convex_Ioi 0,
    (Derivation.affine (convex_Ioi 0) (AffineMap.id ℝ ℝ)).weaken .affineConvex⟩

#guard_error_fragments ["unknown or stale constraint label", "missing"] in
assert_dcp_atomic%
reformulation unknown : minimum := by
  dcp at missing using lower

#guard_error_fragments ["unknown or stale constraint label", "bound"] in
assert_dcp_atomic%
reformulation stale : minimum := by
  rename bound to renamed
  dcp at bound using lower

#guard_error_fragments ["duplicate", "bound"] in
assert_dcp_atomic%
reformulation duplicate : minimum := by
  dcp at bound using lower
    at bound using lower

#guard_error_fragments ["constraint `renamed`", "CertifiedConstraint"] in
assert_dcp_atomic%
reformulation wrongPredicate : minimum := by
  rename bound to renamed
  dcp at renamed using upper

-- A failed command cannot reserve its name or its generated declarations.
reformulation wrongPredicate : minimum := by
  rename bound to renamed
  dcp at renamed using lower

example : wrongPredicate.dcpForm.data.toProblem = minimum := wrongPredicate.dcpForm.represents

#guard_error_fragments ["CertifiedConstraint"] in
assert_dcp_atomic%
reformulation wrongDecisionSpace : minimum := by
  dcp at bound using otherSpace

#guard_error_fragments ["objective", "CertifiedMax"] in
assert_dcp_atomic%
reformulation wrongSense : maximum := by
  dcp using affine

section
variable (alternate : Module ℝ ℝ)
  (incompatible : @CertifiedMin ℝ inferInstance alternate (fun x => x))

#guard_error_fragments ["CertifiedMin"] in
assert_dcp_atomic%
reformulation wrongModule : minimum := by
  dcp using incompatible

end

#guard_error_fragments ["CertifiedMin"] in
assert_dcp_atomic%
reformulation wrongObjective : minimum := by
  dcp using (⟨Set.univ, convex_univ, .atom Atoms.abs⟩ : CertifiedMin (fun x : ℝ => |x|))

#guard_error_fragments ["objective", "supplied domain", "0 < point", "dcp (domain := ...)"] in
assert_dcp_atomic%
reformulation unprovedDomain : minimum := by
  dcp using narrow

#guard_error_fragments ["constraint `bound`", "supplied domain", "0 < point", "dcp (domain := ...)"] in
assert_dcp_atomic%
reformulation unprovedConstraintDomain : minimum := by
  dcp at bound using narrowLower

#guard_error_fragments ["cannot apply a reformulation step after a terminal step"] in
assert_dcp_atomic%
reformulation lateStep : minimum certificate lateStepAlias := by
  epigraph t
  dcp
  epigraph u

private def collision.dcpForm : Nat := 7

#guard_error_fragments ["collision.dcpForm", "already been declared"] in
assert_dcp_atomic%
reformulation collision : minimum := by dcp

example : collision.dcpForm = 7 := rfl

#guard_error_fragments ["duplicate generated declaration name", "aliasCollision.isDCP"] in
assert_dcp_atomic%
reformulation aliasCollision : minimum certificate aliasCollision.isDCP := by dcp

end
end MorewTest.Reformulation.TerminalDCPFailures
