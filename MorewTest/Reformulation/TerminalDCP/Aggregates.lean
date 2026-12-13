/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.DCP

/-! Terminal DCP certificates for vector norms, finite extrema, and risk functions. -/

@[expose] public section

namespace MorewTest.Reformulation.TerminalDCP

open Morew Matrix

noncomputable section

-- A fixed dimension must not force evaluation of the finite sum.
def largeSelfDot := problem (x : Fin 500 → ℝ) minimize x ⬝ᵥ x

reformulation certifiedLargeSelfDot : largeSelfDot := by dcp

section
variable (d : DCP.Derivation Set.univ .convex (fun x : Fin 500 → ℝ => x ⬝ᵥ x))

reformulation suppliedLargeSelfDot : largeSelfDot := by
  dcp using by exact ⟨Set.univ, convex_univ, d⟩

end

-- Reduction of an empty block should leave the outer sum symbolic.
def sumWithEmptyBlock := problem (x : Fin 500 → ℝ)
  minimize ∑ i, (x i ^ 2 + ∑ _j : Fin 0, x i)

section
variable (d : DCP.Derivation Set.univ .convex (fun x : Fin 500 → ℝ => ∑ i, (x i ^ 2 + 0)))

reformulation suppliedSumWithEmptyBlock : sumWithEmptyBlock := by
  dcp using ⟨Set.univ, convex_univ, d⟩

variable (u : DCP.Derivation Set.univ .convex sumWithEmptyBlock.objective)

reformulation suppliedProjectedSum : sumWithEmptyBlock := by
  dcp using ⟨Set.univ, convex_univ, u⟩

end

def largeMaxSum := problem (x : Fin 500 → ℝ) maximize ∑ i, -(x i ^ 2)

reformulation certifiedLargeMaxSum : largeMaxSum := by dcp

def boundedLeastSquares := problem (x : Fin 500 → ℝ)
  minimize ∑ i, (x i - 1) ^ 2
  subject to
    upper : ∑ i, x i ^ 2 ≤ 100

reformulation certifiedLeastSquaresEpigraph : boundedLeastSquares := by
  epigraph t
  dcp

-- Both named certificates refer to the projected epigraph data.
section
variable (f : DCP.CertifiedDomain boundedLeastSquares.epigraph.feasible)
  (d : DCP.ConstraintDerivation Set.univ
    (fun p : (Fin 500 → ℝ) × ℝ => boundedLeastSquares.objective p.1 ≤ p.2))

def leastSquaresRow : DCP.CertifiedConstraint
    (fun p : (Fin 500 → ℝ) × ℝ => boundedLeastSquares.objective p.1 ≤ p.2) :=
  ⟨Set.univ, convex_univ, d⟩

reformulation namedLeastSquaresEpigraph : boundedLeastSquares := by
  epigraph t as objective_bound
  dcp (domain := f) at objective_bound using leastSquaresRow d

end

def residualNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :=
  problem (x : Fin n → ℝ)
    minimize ‖WithLp.toLp 2 (A *ᵥ x - b)‖

section
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

reformulation certifiedResidualNorm : (residualNorm A b) := by dcp

example : (certifiedResidualNorm.dcpForm A b).data.toProblem = residualNorm A b :=
  (certifiedResidualNorm.dcpForm A b).represents

end

def mixedNorm :=
  problem (x y : ℝ)
    minimize Fn.norm2 ![x ^ 2, -(y ^ 2)]

reformulation certifiedMixedNorm : mixedNorm := by dcp

example : certifiedMixedNorm.dcpForm.data.toProblem = mixedNorm :=
  certifiedMixedNorm.dcpForm.represents

def supportedMinimum {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) :=
  problem (x : Fin n → ℝ)
    maximize Real.log (s.inf' hs (fun i => Real.sqrt (x i)))
    subject to
      lower : ∀ i ∈ s, 0 < x i

def supportedMaximum {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) :=
  problem (x : Fin n → ℝ)
    minimize s.sup' hs (fun i => -Real.log (x i))
    subject to
      lower : ∀ i ∈ s, 0 < x i

section
variable {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)

reformulation certifiedSupportedMinimum : (supportedMinimum s hs) := by dcp
reformulation certifiedSupportedMaximum : (supportedMaximum s hs) := by dcp

example : (certifiedSupportedMinimum.dcpForm s hs).data.toProblem = supportedMinimum s hs :=
  (certifiedSupportedMinimum.dcpForm s hs).represents

example : (certifiedSupportedMaximum.dcpForm s hs).data.toProblem = supportedMaximum s hs :=
  (certifiedSupportedMaximum.dcpForm s hs).represents

variable (b : Fin n → ℝ)

def worstLoss :=
  problem (x : Fin n → ℝ)
    minimize (s.sup' hs (fun i => (x i - b i) ^ 2)) ^ 2

reformulation certifiedWorstLoss : (worstLoss s hs b) := by dcp

example : (certifiedWorstLoss.dcpForm s hs b).data.toProblem = worstLoss s hs b :=
  (certifiedWorstLoss.dcpForm s hs b).represents

end

section
variable (s : Finset (Fin 2)) (baseline : (1 : Fin 2) ∈ s)

def scenarioPenalty :=
  problem (x : ℝ)
    minimize (s.sup' ⟨1, baseline⟩ ![x ^ 2 - 1, 0]) ^ 2

reformulation certifiedScenarioPenalty : (scenarioPenalty s baseline) := by dcp

example : (certifiedScenarioPenalty.dcpForm s baseline).data.toProblem =
    scenarioPenalty s baseline :=
  (certifiedScenarioPenalty.dcpForm s baseline).represents

end

def largestResiduals {n : ℕ} (k : ℕ) (b : Fin n → ℝ) :=
  problem (x : Fin n → ℝ)
    minimize Fn.sumLargest k (fun i => (x i - b i) ^ 2)

def tailRisk {n : ℕ} (β : ℝ) (b : Fin n → ℝ) :=
  problem (x : Fin n → ℝ)
    minimize Fn.cvar β (fun i => max (x i - b i) (2 * x i + b i))

def squaredTailRisk {n : ℕ} (β : ℝ) (b : Fin n → ℝ) :=
  problem (x : Fin n → ℝ)
    minimize (Fn.cvar β (fun i => (x i - b i) ^ 2)) ^ 2

def meanBudget :=
  problem (x : Fin 3 → ℝ)
    minimize Fn.norm2 x
    subject to
      budget : Fn.cvar 0 x = 1

reformulation certifiedMeanBudget : meanBudget := by dcp

example : certifiedMeanBudget.dcpForm.data.toProblem = meanBudget :=
  certifiedMeanBudget.dcpForm.represents

section
variable (n : ℕ)

def fullSampleBudget :=
  problem (x : Fin n → ℝ)
    minimize Fn.norm2 x
    subject to
      budget : Fn.sumLargest n x = 1

reformulation certifiedFullSampleBudget : (fullSampleBudget n) := by dcp

example : (certifiedFullSampleBudget.dcpForm n).data.toProblem = fullSampleBudget n :=
  (certifiedFullSampleBudget.dcpForm n).represents

end

section
variable {n : ℕ} (k : ℕ) (β : ℝ) (b : Fin n → ℝ)

reformulation certifiedLargestResiduals : (largestResiduals k b) := by dcp

variable (hn : 0 < n) (hβ : 0 ≤ β ∧ β < 1)

include hn hβ in
reformulation certifiedTailRisk : (tailRisk β b) := by dcp

include hn hβ in
reformulation certifiedSquaredTailRisk : (squaredTailRisk β b) := by dcp

example : (certifiedLargestResiduals.dcpForm k b).data.toProblem = largestResiduals k b :=
  (certifiedLargestResiduals.dcpForm k b).represents

example : (certifiedTailRisk.dcpForm β b hn hβ).data.toProblem = tailRisk β b :=
  (certifiedTailRisk.dcpForm β b hn hβ).represents

example : (certifiedSquaredTailRisk.dcpForm β b hn hβ).data.toProblem = squaredTailRisk β b :=
  (certifiedSquaredTailRisk.dcpForm β b hn hβ).represents

end

def logarithmicMean (n : ℕ) :=
  problem (x : Fin n → ℝ)
    maximize Real.log (Fn.geoMean x)
    subject to
      positive : ∀ i, 0 < x i

def listedResourceUtility :=
  problem (x : Fin 6 → ℝ)
    maximize Real.log (Fn.geoMean
      ![Real.sqrt (x 0 + 1), Real.sqrt (x 1 + 1), Real.sqrt (x 2 + 1),
        Real.sqrt (x 3 + 1), Real.sqrt (x 4 + 1), Real.sqrt (x 5 + 1)])
    subject to
      capacity : ∑ i, x i ≤ 30
      nonnegative : ∀ i, 0 ≤ x i

reformulation certifiedListedResourceUtility : listedResourceUtility := by dcp

example : certifiedListedResourceUtility.dcpForm.data.toProblem = listedResourceUtility :=
  certifiedListedResourceUtility.dcpForm.represents

def inverseProduct (n : ℕ) :=
  problem (x : Fin n → ℝ)
    minimize Fn.invProd (fun i => 1 + Real.sqrt (x i))
    subject to
      nonnegative : ∀ i, 0 ≤ x i

def balancedMean :=
  problem (x y : ℝ)
    maximize Real.log (Fn.geoMean ![x + 1, 2 * y + 3, 5 - x - y, 3 - x, 3 - y])
    subject to
      lowerX : 0 ≤ x
      lowerY : 0 ≤ y
      upperX : x ≤ 2
      upperY : y ≤ 2

reformulation certifiedBalancedMean : balancedMean := by dcp

example : certifiedBalancedMean.dcpForm.data.toProblem = balancedMean :=
  certifiedBalancedMean.dcpForm.represents

def balancedInverseProduct (weight : ℝ) :=
  problem (x y : ℝ)
    minimize (Fn.invProd ![1 + Real.sqrt x, 2 + Real.sqrt y, 5 - x - y, 3 - x, 3 - y] * weight) ^ 2
    subject to
      lowerX : 0 ≤ x
      lowerY : 0 ≤ y
      upperX : x ≤ 2
      upperY : y ≤ 2

section
variable (weight : ℝ) (hweight : 0 ≤ weight)

include hweight in
reformulation certifiedBalancedInverseProduct : (balancedInverseProduct weight) := by dcp

example : (certifiedBalancedInverseProduct.dcpForm weight hweight).data.toProblem =
    balancedInverseProduct weight :=
  (certifiedBalancedInverseProduct.dcpForm weight hweight).represents

end

section
variable (weight : ℝ) (nonposWeight : weight ≤ 0)

include nonposWeight in
reformulation certifiedNonposWeightedInverseProduct : (balancedInverseProduct weight) := by dcp

example : (certifiedNonposWeightedInverseProduct.dcpForm weight nonposWeight).data.toProblem =
    balancedInverseProduct weight :=
  (certifiedNonposWeightedInverseProduct.dcpForm weight nonposWeight).represents

end

def balancedWorstScenario :=
  problem (x y : ℝ)
    maximize Real.log ((Finset.univ : Finset (Fin 3)).inf' Finset.univ_nonempty
      ![2 * x + 1, y + 3, 5 - x - y])
    subject to
      first : 0 ≤ x
      second : 0 ≤ y
      budget : x + y ≤ 4

reformulation certifiedBalancedWorstScenario : balancedWorstScenario := by dcp

example : certifiedBalancedWorstScenario.dcpForm.data.toProblem = balancedWorstScenario :=
  certifiedBalancedWorstScenario.dcpForm.represents

section
variable (n : ℕ)

reformulation certifiedLogarithmicMean : (logarithmicMean n) := by dcp
reformulation certifiedInverseProduct : (inverseProduct n) := by dcp

example : (certifiedLogarithmicMean.dcpForm n).data.toProblem = logarithmicMean n :=
  (certifiedLogarithmicMean.dcpForm n).represents

example : (certifiedInverseProduct.dcpForm n).data.toProblem = inverseProduct n :=
  (certifiedInverseProduct.dcpForm n).represents

end

end

end MorewTest.Reformulation.TerminalDCP
