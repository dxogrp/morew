/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.DCP

/-! Terminal DCP composition of scalar, entropy, power, and perspective atoms. -/

@[expose] public section

namespace MorewTest.Reformulation.TerminalDCP

open Morew Morew.DCP
noncomputable section

def lossMinimum :=
  problem (x y : ℝ)
    minimize Fn.huber 1 x + (Fn.klDiv x y) ^ 2
    subject to
      nonnegative : 0 ≤ x
      positive : 0 < y
      budget : Fn.softplus x ≤ y

reformulation certifiedLoss : lossMinimum := by dcp

example : certifiedLoss.dcpForm.data.toProblem = lossMinimum :=
  certifiedLoss.dcpForm.represents

def nativeRelativeEntropyGuard :=
  problem (x y t : ℝ)
    maximize Real.log (Real.sqrt y)
    subject to
      nonnegative : 0 ≤ x
      positive : 0 < y
      upper : t ≥ x * Real.log (x / y)

reformulation certifiedNativeRelativeEntropyGuard : nativeRelativeEntropyGuard := by dcp

example : ConcaveOn (β := ℝ) ℝ {p | nativeRelativeEntropyGuard.feasible p}
    nativeRelativeEntropyGuard.objective :=
  certifiedNativeRelativeEntropyGuard.dcpForm.obj_concaveOn_feasible rfl

def nativeRelativeEntropyTransitiveGuard :=
  problem (x y z t : ℝ)
    maximize Real.log (Real.sqrt y)
    subject to
      nonnegative : 0 ≤ x
      margin : 1 ≤ z
      bridge : z ≤ 2 * y - 1
      upper : t ≥ x * Real.log (x / y)

reformulation certifiedNativeRelativeEntropyTransitiveGuard : nativeRelativeEntropyTransitiveGuard := by
  dcp

example : ConcaveOn (β := ℝ) ℝ {p | nativeRelativeEntropyTransitiveGuard.feasible p}
    nativeRelativeEntropyTransitiveGuard.objective :=
  certifiedNativeRelativeEntropyTransitiveGuard.dcpForm.obj_concaveOn_feasible rfl

def nativeRelativeEntropyCoordinateGuard :=
  problem (x z t : ℝ) (y : Fin 2 → ℝ)
    maximize Real.log (Real.sqrt (y 1))
    subject to
      nonnegative : 0 ≤ x
      margin : 1 ≤ z
      bridge : z ≤ Matrix.vecCons 0 y (2 : Fin 3)
      upper : t ≥ x * Real.log (x / y ⟨1, by decide⟩)

reformulation certifiedNativeRelativeEntropyCoordinateGuard : nativeRelativeEntropyCoordinateGuard := by
  dcp

example : ConcaveOn (β := ℝ) ℝ {p | nativeRelativeEntropyCoordinateGuard.feasible p}
    nativeRelativeEntropyCoordinateGuard.objective :=
  certifiedNativeRelativeEntropyCoordinateGuard.dcpForm.obj_concaveOn_feasible rfl

def nativeRelativeEntropyIndexedGuard (i : Fin 2) :=
  problem (x z t : ℝ) (y : Fin 2 → ℝ)
    maximize Real.log (Real.sqrt (y i))
    subject to
      nonnegative : 0 ≤ x
      margin : 1 ≤ z
      bridge : z ≤ y ⟨i.val, i.isLt⟩
      upper : t ≥ x * Real.log (x / y i)

section
variable (i : Fin 2)

reformulation certifiedNativeRelativeEntropyIndexedGuard : (nativeRelativeEntropyIndexedGuard i) := by
  dcp

example : ConcaveOn (β := ℝ) ℝ {p | (nativeRelativeEntropyIndexedGuard i).feasible p}
    (nativeRelativeEntropyIndexedGuard i).objective :=
  (certifiedNativeRelativeEntropyIndexedGuard.dcpForm i).obj_concaveOn_feasible rfl

end

abbrev SuccessorIndex (n : ℕ) := Fin (n + 1)

def successorIndex {n : ℕ} (i : Fin n) : SuccessorIndex n := i.succ

def nativeRelativeEntropyEmbeddedGuard (n : ℕ) (i : Fin n) :=
  problem (x z t : ℝ) (y : Fin (n + 1) → ℝ)
    maximize Real.log (Real.sqrt (y (successorIndex i)))
    subject to
      nonnegative : 0 ≤ x
      margin : 1 ≤ z
      bridge : z ≤ y ⟨Nat.succ i.val, Nat.succ_lt_succ i.isLt⟩
      upper : t ≥ x * Real.log (x / y (successorIndex i))

section
variable (n : ℕ) (i : Fin n)

reformulation certifiedNativeRelativeEntropyEmbeddedGuard : (nativeRelativeEntropyEmbeddedGuard n i) := by
  dcp

example : (certifiedNativeRelativeEntropyEmbeddedGuard.dcpForm n i).data.toProblem =
    nativeRelativeEntropyEmbeddedGuard n i :=
  (certifiedNativeRelativeEntropyEmbeddedGuard.dcpForm n i).represents

end

def nativeEntropyLosses :=
  problem (x y t : ℝ)
    minimize x * Real.log (x / Real.sqrt (y + 1))
    subject to
      nonnegative : 0 ≤ x
      lower : 0 ≤ y
      upper : t ≥ (x * Real.log (x / (y + 1)) - x + (y + 1)) ^ 2

reformulation certifiedNativeEntropyLosses : nativeEntropyLosses := by dcp

example : certifiedNativeEntropyLosses.dcpForm.data.toProblem = nativeEntropyLosses :=
  certifiedNativeEntropyLosses.dcpForm.represents

def entropyLossBounds (n : ℕ) :=
  problem (x y : Fin n → ℝ) (t : ℝ)
    minimize t
    subject to
      nonnegative : 0 ≤ x
      positive : 0 ≤ (2 : ℕ) • y - 1
      klBound : t ≥ ∑ i, (Fn.klDiv (x i) (y i)) ^ 2
      relativeBound : t ≥ ∑ i, Fn.relEntr (x i) (Real.sqrt (y i))

section
variable (n : ℕ)

reformulation certifiedEntropyLossBounds : (entropyLossBounds n) := by
  dcp

example : (certifiedEntropyLossBounds.dcpForm n).data.toProblem = entropyLossBounds n :=
  (certifiedEntropyLossBounds.dcpForm n).represents

end

def chainedEntropyLossBounds (n : ℕ) :=
  problem (x y z : Fin n → ℝ) (t : ℝ)
    minimize t
    subject to
      nonnegative : 0 ≤ x
      lower : 0 ≤ z - 1
      link : z ≤ 2 * y - 1
      klBound : t ≥ ∑ i, (Fn.klDiv (x i) (y i)) ^ 2
      relativeBound : t ≥ ∑ i, Fn.relEntr (x i) (Real.sqrt (y i))

section
variable (n : ℕ)

reformulation certifiedChainedEntropyLossBounds : (chainedEntropyLossBounds n) := by
  dcp

example : (certifiedChainedEntropyLossBounds.dcpForm n).data.toProblem = chainedEntropyLossBounds n :=
  (certifiedChainedEntropyLossBounds.dcpForm n).represents

end

def indexedEntropyLossBound (n : ℕ) (i : Fin n) :=
  problem (x y v z : Fin n → ℝ) (t : ℝ)
    minimize t
    subject to
      nonnegative : 0 ≤ x
      lower : 1 ≤ z
      bridge : z i ≤ 2 * v i - 1
      link : v ≤ y
      upper : t ≥ x i * Real.log (x i / y i)

section
variable (n : ℕ) (i : Fin n)

reformulation certifiedIndexedEntropyLossBound : (indexedEntropyLossBound n i) := by dcp

example : (certifiedIndexedEntropyLossBound.dcpForm n i).data.toProblem = indexedEntropyLossBound n i :=
  (certifiedIndexedEntropyLossBound.dcpForm n i).represents

end

def shiftedLogUtility (n : ℕ) :=
  problem (x : Fin n → ℝ) (t : ℝ)
    maximize ∑ i, Real.log (Real.sqrt (x i + 1))
    subject to
      nonnegative : 0 ≤ x
      upper : t ≥ ∑ i, Real.log (1 + Real.exp (x i))

section
variable (n : ℕ)

reformulation certifiedShiftedLogUtility : (shiftedLogUtility n) := by dcp

example : (certifiedShiftedLogUtility.dcpForm n).data.toProblem = shiftedLogUtility n :=
  (certifiedShiftedLogUtility.dcpForm n).represents

end

def klSimplex {n : ℕ} (q : Fin n → ℝ) :=
  problem (x : Fin n → ℝ)
    minimize ∑ i, Fn.klDiv (x i) (q i)
    subject to
      nonnegative : 0 ≤ x
      mass : ∑ i, x i = 1

section
variable {n : ℕ} (q : Fin n → ℝ) (hq : ∀ i, 0 < q i)

include hq in
reformulation certifiedKlSimplex : (klSimplex q) := by dcp

example : (certifiedKlSimplex.dcpForm q hq).data.toProblem = klSimplex q :=
  (certifiedKlSimplex.dcpForm q hq).represents

end

def klMatrix {m n : ℕ} (q : Fin m → Fin n → ℝ) :=
  problem (x : Fin m → Fin n → ℝ)
    minimize ∑ i, ∑ j, Fn.klDiv (x i j) (q i j)
    subject to
      nonnegative : 0 ≤ x
      mass : ∑ i, ∑ j, x i j = 1

section
variable {m n : ℕ} (q : Fin m → Fin n → ℝ) (hq : ∀ i j, 0 < q i j)

include hq in
reformulation certifiedKlMatrix : (klMatrix q) := by dcp

example : (certifiedKlMatrix.dcpForm q hq).data.toProblem = klMatrix q :=
  (certifiedKlMatrix.dcpForm q hq).represents

end

def entropyMaximum :=
  problem (x : ℝ)
    maximize Fn.entr x
    subject to
      nonnegative : 0 ≤ x
      minimumEntropy : -1 ≤ Real.negMulLog x

reformulation certifiedEntropy : entropyMaximum := by dcp

example : certifiedEntropy.dcpForm.data.toProblem = entropyMaximum :=
  certifiedEntropy.dcpForm.represents

example : ConcaveOn (β := ℝ) ℝ {x | entropyMaximum.feasible x} entropyMaximum.objective :=
  certifiedEntropy.dcpForm.obj_concaveOn_feasible rfl

example : (0 : ℝ) ∈ certifiedEntropy.dcpForm.data.domain := by
  apply certifiedEntropy.dcpForm.data.feasible_mem_domain
  change certifiedEntropy.dcpForm.data.toProblem.feasible 0
  rw [certifiedEntropy.dcpForm.represents]
  change 0 ≤ (0 : ℝ) ∧ -1 ≤ Real.negMulLog 0
  simp

def vectorEntropy (n : ℕ) :=
  problem (x : Fin n → ℝ)
    maximize ∑ i, Fn.entr (x i)
    subject to
      lower : 1 ≤ x

section
variable (n : ℕ)

reformulation certifiedVectorEntropy : (vectorEntropy n) := by dcp

example : (certifiedVectorEntropy.dcpForm n).data.toProblem = vectorEntropy n :=
  (certifiedVectorEntropy.dcpForm n).represents

def entropyUpperBound :=
  problem (x : Fin n → ℝ)
    maximize ∑ i, Fn.entr (-(x i))
    subject to
      upper : x ≤ -(1 / 2)

reformulation certifiedEntropyUpperBound : (entropyUpperBound n) := by dcp

example : (certifiedEntropyUpperBound.dcpForm n).data.toProblem = entropyUpperBound n :=
  (certifiedEntropyUpperBound.dcpForm n).represents

end

def quadraticOverLinear (n : ℕ) :=
  problem (x : Fin n → ℝ) (y z t : ℝ)
    minimize (∑ i, (x i - 1) ^ 2) / (1 + Real.sqrt y)
    subject to
      nonnegative : 0 ≤ y
      bound : (Real.exp z) ^ 2 / (1 + Real.sqrt y) ≤ t

section
variable (n : ℕ)

reformulation certifiedQuadraticOverLinear : (quadraticOverLinear n) := by dcp

example : (certifiedQuadraticOverLinear.dcpForm n).data.toProblem = quadraticOverLinear n :=
  (certifiedQuadraticOverLinear.dcpForm n).represents

end

open Matrix in
def residualPerspective {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :=
  problem (x : Fin n → ℝ) (scale : ℝ)
    let residual := A *ᵥ x - b
    minimize (residual ⬝ᵥ residual) / scale
    subject to
      scaleLower : 1 ≤ scale

section
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

reformulation certifiedResidualPerspective : (residualPerspective A b) := by dcp

example : (certifiedResidualPerspective.dcpForm A b).data.toProblem = residualPerspective A b :=
  (certifiedResidualPerspective.dcpForm A b).represents

end

def powerAndReciprocal :=
  problem (x y : ℝ)
    minimize Real.rpow (Real.exp x) (3 / 2) + (1 + Real.sqrt y)⁻¹
    subject to
      nonnegative : 0 ≤ y

reformulation certifiedPowerAndReciprocal : powerAndReciprocal := by dcp

example : certifiedPowerAndReciprocal.dcpForm.data.toProblem = powerAndReciprocal :=
  certifiedPowerAndReciprocal.dcpForm.represents

def fractionalDenominators :=
  problem (x y z : ℝ)
    minimize 1 / Real.rpow x (1 / 3) + z ^ 2 / y ^ (1 / 2 : ℝ)
    subject to
      firstLower : 1 ≤ x
      secondPositive : 0 < y

reformulation certifiedFractionalDenominators : fractionalDenominators := by dcp

example : certifiedFractionalDenominators.dcpForm.data.toProblem = fractionalDenominators :=
  certifiedFractionalDenominators.dcpForm.represents

def weightedMean (α : ℝ) :=
  problem (x y : ℝ)
    maximize Real.log (1 + Real.rpow (Real.sqrt x) α * Real.sqrt y ^ (1 - α))
    subject to
      firstDomain : 0 ≤ x
      secondDomain : 0 ≤ y

section
variable (α : ℝ) (hα : 0 < α ∧ α < 1)

include hα in
reformulation certifiedWeightedMean : (weightedMean α) := by dcp

example : (certifiedWeightedMean.dcpForm α hα).data.toProblem = weightedMean α :=
  (certifiedWeightedMean.dcpForm α hα).represents

end

reformulation certifiedNumericWeightedMean : (weightedMean (1 / 3)) := by dcp

example : certifiedNumericWeightedMean.dcpForm.data.toProblem = weightedMean (1 / 3) :=
  certifiedNumericWeightedMean.dcpForm.represents

def scaledCoordinateUtility (n : ℕ) (α scale : ℝ) :=
  problem (x y : Fin n → ℝ)
    maximize ∑ i, Real.log (Real.rpow (1 + x i) α * (y i / scale) ^ (1 - α))
    subject to
      firstLower : 0 ≤ x
      secondLower : 1 ≤ y

section
variable (n : ℕ) (α scale : ℝ) (positiveWeight : 0 < α) (weightUpperBound : α < 1)
  (scalePositive : 0 < scale)

include positiveWeight weightUpperBound scalePositive in
reformulation certifiedScaledCoordinateUtility : (scaledCoordinateUtility n α scale) := by dcp

example : (certifiedScaledCoordinateUtility.dcpForm n α scale
      positiveWeight weightUpperBound scalePositive).data.toProblem = scaledCoordinateUtility n α scale :=
  (certifiedScaledCoordinateUtility.dcpForm n α scale
    positiveWeight weightUpperBound scalePositive).represents

end

def subsetUtility (n : ℕ) (s : Finset (Fin n)) :=
  problem (x y : Fin n → ℝ)
    maximize Real.log (1 + ∑ i ∈ s, x i ^ (1 / 3 : ℝ) * y i ^ (1 - 1 / 3 : ℝ))
    subject to
      firstLower : ∀ i ∈ s, 0 ≤ x i
      secondLower : ∀ i ∈ s, 0 ≤ y i

section
variable (n : ℕ) (s : Finset (Fin n))

reformulation certifiedSubsetUtility : (subsetUtility n s) := by dcp

example : (certifiedSubsetUtility.dcpForm n s).data.toProblem = subsetUtility n s :=
  (certifiedSubsetUtility.dcpForm n s).represents

end

end
end MorewTest.Reformulation.TerminalDCP
