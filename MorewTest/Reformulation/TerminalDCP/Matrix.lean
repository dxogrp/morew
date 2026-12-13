/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.DCP

/-! Terminal DCP certificates for affine matrix expressions and matrix domains. -/

@[expose] public section

namespace MorewTest.Reformulation.TerminalDCP

open Morew Matrix

noncomputable section

section
variable {n k : ℕ} (A₀ : Matrix (Fin n) (Fin n) ℝ)
  (A : Fin k → Matrix (Fin n) (Fin n) ℝ)

def largestEigenvalue :=
  problem (x : Fin k → ℝ)
    minimize Fn.lambdaMax (A₀ + ∑ i, x i • A i)
    subject to
      nonnegative : 0 ≤ x
      budget : ∑ i, x i = 1

variable (hn : 0 < n) (h₀ : A₀.IsSymm) (hA : ∀ i, (A i).IsSymm)

include hn h₀ hA in
reformulation certifiedLargestEigenvalue : (largestEigenvalue A₀ A) := by dcp

example : (certifiedLargestEigenvalue.dcpForm A₀ A hn h₀ hA).data.toProblem =
    largestEigenvalue A₀ A :=
  (certifiedLargestEigenvalue.dcpForm A₀ A hn h₀ hA).represents

-- Only the combined matrix is constrained to be positive semidefinite.
def guardedPencil :=
  problem (x : Fin k → ℝ)
    let P := A₀ + ∑ i, x i • A i
    minimize Fn.lambdaMax P - Fn.lambdaMin P
    subject to
      domain : P.PosSemidef

include hn in
reformulation certifiedGuardedPencil : (guardedPencil A₀ A) := by dcp

end

section
variable (s : Finset (Fin 2))

def supportedLogDet :=
  problem (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    maximize ∑ i ∈ s, Fn.logDet (A i)
    subject to
      margin : ∀ j : s, (A j - 1).PosSemidef

reformulation certifiedSupportedLogDet : (supportedLogDet s) := by dcp

end

def smallestEigenvalue :=
  problem (P : Matrix (Fin 3) (Fin 3) ℝ)
    maximize Fn.lambdaMin P
    subject to
      symmetry : P.IsSymm
      normalization : P.trace = 1

reformulation certifiedSmallestEigenvalue : smallestEigenvalue := by dcp

example : certifiedSmallestEigenvalue.dcpForm.data.toProblem = smallestEigenvalue :=
  certifiedSmallestEigenvalue.dcpForm.represents
example : certifiedSmallestEigenvalue.dcpForm.data.sense = .maximize := rfl

section
variable {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)

open scoped Matrix.Norms.L2Operator in
def spectralApproximation :=
  problem (t : ℝ)
    minimize ‖A - t • B‖ ^ 2

reformulation certifiedSpectralApproximation : (spectralApproximation A B) := by dcp

example : (certifiedSpectralApproximation.dcpForm A B).data.toProblem =
    spectralApproximation A B :=
  (certifiedSpectralApproximation.dcpForm A B).represents

end

def matrixCompletion :=
  problem (X : Matrix (Fin 2) (Fin 3) ℝ)
    minimize Fn.normNuc X
    subject to
      first : X 0 0 = 1
      second : X 1 2 = 2

reformulation certifiedMatrixCompletion : matrixCompletion := by dcp

example : certifiedMatrixCompletion.dcpForm.data.toProblem = matrixCompletion :=
  certifiedMatrixCompletion.dcpForm.represents

def matrixFraction :=
  problem (x : Fin 2 → ℝ) (P : SymmMatrix 2)
    minimize Fn.matFrac x P.toMatrix
    subject to
      domain : P.toMatrix.PosDef
      normalization : P.toMatrix.trace = 2
      anchor : x 0 = 1

reformulation certifiedMatrixFraction : matrixFraction := by dcp

example : certifiedMatrixFraction.dcpForm.data.toProblem = matrixFraction :=
  certifiedMatrixFraction.dcpForm.represents
example : IsDCP certifiedMatrixFraction := certifiedMatrixFraction.isDCP
example : GlobalEquiv matrixFraction certifiedMatrixFraction := certifiedMatrixFraction.equiv
example (p : FeasiblePoint certifiedMatrixFraction) :
    (certifiedMatrixFraction.equiv.backward.map p).val = p.val := rfl

def regularizedFraction (penalty : ℝ → ℝ) (ε : ℝ) :=
  problem (x : Fin 2 → ℝ) (P : SymmMatrix 2) (t : ℝ)
    let Q := P.toMatrix + 1
    minimize penalty t + Fn.matFrac x Q
    subject to
      radius : Fn.norm2 x ≤ t
      margin : (Q - ε • 1).PosSemidef

section
variable (a b : Fin 2 → ℝ)

def fixedVectorFraction :=
  problem (P : Matrix (Fin 2) (Fin 2) ℝ)
    minimize Fn.matFrac a P
    subject to
      risk : b ⬝ᵥ (P⁻¹ *ᵥ b) ≤ 1
      normalization : P.trace = 2
      domain : P.PosDef

reformulation certifiedFixedVectorFraction : (fixedVectorFraction a b) := by dcp

example : (certifiedFixedVectorFraction.dcpForm a b).data.toProblem = fixedVectorFraction a b :=
  (certifiedFixedVectorFraction.dcpForm a b).represents

end

-- Inline certificates and stored forms must agree on the algebra of a vector–matrix pair.
def MatrixAlias := Matrix (Fin 2) (Fin 2) ℝ

def reversedFraction :=
  problem (P : MatrixAlias) (x : Fin 2 → ℝ)
    minimize Fn.matFrac x P
    subject to
      domain : Matrix.PosDef P

reformulation certifiedReversedFraction : reversedFraction := by dcp

def aliasedFraction :=
  problem (x : Fin 2 → ℝ) (P : MatrixAlias)
    minimize Fn.matFrac x P
    subject to
      domain : Matrix.PosDef P
      budget : Fn.normNuc P ≤ 2

reformulation certifiedAliasedFraction : aliasedFraction := by
  dcp using ⟨_, DCP.convex_posDef.linear_preimage
    (LinearMap.snd ℝ (Fin 2 → ℝ) (Matrix (Fin 2) (Fin 2) ℝ)), .atom DCP.Atoms.matFrac⟩

example : certifiedAliasedFraction.dcpForm.data.toProblem = aliasedFraction :=
  certifiedAliasedFraction.dcpForm.represents

section
variable (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)

def optimalDesign :=
  problem (w : Fin 3 → ℝ)
    let information := ∑ i, w i • A i
    maximize Fn.logDet information
    subject to
      nonnegative : 0 ≤ w
      budget : ∑ i, w i = 1
      domain : information.PosDef

reformulation certifiedOptimalDesign : (optimalDesign A) := by dcp

example : (certifiedOptimalDesign.dcpForm A).data.toProblem = optimalDesign A :=
  (certifiedOptimalDesign.dcpForm A).represents

end

section
variable (ε : ℝ) (hε : 0 < ε)

abbrev shiftedMatrix (P : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) := P - ε • 1

-- Both native expressions use the positive margin, which follows the fraction row.
def maximumLogDet :=
  problem (x : Fin 2 → ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    maximize Real.log P.det
    subject to
      risk : x ⬝ᵥ (P⁻¹ *ᵥ x) ≤ 1
      anchor : x 0 = 1
      normalization : P.trace = 2
      margin : (shiftedMatrix P ε).PosSemidef

include hε in
reformulation certifiedMaximumLogDet : (maximumLogDet ε) := by dcp

example : (certifiedMaximumLogDet.dcpForm ε hε).data.toProblem = maximumLogDet ε :=
  (certifiedMaximumLogDet.dcpForm ε hε).represents
example (p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ) :
    ((certifiedMaximumLogDet.dcpForm ε hε).data.rows (0 : Fin 4)).predicate p ↔
      p.1 ⬝ᵥ (p.2⁻¹ *ᵥ p.1) ≤ 1 := Iff.rfl

end

end

end MorewTest.Reformulation.TerminalDCP
