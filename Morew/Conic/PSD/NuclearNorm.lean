/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Matrix.Trace
public import Morew.Fn.Matrix
public import Morew.Conic.PSD

/-!
# Exact semidefinite representation of the nuclear norm

A positive-semidefinite block with two auxiliary diagonal blocks bounds the
nuclear norm by half their combined trace. Matrices constructed from singular
vectors attain the bound.
-/

@[expose] public section

namespace Morew.Conic.Spectral

open Matrix
open scoped RealInnerProductSpace

variable {m n : Nat} (A : Matrix (Fin m) (Fin n) ℝ)

/-- The left symmetric matrix attaining the nuclear-norm epigraph bound. -/
noncomputable def nuclearLeftWitness : SymmMatrix m :=
  SymmMatrix.ofMatrix
    (∑ i : PosSingularIndex A, singularValues A i.val •
      Matrix.vecMulVec (leftSingularVector A i).ofLp (leftSingularVector A i).ofLp)
    (by
      apply Matrix.IsSymm.ext
      intro i j
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm])

/-- The right symmetric matrix attaining the nuclear-norm epigraph bound. -/
noncomputable def nuclearRightWitness : SymmMatrix n :=
  SymmMatrix.ofMatrix
    (∑ i : PosSingularIndex A, singularValues A i.val •
      Matrix.vecMulVec (rightSingularBasis A i.val).ofLp (rightSingularBasis A i.val).ofLp)
    (by
      apply Matrix.IsSymm.ext
      intro i j
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm])

theorem trace_nuclearLeftWitness : (nuclearLeftWitness A).toMatrix.trace = Fn.normNuc A := by
  classical
  change (∑ i : PosSingularIndex A, singularValues A i.val •
    Matrix.vecMulVec (leftSingularVector A i).ofLp (leftSingularVector A i).ofLp).trace = _
  simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
  change (∑ i : PosSingularIndex A,
    singularValues A i.val * ⟪leftSingularVector A i, leftSingularVector A i⟫) = _
  simp only [real_inner_self_eq_norm_sq,
    (leftSingularVector_orthonormal A).norm_eq_one, one_pow, mul_one]
  exact Fn.sum_positive_singularValues A

theorem trace_nuclearRightWitness : (nuclearRightWitness A).toMatrix.trace = Fn.normNuc A := by
  classical
  change (∑ i : PosSingularIndex A, singularValues A i.val •
    Matrix.vecMulVec (rightSingularBasis A i.val).ofLp
      (rightSingularBasis A i.val).ofLp).trace = _
  simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul]
  change (∑ i : PosSingularIndex A,
    singularValues A i.val * ⟪rightSingularBasis A i.val, rightSingularBasis A i.val⟫) = _
  simp only [real_inner_self_eq_norm_sq,
    (rightSingularBasis A).orthonormal.norm_eq_one, one_pow, mul_one]
  exact Fn.sum_positive_singularValues A

theorem nuclearWitness_block_psd :
    (Matrix.fromBlocks (nuclearLeftWitness A).toMatrix A A.transpose
      (nuclearRightWitness A).toMatrix).PosSemidef := by
  classical
  let w (i : PosSingularIndex A) : Fin m ⊕ Fin n → ℝ :=
    Sum.elim (leftSingularVector A i).ofLp (rightSingularBasis A i.val).ofLp
  have heq : Matrix.fromBlocks (nuclearLeftWitness A).toMatrix A A.transpose
      (nuclearRightWitness A).toMatrix =
      ∑ i : PosSingularIndex A, singularValues A i.val • Matrix.vecMulVec (w i) (w i) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [nuclearLeftWitness, w, Matrix.sum_apply, Matrix.vecMulVec_apply]
      | inr j =>
        simpa [w, Matrix.sum_apply, Matrix.vecMulVec_apply] using
          congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M i j)
            (eq_sum_singularValues_smul_vecMulVec A)
    | inr i =>
      cases j with
      | inl j =>
        simpa [w, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm] using
          congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M j i)
            (eq_sum_singularValues_smul_vecMulVec A)
      | inr j => simp [nuclearRightWitness, w, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [heq]
  apply Matrix.posSemidef_sum
  intro i _
  have hw : (Matrix.vecMulVec (w i) (w i)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (w i)
  exact hw.smul (singularValues_nonneg A i.val)

private theorem singular_cross (i : PosSingularIndex A) :
    (leftSingularVector A i).ofLp ⬝ᵥ A *ᵥ (rightSingularBasis A i.val).ofLp =
      singularValues A i.val := by
  rw [dotProduct_comm]
  change ⟪leftSingularVector A i,
    Matrix.toEuclideanLin A (rightSingularBasis A i.val)⟫ = _
  rw [← singularValues_smul_leftSingularVector A i, inner_smul_right,
    real_inner_self_eq_norm_sq, (leftSingularVector_orthonormal A).norm_eq_one]
  ring

/-- Every positive-semidefinite block completion bounds the nuclear norm by
half the sum of its diagonal-block traces. -/
theorem normNuc_le_half_trace {W : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ}
    (hB : (Matrix.fromBlocks W A A.transpose V).PosSemidef) :
    Fn.normNuc A ≤ (W.trace + V.trace) / 2 := by
  classical
  have hW : W.PosSemidef := hB.submatrix Sum.inl
  have hV : V.PosSemidef := hB.submatrix Sum.inr
  have hi (i : PosSingularIndex A) : 2 * singularValues A i.val ≤
      (leftSingularVector A i).ofLp ⬝ᵥ W *ᵥ (leftSingularVector A i).ofLp +
      (rightSingularBasis A i.val).ofLp ⬝ᵥ V *ᵥ (rightSingularBasis A i.val).ofLp := by
    let u := (leftSingularVector A i).ofLp
    let v := (rightSingularBasis A i.val).ofLp
    have h := hB.dotProduct_mulVec_nonneg (Sum.elim u (-v))
    simp only [star_trivial, Matrix.fromBlocks_mulVec, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_neg, sumElim_dotProduct_sumElim,
      dotProduct_add, dotProduct_neg, neg_dotProduct, neg_neg] at h
    rw [Matrix.dotProduct_transpose_mulVec A v u] at h
    have hc : u ⬝ᵥ A *ᵥ v = singularValues A i.val := singular_cross A i
    change 2 * singularValues A i.val ≤ u ⬝ᵥ W *ᵥ u + v ⬝ᵥ V *ᵥ v
    linarith
  have hsum := Finset.sum_le_sum (fun (i : PosSingularIndex A) (_ : i ∈ Finset.univ) => hi i)
  rw [← Finset.mul_sum, Fn.sum_positive_singularValues, Finset.sum_add_distrib] at hsum
  have hl := Matrix.PosSemidef.sum_dotProduct_mulVec_le_trace hW
    (leftSingularVector A) (leftSingularVector_orthonormal A)
  have hr := Matrix.PosSemidef.sum_dotProduct_mulVec_le_trace hV (fun i : PosSingularIndex A =>
    rightSingularBasis A i.val) (rightSingularVector_orthonormal A)
  linarith

/-- The nuclear-norm epigraph uses two auxiliary symmetric matrices and a half-trace bound. -/
theorem normNuc_le_iff (t : ℝ) :
    Fn.normNuc A ≤ t ↔ ∃ W : SymmMatrix m, ∃ V : SymmMatrix n,
      SymmMatrix.fromBlocks W A V ∈ PSD (m + n) ∧
        (W.toMatrix.trace + V.toMatrix.trace) / 2 ≤ t := by
  constructor
  · intro h
    refine ⟨nuclearLeftWitness A, nuclearRightWitness A, ?_, ?_⟩
    · rw [Cone.mem_psd, SymmMatrix.toMatrix_fromBlocks,
        Matrix.posSemidef_fromBlocksFin_iff]
      exact nuclearWitness_block_psd A
    · rw [trace_nuclearLeftWitness, trace_nuclearRightWitness]
      linarith
  · rintro ⟨W, V, hB, ht⟩
    rw [Cone.mem_psd, SymmMatrix.toMatrix_fromBlocks,
      Matrix.posSemidef_fromBlocksFin_iff] at hB
    exact (normNuc_le_half_trace A hB).trans ht

end Morew.Conic.Spectral
