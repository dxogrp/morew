/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Hermitian

/-!
# Thin singular-vector decomposition

The left singular vectors are indexed by positive singular values and form an
orthonormal family. This construction applies to rectangular and rank-deficient
matrices.
-/

@[expose] public section

namespace Matrix

open scoped RealInnerProductSpace

variable {m n : Nat} (A : Matrix (Fin m) (Fin n) ℝ)

/-- The `Fin n → ℝ` adapter to `LinearMap.singularValues`, indexed by the domain dimension. -/
noncomputable def singularValues (i : Fin n) : ℝ := A.toEuclideanLin.singularValues i

/-- The right singular basis is an eigenbasis of the Gram operator. -/
noncomputable def rightSingularBasis : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvectorBasis (by simp)

theorem singularValues_nonneg (i : Fin n) : 0 ≤ singularValues A i :=
  A.toEuclideanLin.singularValues_nonneg i

theorem gram_rightSingularBasis (i : Fin n) :
    (A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin) (rightSingularBasis A i) =
      singularValues A i ^ 2 • rightSingularBasis A i := by
  rw [singularValues, A.toEuclideanLin.sq_singularValues_fin (by simp)]
  rw [rightSingularBasis, LinearMap.IsSymmetric.apply_eigenvectorBasis]
  rfl

theorem inner_images_rightSingularBasis (i j : Fin n) :
    ⟪A.toEuclideanLin (rightSingularBasis A i), A.toEuclideanLin (rightSingularBasis A j)⟫ =
      singularValues A j ^ 2 * (if i = j then 1 else 0) := by
  rw [← LinearMap.adjoint_inner_right]
  change ⟪rightSingularBasis A i,
    (A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin) (rightSingularBasis A j)⟫ = _
  rw [gram_rightSingularBasis, inner_smul_right]
  congr 1
  exact orthonormal_iff_ite.mp (rightSingularBasis A).orthonormal i j

theorem norm_image_rightSingularBasis (i : Fin n) :
    ‖A.toEuclideanLin (rightSingularBasis A i)‖ = singularValues A i := by
  have h := inner_images_rightSingularBasis A i i
  rw [real_inner_self_eq_norm_sq] at h
  simp only [ite_true, mul_one] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (singularValues_nonneg A i)).mp h

/-- Indices of the strictly positive singular values. -/
abbrev PosSingularIndex := {i : Fin n // 0 < singularValues A i}

noncomputable instance : Fintype (PosSingularIndex A) := Fintype.ofFinite _

/-- Normalized images of the positive right singular vectors. -/
noncomputable def leftSingularVector (i : PosSingularIndex A) : EuclideanSpace ℝ (Fin m) :=
  (singularValues A i.val)⁻¹ • A.toEuclideanLin (rightSingularBasis A i.val)

theorem leftSingularVector_orthonormal : Orthonormal ℝ (leftSingularVector A) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [leftSingularVector, leftSingularVector, inner_smul_left, inner_smul_right,
    inner_images_rightSingularBasis]
  by_cases h : i = j
  · subst j
    simp only [ite_true, mul_one, conj_trivial]
    field_simp [ne_of_gt i.property]
  · have hij : i.val ≠ j.val := fun h' => h (Subtype.ext h')
    simp [h, hij]

theorem rightSingularVector_orthonormal :
    Orthonormal ℝ (fun i : PosSingularIndex A => rightSingularBasis A i.val) :=
  (rightSingularBasis A).orthonormal.comp Subtype.val Subtype.val_injective

theorem singularValues_smul_leftSingularVector (i : PosSingularIndex A) :
    singularValues A i.val • leftSingularVector A i = A.toEuclideanLin (rightSingularBasis A i.val) := by
  simp [leftSingularVector, smul_smul, ne_of_gt i.property]

/-- Expand the image of a vector over the positive singular values. -/
theorem toEuclideanLin_eq_sum_singularValues (x : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin x = ∑ i : PosSingularIndex A,
      ⟪rightSingularBasis A i.val, x⟫ •
        (singularValues A i.val • leftSingularVector A i) := by
  classical
  simp_rw [singularValues_smul_leftSingularVector]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => 0 < singularValues A i) (by simp)
    (fun i => ⟪rightSingularBasis A i, x⟫ • A.toEuclideanLin (rightSingularBasis A i))]
  have hexp : A.toEuclideanLin x = ∑ i : Fin n,
      ⟪rightSingularBasis A i, x⟫ • A.toEuclideanLin (rightSingularBasis A i) := by
    conv_lhs => rw [← (rightSingularBasis A).sum_repr x]
    simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply]
  rw [hexp]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  have h : ¬ 0 < singularValues A i := by simpa using hi
  have hz : singularValues A i = 0 :=
    le_antisymm (le_of_not_gt h) (singularValues_nonneg A i)
  have hv : A.toEuclideanLin (rightSingularBasis A i) = 0 := by
    apply norm_eq_zero.mp
    rw [norm_image_rightSingularBasis, hz]
  simp [hv]

/-- Decompose a matrix into outer products weighted by its positive singular values. -/
theorem eq_sum_singularValues_smul_vecMulVec :
    A = ∑ i : PosSingularIndex A,
      singularValues A i.val • Matrix.vecMulVec
        (leftSingularVector A i).ofLp (rightSingularBasis A i.val).ofLp := by
  classical
  apply Matrix.toEuclideanLin.injective
  ext x j
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v j)
    (toEuclideanLin_eq_sum_singularValues A x)
  simpa [Matrix.toLpLin_apply, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
    Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul,
    mul_comm, mul_left_comm, mul_assoc, dotProduct_comm] using h

end Matrix
