/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Matrix.Blocks
public import Morew.Matrix.Triangular
public import Morew.Fn.Matrix

import Morew.Matrix.LDL
import Morew.Matrix.Determinant

/-!
# Exact log-determinant hypographs

A lower triangular factor and scalar exponential bounds describe the
log-determinant hypograph on positive-definite matrices.
-/

public section

namespace Morew.Conic.LogDet

open Matrix

variable {n : Nat}

/-- For positive-definite `X`, a lower triangular matrix satisfies the
semidefinite constraint with diagonal product equal to `det X`. -/
theorem exists_triangular_block {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    ∃ Z : Matrix (Fin n) (Fin n) ℝ,
      Z.IsLowerTriangular ∧ (∀ i, 0 < Z i i) ∧
      (Matrix.fromBlocksFin X Z Z.transpose (Matrix.diagonal (fun i => Z i i))).PosSemidef ∧
      X.det = ∏ i, Z i i := by
  obtain ⟨L, d, hL, hdiag, hd, hfactor⟩ := Matrix.PosDef.exists_ldl hX
  let D := Matrix.diagonal d
  let Z := L * D
  have hD : D.PosDef := Matrix.PosDef.diagonal hd
  let := hD.isUnit.invertible
  have hZdiag : ∀ i, Z i i = d i := by
    intro i
    simp [Z, D, Matrix.mul_diagonal, hdiag]
  have hZ : Z.IsLowerTriangular := hL.mul (Matrix.blockTriangular_diagonal d)
  have hschur : Z * D⁻¹ * Z.transpose = X := by
    simpa only [Z, Matrix.transpose_mul, D, Matrix.diagonal_transpose,
      Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible] using hfactor
  refine ⟨Z, hZ, fun i => hZdiag i ▸ hd i, ?_, ?_⟩
  · simp only [hZdiag]
    rw [Matrix.posSemidef_fromBlocksFin_iff]
    have h := (Matrix.PosDef.fromBlocks₂₂ X Z hD).mpr
      (show (X - Z * D⁻¹ * Z.transpose).PosSemidef by
        rw [hschur, sub_self]
        exact Matrix.PosSemidef.zero)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · simpa only [hZdiag] using Matrix.det_eq_prod_of_ldl hL hdiag hfactor

/-- Positive triangular diagonals and the PSD block force a positive-definite
matrix and bound the product of the diagonal by its determinant. -/
theorem posDef_and_prod_le_det_of_triangular_block
    {X Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsLowerTriangular)
    (hd : ∀ i, 0 < Z i i)
    (hblock : (Matrix.fromBlocksFin X Z Z.transpose
      (Matrix.diagonal (fun i => Z i i))).PosSemidef) :
    X.PosDef ∧ (∏ i, Z i i) ≤ X.det := by
  let D := Matrix.diagonal (fun i => Z i i)
  have hD : D.PosDef := Matrix.PosDef.diagonal hd
  let := hD.isUnit.invertible
  have hprod : 0 < ∏ i, Z i i := Finset.prod_pos fun i _ => hd i
  have hdetZ : Z.det = ∏ i, Z i i := Matrix.det_of_isLowerTriangular Z hZ
  have hunit : IsUnit Z := Z.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr
    (hdetZ ▸ hprod.ne'))
  let Q := Z * D⁻¹ * Z.transpose
  have hQ : Q.PosDef := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).mpr hD.inv
  have hdiff : (X - Q).PosSemidef := by
    apply (Matrix.PosDef.fromBlocks₂₂ X Z hD).mp
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_fromBlocksFin_iff _ _ _ _).mp hblock
  have hX : X.PosDef := by
    simpa only [add_sub_cancel] using hQ.add_posSemidef hdiff
  have hdetQ : Q.det = ∏ i, Z i i := by
    simp only [Q, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
      D, Matrix.det_diagonal, hdetZ, Ring.inverse_eq_inv]
    field_simp
  exact ⟨hX, hdetQ ▸ Matrix.PosDef.det_le_det hQ hdiff⟩

end Morew.Conic.LogDet

namespace Morew.Fn

open Conic.LogDet

/-- The hypograph of the log-determinant is the projection of a semidefinite block
constraint, exponential upper bounds, and a linear inequality. -/
theorem logDet_hypograph_iff {n : Nat} (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (_hn : 0 < n) :
    (X.PosDef ∧ t ≤ Fn.logDet X) ↔
      ∃ z : LowerTriangularEntries n, ∃ u : Fin n → ℝ,
        (Matrix.fromBlocksFin X z.toMatrix z.toMatrix.transpose
          (Matrix.diagonal (fun i => z.toMatrix i i))).PosSemidef ∧
        (∀ i, Real.exp (u i) ≤ z.toMatrix i i) ∧ t ≤ ∑ i, u i := by
  constructor
  · rintro ⟨hX, ht⟩
    obtain ⟨Z, hZ, hd, hblock, hdet⟩ := exists_triangular_block hX
    let z : LowerTriangularEntries n := fun ij => Z ij.1.1 ij.1.2
    have hz : z.toMatrix = Z := LowerTriangularEntries.toMatrix_restrict Z hZ
    refine ⟨z, fun i => Real.log (Z i i), ?_, ?_, ?_⟩
    · simpa only [hz] using hblock
    · intro i
      rw [hz]
      exact (Real.exp_log (hd i)).le
    · change t ≤ Real.log X.det at ht
      rwa [hdet, Real.log_prod (fun i _ => (hd i).ne')] at ht
  · rintro ⟨z, u, hblock, hu, ht⟩
    have hd : ∀ i, 0 < z.toMatrix i i := fun i =>
      (Real.exp_pos (u i)).trans_le (hu i)
    obtain ⟨hX, hdet⟩ := posDef_and_prod_le_det_of_triangular_block
      (LowerTriangularEntries.toMatrix_isLowerTriangular z) hd hblock
    refine ⟨hX, ht.trans ?_⟩
    calc
      ∑ i, u i ≤ ∑ i, Real.log (z.toMatrix i i) :=
        Finset.sum_le_sum fun i _ => (Real.le_log_iff_exp_le (hd i)).mpr (hu i)
      _ = Real.log (∏ i, z.toMatrix i i) :=
        (Real.log_prod (fun i _ => (hd i).ne')).symm
      _ ≤ Fn.logDet X := Real.log_le_log (Finset.prod_pos fun i _ => hd i) hdet

end Morew.Fn
