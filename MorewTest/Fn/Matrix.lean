/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Fn.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Nuclear-norm and quadratic-form identities through the function-layer import. -/

assert_not_imported Morew.Conic.PSD
assert_not_imported Morew.Conic.SecondOrder

namespace MorewTest.Fn.MatrixFunctions

open Morew
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

noncomputable section

example : Fn.normNuc (!![-3] : Matrix (Fin 1) (Fin 1) ℝ) = 3 := by
  rw [Fn.normNuc_singleton]
  norm_num

example :
    (∑ i : Matrix.PosSingularIndex (!![-3] : Matrix (Fin 1) (Fin 1) ℝ),
      Matrix.singularValues !![-3] i.val) = 3 := by
  rw [Fn.sum_positive_singularValues, Fn.normNuc_singleton]
  norm_num

example (A : Matrix (Fin 0) (Fin n) ℝ) :
    (∑ i : Matrix.PosSingularIndex A, Matrix.singularValues A i.val) = 0 := by
  rw [Fn.sum_positive_singularValues, Fn.normNuc_empty_rows]

private theorem diagonalPSD : (Matrix.diagonal ![(4 : ℝ), 0]).PosSemidef :=
  Matrix.PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)

example : Fn.norm2 (CFC.sqrt (Matrix.diagonal ![(4 : ℝ), 0]) *ᵥ ![3, 7]) ^ 2 = 36 := by
  rw [← Fn.quadForm_eq_norm2_sq _ _ diagonalPSD]
  norm_num [Fn.quadForm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

example (x : Fin n → ℝ) :
    x ⬝ᵥ ((0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) =
      Fn.norm2 (CFC.sqrt (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ^ 2 :=
  Fn.dotProduct_mulVec_eq_norm2_sq x 0 Matrix.PosSemidef.zero

example (x : Fin 0 → ℝ) (Q : Matrix (Fin 0) (Fin 0) ℝ) :
    Fn.norm2 (CFC.sqrt Q *ᵥ x) ^ 2 = 0 := by simp

end
end MorewTest.Fn.MatrixFunctions
