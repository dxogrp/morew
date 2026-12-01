/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Matrix.Order

/-! Square-root factorization of positive-semidefinite real matrices. -/

@[expose] public section

namespace Matrix.PosSemidef

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- A positive-semidefinite matrix is the Gram matrix of its square-root factor. -/
theorem transpose_sqrt_mul_self {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosSemidef) : (CFC.sqrt Q).transpose * CFC.sqrt Q = Q := by
  have hR : (CFC.sqrt Q).PosSemidef := (CFC.sqrt_nonneg Q).posSemidef
  have hRR : CFC.sqrt Q * CFC.sqrt Q = Q := by
    simpa only [pow_two] using CFC.sq_sqrt Q hQ.nonneg
  have hT : (CFC.sqrt Q).transpose = CFC.sqrt Q := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  rw [hT, hRR]

end Matrix.PosSemidef
