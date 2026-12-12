/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Conic.PSD
public import Morew.Matrix.LogDet
public import Morew.Conic.Exponential

/-!
# Exact log-determinant hypographs

Lower triangular factors give a semidefinite/exponential cone representation
of the log-determinant hypograph on positive-definite matrices.
-/

public section

namespace Morew.Conic.LogDet

open Matrix

variable {n : Nat}

/-- A semidefinite/exponential cone representation of the log-determinant
hypograph for positive-definite matrices of positive dimension. -/
theorem hypograph_iff (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (_hn : 0 < n) :
    (X.PosDef ∧ t ≤ Fn.logDet X) ↔
      ∃ z : LowerTriangularEntries n, ∃ u : Fin n → ℝ,
        (Matrix.fromBlocksFin X z.toMatrix z.toMatrix.transpose
          (Matrix.diagonal (fun i => z.toMatrix i i))).PosSemidef ∧
        (∀ i, (u i, 1, z.toMatrix i i) ∈ EXP) ∧ t ≤ ∑ i, u i := by
  simpa only [Exponential.exp_le_iff] using Fn.logDet_hypograph_iff X t _hn

/-- The log-determinant hypograph representation on positive-definite matrices. -/
theorem le_logDet_iff (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosDef)
    (t : ℝ) (hn : 0 < n) :
    t ≤ Fn.logDet X ↔
      ∃ z : LowerTriangularEntries n, ∃ u : Fin n → ℝ,
        (Matrix.fromBlocksFin X z.toMatrix z.toMatrix.transpose
          (Matrix.diagonal (fun i => z.toMatrix i i))).PosSemidef ∧
        (∀ i, (u i, 1, z.toMatrix i i) ∈ EXP) ∧ t ≤ ∑ i, u i := by
  simpa only [hX, true_and] using hypograph_iff X t hn

end Morew.Conic.LogDet
