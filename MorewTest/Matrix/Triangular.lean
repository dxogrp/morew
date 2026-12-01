/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Matrix.Triangular

/-! Exact lower-triangular coordinates, including symbolic and empty dimensions. -/

namespace MorewTest.Matrix.Triangular

open Morew Morew.LowerTriangularEntries

variable {n : Nat}

example (z : LowerTriangularEntries n) (i j : Fin n) (h : j ≤ i) :
    z.toMatrix i j = z ⟨(i, j), h⟩ :=
  toMatrix_apply_of_le z h

example (z : LowerTriangularEntries n) (i j : Fin n) (h : i < j) :
    z.toMatrix i j = 0 := toMatrix_apply_of_lt z h

example (z : LowerTriangularEntries n) :
    (z.toMatrix).IsLowerTriangular := toMatrix_isLowerTriangular z

example (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsLowerTriangular) :
    toMatrix (fun ij => A ij.1.1 ij.1.2) = A :=
  toMatrix_restrict A hA

example (z w : LowerTriangularEntries n) :
    toMatrix (z + w) = z.toMatrix + w.toMatrix := by simp

example (c : ℝ) (z : LowerTriangularEntries n) :
    toMatrix (c • z) = c • z.toMatrix := by simp

example (c : ℝ) (z w : LowerTriangularEntries n) :
    toMatrix (-(c • (z - w))) + toMatrix (0 : LowerTriangularEntries n) =
      -(c • (z.toMatrix - w.toMatrix)) := by simp

example (z : LowerTriangularEntries 0) : z.toMatrix = 0 := by
  ext i
  exact Fin.elim0 i

example (z : LowerTriangularEntries 1) :
    z.toMatrix 0 0 = z ⟨(0, 0), le_rfl⟩ := by simp

example (z : LowerTriangularEntries 2) :
    z.toMatrix 0 1 = 0 := by
  exact toMatrix_apply_of_lt z (by decide)

example (z w : LowerTriangularEntries n) (h : z.toMatrix = w.toMatrix) : z = w :=
  toMatrix_injective h

end MorewTest.Matrix.Triangular
