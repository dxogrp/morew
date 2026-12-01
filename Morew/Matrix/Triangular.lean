/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Basic.Real.Basic

/-!
# Lower-triangular matrix coordinates

Independent coordinates on and below the diagonal, with a linear matrix embedding.
-/

@[expose] public section

namespace Morew

/-- Independent real coordinates on and below the diagonal of a square matrix. -/
abbrev LowerTriangularEntries (n : Nat) :=
  {ij : Fin n × Fin n // ij.2 ≤ ij.1} → ℝ

namespace LowerTriangularEntries

/-- Fill the upper triangle with zero, retaining the supplied lower entries. -/
def toMatrix {n : Nat} (z : LowerTriangularEntries n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if h : j ≤ i then z ⟨(i, j), h⟩ else 0

@[simp] theorem toMatrix_apply_of_le {n : Nat}
    (z : LowerTriangularEntries n) {i j : Fin n} (h : j ≤ i) :
    toMatrix z i j = z ⟨(i, j), h⟩ := by
  simp [toMatrix, h]

@[simp] theorem toMatrix_apply_of_lt {n : Nat}
    (z : LowerTriangularEntries n) {i j : Fin n} (h : i < j) :
    toMatrix z i j = 0 := by
  simp [toMatrix, not_le_of_gt h]

@[simp] theorem toMatrix_diag {n : Nat} (z : LowerTriangularEntries n) :
    (toMatrix z).diag = fun i => z ⟨(i, i), le_rfl⟩ := by
  funext i
  exact toMatrix_apply_of_le z le_rfl

theorem toMatrix_isLowerTriangular {n : Nat} (z : LowerTriangularEntries n) :
    (toMatrix z).IsLowerTriangular := by
  intro i j h
  exact toMatrix_apply_of_lt z h

/-- Restriction to the lower-triangular coordinates reconstructs the original matrix. -/
theorem toMatrix_restrict {n : Nat} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsLowerTriangular) :
    toMatrix (fun ij => A ij.1.1 ij.1.2) = A := by
  ext i j
  by_cases h : j ≤ i
  · simp [toMatrix, h]
  · rw [toMatrix_apply_of_lt _ (lt_of_not_ge h), hA (lt_of_not_ge h)]

theorem toMatrix_injective {n : Nat} :
    Function.Injective (@toMatrix n) := by
  intro z w h
  funext ij
  simpa only [toMatrix_apply_of_le _ ij.property] using
    congrFun (congrFun h ij.1.1) ij.1.2

/-- The zero-filling operation is linear in the independent coordinates. -/
def toMatrixLinearMap (n : Nat) :
    LowerTriangularEntries n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := toMatrix
  map_add' z w := by
    ext i j
    by_cases h : j ≤ i <;> simp [toMatrix, h]
  map_smul' c z := by
    ext i j
    by_cases h : j ≤ i <;> simp [toMatrix, h]

@[simp] theorem toMatrixLinearMap_apply {n : Nat}
    (z : LowerTriangularEntries n) :
    toMatrixLinearMap n z = toMatrix z := rfl

@[simp] theorem toMatrix_zero {n : Nat} :
    toMatrix (0 : LowerTriangularEntries n) = 0 :=
  (toMatrixLinearMap n).map_zero

@[simp] theorem toMatrix_add {n : Nat} (z w : LowerTriangularEntries n) :
    toMatrix (z + w) = z.toMatrix + w.toMatrix :=
  (toMatrixLinearMap n).map_add z w

@[simp] theorem toMatrix_neg {n : Nat} (z : LowerTriangularEntries n) :
    toMatrix (-z) = -z.toMatrix :=
  (toMatrixLinearMap n).map_neg z

@[simp] theorem toMatrix_sub {n : Nat} (z w : LowerTriangularEntries n) :
    toMatrix (z - w) = z.toMatrix - w.toMatrix :=
  (toMatrixLinearMap n).map_sub z w

@[simp] theorem toMatrix_smul {n : Nat} (c : ℝ) (z : LowerTriangularEntries n) :
    toMatrix (c • z) = c • z.toMatrix :=
  (toMatrixLinearMap n).map_smul c z

end LowerTriangularEntries
end Morew
