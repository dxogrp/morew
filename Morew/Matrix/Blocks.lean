/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Real block matrices with contiguous finite indexing. -/

@[expose] public section

namespace Matrix

variable {m n : Nat}

/-- An ordinary block matrix indexed by the first `m` and last `n` elements of
`Fin (m + n)`. -/
def fromBlocksFin
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  (Matrix.fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv

variable (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
  (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)

@[simp]
theorem fromBlocksFin_apply₁₁ (i j : Fin m) :
    fromBlocksFin A B C D (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by
  simp [fromBlocksFin, Matrix.reindex_apply]

@[simp]
theorem fromBlocksFin_apply₁₂ (i : Fin m) (j : Fin n) :
    fromBlocksFin A B C D (Fin.castAdd n i) (Fin.natAdd m j) = B i j := by
  simp [fromBlocksFin, Matrix.reindex_apply]

@[simp]
theorem fromBlocksFin_apply₂₁ (i : Fin n) (j : Fin m) :
    fromBlocksFin A B C D (Fin.natAdd m i) (Fin.castAdd n j) = C i j := by
  simp [fromBlocksFin, Matrix.reindex_apply]

@[simp]
theorem fromBlocksFin_apply₂₂ (i j : Fin n) :
    fromBlocksFin A B C D (Fin.natAdd m i) (Fin.natAdd m j) = D i j := by
  simp [fromBlocksFin, Matrix.reindex_apply]

/-- Block reindexing preserves positive semidefiniteness. -/
theorem posSemidef_fromBlocksFin_iff :
    (fromBlocksFin A B C D).PosSemidef ↔
      (Matrix.fromBlocks A B C D).PosSemidef :=
  Matrix.posSemidef_submatrix_equiv finSumFinEquiv.symm

/-- Block reindexing preserves symmetry. -/
theorem IsSymm.fromBlocksFin (hA : A.IsSymm) (hBC : B.transpose = C) (hD : D.IsSymm) :
    (fromBlocksFin A B C D).IsSymm :=
  (hA.fromBlocks hBC hD).reindex finSumFinEquiv

end Matrix
