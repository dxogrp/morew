/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Matrix.Blocks
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Symmetric real matrices with the inherited entrywise supremum norm. -/

@[expose] public section

namespace Morew

/-- The submodule of symmetric real matrices. -/
def SymmMatrix.submodule (n : Nat) : Submodule ℝ (Fin n → Fin n → ℝ) where
  carrier := {M | Matrix.IsSymm M}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := Matrix.IsSymm.add
  smul_mem' c _ h := h.smul c

/-- Symmetric real `n × n` matrices. -/
abbrev SymmMatrix (n : Nat) : Type := ↥(SymmMatrix.submodule n)

namespace SymmMatrix

/-- Construct a `SymmMatrix` from a real matrix and a symmetry proof. -/
def ofMatrix {n : Nat} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    SymmMatrix n := ⟨M, hM⟩

/-- The underlying real matrix. -/
def toMatrix {n : Nat} (M : SymmMatrix n) : Matrix (Fin n) (Fin n) ℝ := M.val

/-- The underlying matrix is symmetric. -/
theorem toMatrix_isSymm {n : Nat} (M : SymmMatrix n) : M.toMatrix.IsSymm :=
  M.property

/-- Conversion to `SymmMatrix` preserves the underlying matrix. -/
@[simp]
theorem toMatrix_ofMatrix {n : Nat} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    (ofMatrix M hM).toMatrix = M := rfl

/-- Reconstructing a `SymmMatrix` from its entries recovers the original. -/
@[simp]
theorem ofMatrix_toMatrix {n : Nat} (M : SymmMatrix n) :
    ofMatrix M.toMatrix M.toMatrix_isSymm = M := rfl

/-- The underlying matrix determines the symmetric matrix. -/
theorem toMatrix_injective {n : Nat} :
    Function.Injective (toMatrix : SymmMatrix n → Matrix (Fin n) (Fin n) ℝ) :=
  Subtype.coe_injective

/-- Symmetric matrices are equal when their entries agree. -/
@[ext]
theorem ext {n : Nat} {M N : SymmMatrix n}
    (h : ∀ i j, M.toMatrix i j = N.toMatrix i j) : M = N :=
  toMatrix_injective (Matrix.ext h)

@[simp]
theorem toMatrix_zero {n : Nat} : (0 : SymmMatrix n).toMatrix = 0 := rfl

@[simp]
theorem toMatrix_add {n : Nat} (M N : SymmMatrix n) :
    (M + N).toMatrix = M.toMatrix + N.toMatrix := rfl

@[simp]
theorem toMatrix_neg {n : Nat} (M : SymmMatrix n) :
    (-M).toMatrix = -M.toMatrix := rfl

@[simp]
theorem toMatrix_sub {n : Nat} (M N : SymmMatrix n) :
    (M - N).toMatrix = M.toMatrix - N.toMatrix := rfl

@[simp]
theorem toMatrix_smul {n : Nat} (c : ℝ) (M : SymmMatrix n) :
    (c • M).toMatrix = c • M.toMatrix := rfl

/-- Forgetting the symmetry proof is a real linear map. -/
def toMatrixLinearMap (n : Nat) :
    SymmMatrix n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (SymmMatrix.submodule n).subtype

@[simp]
theorem toMatrixLinearMap_apply {n : Nat} (M : SymmMatrix n) :
    toMatrixLinearMap n M = M.toMatrix := rfl

/-- The symmetric block matrix `[A B; Bᵀ D]`, indexed by `Fin (m + n)`. -/
def fromBlocks {m n : Nat} (A : SymmMatrix m)
    (B : Matrix (Fin m) (Fin n) ℝ) (D : SymmMatrix n) : SymmMatrix (m + n) :=
  ofMatrix (Matrix.fromBlocksFin A.toMatrix B B.transpose D.toMatrix)
    (Matrix.IsSymm.fromBlocksFin _ _ _ _ A.toMatrix_isSymm rfl D.toMatrix_isSymm)

@[simp]
theorem toMatrix_fromBlocks {m n : Nat} (A : SymmMatrix m)
    (B : Matrix (Fin m) (Fin n) ℝ) (D : SymmMatrix n) :
    (fromBlocks A B D).toMatrix = Matrix.fromBlocksFin A.toMatrix B B.transpose D.toMatrix := rfl

end SymmMatrix

end Morew
