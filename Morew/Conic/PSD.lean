/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Conic.Cone
public import Morew.Matrix.SymmMatrix

/-!
# Positive-semidefinite cones and Schur complements

Schur-complement identities use positive-definite pivots; block matrices are
indexed by `Fin (m + n)`.

`Morew.Conic.PSD.Repr` provides rewrite records for spectral bounds,
matrix-fractional functions, log-determinants, and positive definiteness.
-/

@[expose] public section

namespace Morew.Conic

namespace Cone

/-- The positive-semidefinite cone in the real symmetric-matrix space. -/
noncomputable def psd (n : Nat) : Cone where
  Space := SymmMatrix n
  carrier := {
    carrier := {M | M.toMatrix.PosSemidef}
    smul_mem' := by
      intro c hc M hM
      exact hM.smul hc.le
    add_mem' := by
      intro M hM N hN
      exact hM.add hN }

/-- Cone membership is equivalent to positive semidefiniteness. -/
@[simp]
theorem mem_psd {n : Nat} (M : SymmMatrix n) :
    M ∈ (psd n).carrier ↔ M.toMatrix.PosSemidef := Iff.rfl

end Cone

set_option quotPrecheck false in
/-- The positive-semidefinite cone of symmetric `n × n` matrices. -/
notation:max (name := psdCarrier) "PSD " n:arg =>
  (Morew.Conic.Cone.psd n).carrier

/-- With a positive-definite upper-left block, the block matrix is positive
semidefinite if and only if its Schur complement is positive semidefinite. -/
theorem schurComplement_mem_iff {m n : Nat} (A : SymmMatrix m)
    (B : Matrix (Fin m) (Fin n) ℝ) (D : SymmMatrix n)
    (hA : A.toMatrix.PosDef) :
    (D.toMatrix - B.transpose * A.toMatrix⁻¹ * B).PosSemidef ↔
      SymmMatrix.fromBlocks A B D ∈ PSD (m + n) := by
  let := hA.isUnit.invertible
  rw [Cone.mem_psd, SymmMatrix.toMatrix_fromBlocks,
    Matrix.posSemidef_fromBlocksFin_iff]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.fromBlocks₁₁ B D.toMatrix hA).symm

/-- With a positive-definite lower-right block, the block matrix is positive
semidefinite if and only if its Schur complement is positive semidefinite. -/
theorem schurComplement_mem_iff_right {m n : Nat} (A : SymmMatrix m)
    (B : Matrix (Fin m) (Fin n) ℝ) (D : SymmMatrix n)
    (hD : D.toMatrix.PosDef) :
    (A.toMatrix - B * D.toMatrix⁻¹ * B.transpose).PosSemidef ↔
      SymmMatrix.fromBlocks A B D ∈ PSD (m + n) := by
  let := hD.isUnit.invertible
  rw [Cone.mem_psd, SymmMatrix.toMatrix_fromBlocks,
    Matrix.posSemidef_fromBlocksFin_iff]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.fromBlocks₂₂ A.toMatrix B hD).symm

end Morew.Conic
