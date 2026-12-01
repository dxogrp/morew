/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Matrix.SymmMatrix

/-! Symmetric-matrix operations and inherited instances through the neutral import. -/

assert_not_exists Morew.Conic.Cone Morew.ConstraintRepr Morew.Syntax.ProblemView

namespace MorewTest.Matrix.SymmMatrix

open Morew

noncomputable section

example (n : Nat) : NormedAddCommGroup (SymmMatrix n) := inferInstance
example (n : Nat) : NormedSpace ℝ (SymmMatrix n) := inferInstance
example (n : Nat) : FiniteDimensional ℝ (SymmMatrix n) := inferInstance
example (n : Nat) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    (SymmMatrix.ofMatrix M hM).toMatrix = M := rfl

example (n : Nat) (M : SymmMatrix n) :
    SymmMatrix.ofMatrix M.toMatrix M.toMatrix_isSymm = M := rfl

example (n : Nat) (M N : SymmMatrix n)
    (h : ∀ i j, M.toMatrix i j = N.toMatrix i j) : M = N := by
  ext i j
  exact h i j

example (n : Nat) (c : ℝ) (M N : SymmMatrix n) :
    (c • (M - N)).toMatrix = c • (M.toMatrix - N.toMatrix) := by simp

example (m n : Nat) (A : SymmMatrix m)
    (B : Matrix (Fin m) (Fin n) ℝ) (D : SymmMatrix n) (i : Fin m) (j : Fin n) :
    (SymmMatrix.fromBlocks A B D).toMatrix (Fin.castAdd n i) (Fin.natAdd m j) =
      B i j := by simp

example (m n : Nat) (A : SymmMatrix m)
    (B : Matrix (Fin m) (Fin n) ℝ) (D : SymmMatrix n) (i : Fin m) (j : Fin n) :
    (SymmMatrix.fromBlocks A B D).toMatrix (Fin.natAdd m j) (Fin.castAdd n i) =
      B i j := by simp

example (n : Nat) (M : SymmMatrix n) :
    ‖M‖ = ‖(show Fin n → Fin n → ℝ from M.toMatrix)‖ := rfl

example (n : Nat) (M : SymmMatrix n) :
    SymmMatrix.toMatrixLinearMap n M = M.toMatrix := by simp

example (M : SymmMatrix 0) : M = 0 := Subsingleton.elim _ _

example (m n : Nat) (A : SymmMatrix m)
    (B : Matrix (Fin m) (Fin n) ℝ) (D : SymmMatrix n) :
    (SymmMatrix.fromBlocks A B D).toMatrix.IsSymm :=
  (SymmMatrix.fromBlocks A B D).toMatrix_isSymm

end
end MorewTest.Matrix.SymmMatrix
