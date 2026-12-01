/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Matrix.Blocks
import Mathlib.Tactic.FinCases

/-! Contiguous block indexing without importing the bundled symmetric type. -/

assert_not_imported Morew.Matrix.SymmMatrix
assert_not_exists Morew.SymmMatrix Morew.Conic.Cone

open Matrix

namespace MorewTest.Matrix.Blocks

example (a b c d : ℝ) :
    fromBlocksFin !![a] !![b] !![c] !![d] = !![a, b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable {m n : Nat}
variable (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
  (C : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)

example (i j : Fin m) :
    fromBlocksFin A B C D (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by simp

example (i : Fin m) (j : Fin n) :
    fromBlocksFin A B C D (Fin.castAdd n i) (Fin.natAdd m j) = B i j := by simp

example (i : Fin n) (j : Fin m) :
    fromBlocksFin A B C D (Fin.natAdd m i) (Fin.castAdd n j) = C i j := by simp

example (i j : Fin n) :
    fromBlocksFin A B C D (Fin.natAdd m i) (Fin.natAdd m j) = D i j := by simp

example : (fromBlocksFin A B C D).PosSemidef ↔ (fromBlocks A B C D).PosSemidef :=
  posSemidef_fromBlocksFin_iff A B C D

example (hA : A.IsSymm) (hBC : B.transpose = C) (hD : D.IsSymm) :
    (fromBlocksFin A B C D).IsSymm := IsSymm.fromBlocksFin A B C D hA hBC hD

example (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    fromBlocksFin (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 0 D (Fin.natAdd 0 i) (Fin.natAdd 0 j) =
      D i j := by simp only [fromBlocksFin_apply₂₂]

example (A : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    fromBlocksFin A 0 0 (0 : Matrix (Fin 0) (Fin 0) ℝ) (Fin.castAdd 0 i) (Fin.castAdd 0 j) =
      A i j := by simp only [fromBlocksFin_apply₁₁]

end MorewTest.Matrix.Blocks
