/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Affine.Matrix
public import Morew.Matrix.SymmMatrix

/-! Restrict affine matrix maps to the space of symmetric matrices. -/

@[expose] public section

open Morew

namespace AffineMap

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {n : Nat}

/-- Restrict an affine matrix map using a symmetry proof valid at every point. -/
def toSymmMatrix
    (f : X →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ) (h : ∀ x, (f x).IsSymm) :
    X →ᵃ[ℝ] SymmMatrix n where
  toFun x := SymmMatrix.ofMatrix (f x) (h x)
  linear := f.linear.codRestrict (SymmMatrix.submodule n) fun v => by
    change (f.linear v).IsSymm
    have hv : f.linear v = f v - f 0 := by
      simpa using f.linear_apply_vsub v 0
    rw [hv]
    exact (h v).sub (h 0)
  map_vadd' p v := by
    apply Subtype.ext
    exact f.map_vadd p v

/-- Restriction preserves the matrix entries. -/
@[simp]
theorem toMatrix_toSymmMatrix
    (f : X →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ) (h : ∀ x, (f x).IsSymm) (x : X) :
    (toSymmMatrix f h x).toMatrix = f x := rfl

end AffineMap

namespace Morew.Affine.Certified

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {n : Nat}

/-- Convert a certified matrix-valued function whose values are symmetric. -/
def toSymmMatrix {f : X → Matrix (Fin n) (Fin n) ℝ}
    (a : Certified f) (h : ∀ x, (f x).IsSymm) :
    Certified (fun x => SymmMatrix.ofMatrix (f x) (h x)) where
  map := a.map.toSymmMatrix fun x => (a.correct x).symm ▸ h x
  correct x := SymmMatrix.toMatrix_injective (a.correct x)

/-- Extract the underlying matrix from a certified symmetric-matrix function. -/
def ofSymmMatrix {f : X → SymmMatrix n} (a : Certified f) :
    Certified (fun x => (f x).toMatrix) where
  map := (SymmMatrix.toMatrixLinearMap n).toAffineMap.comp a.map
  correct x := congrArg SymmMatrix.toMatrix (a.correct x)

end Morew.Affine.Certified
