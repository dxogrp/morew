/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Atom
public import Morew.Fn.Matrix

import Morew.QuadConic.Basic

/-! DCP certificates for squared Euclidean norms and fixed semidefinite quadratic forms. -/

@[expose] public section

namespace Morew.DCP.Atoms

open Matrix

noncomputable section

/-- A real vector's self-dot product is convex and nonnegative. -/
def dotProductSelf {ι : Type*} [Fintype ι] :
    Atom Set.univ .convex (fun x : ι → ℝ => x ⬝ᵥ x) where
  sound := by
    change ConvexOn ℝ Set.univ (fun x : ι → ℝ => x ⬝ᵥ x)
    exact QuadConic.convexOn_quadratic
      (LinearMap.BilinMap.toQuadraticMap (dotProductBilin ℝ ℝ))
      (fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
  ranges := [{ target := Set.Ici 0, sound := fun x _ =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i) }]

/-- The square of the Euclidean norm is convex and nonnegative, including in dimension zero. -/
def norm2Sq {n : Nat} : Atom Set.univ .convex (fun x : Fin n → ℝ => Fn.norm2 x ^ 2) where
  sound := by
    change ConvexOn ℝ Set.univ (fun x : Fin n → ℝ => Fn.norm2 x ^ 2)
    have convex : ConvexOn ℝ Set.univ (fun x : Fin n → ℝ => x ⬝ᵥ x) := dotProductSelf.sound
    refine convex.congr fun x _ => ?_
    rw [Fn.norm2_sq_eq_sum]
    simp only [dotProduct, pow_two]
  ranges := [{ target := Set.Ici 0, sound := fun x _ => sq_nonneg (Fn.norm2 x) }]

private theorem quadForm_nonpos {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : (-Q).PosSemidef) (x : Fin n → ℝ) : Fn.quadForm x Q ≤ 0 := by
  have h := Fn.quadForm_nonneg x (-Q) hQ
  rw [Fn.quadForm_eq_dotProduct_mulVec, Matrix.neg_mulVec, dotProduct_neg] at h
  exact neg_nonneg.mp h

/-- A fixed positive-semidefinite matrix gives a convex, nonnegative quadratic form. -/
def quadForm {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
    Atom Set.univ .convex (fun x => Fn.quadForm x Q) where
  sound := by
    refine (QuadConic.convexOn_quadratic Q.toQuadraticForm' ?_).congr fun x _ =>
      (Fn.quadForm_eq_toQuadraticForm x Q).symm
    intro x
    rw [← Fn.quadForm_eq_toQuadraticForm]
    exact Fn.quadForm_nonneg x Q hQ
  ranges := [{ target := Set.Ici 0, sound := fun x _ => Fn.quadForm_nonneg x Q hQ }]

/-- The native matrix expression for a positive-semidefinite quadratic form. -/
def quadFormNative {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
    Atom Set.univ .convex (fun x => x ⬝ᵥ (Q *ᵥ x)) :=
  quadForm Q hQ

/-- A fixed negative-semidefinite matrix gives a concave, nonpositive quadratic form. -/
def quadFormConcave {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : (-Q).PosSemidef) :
    Atom Set.univ .concave (fun x => Fn.quadForm x Q) where
  sound := by
    refine (QuadConic.concaveOn_quadratic Q.toQuadraticForm' ?_).congr fun x _ =>
      (Fn.quadForm_eq_toQuadraticForm x Q).symm
    intro x
    rw [← Fn.quadForm_eq_toQuadraticForm]
    exact quadForm_nonpos Q hQ x
  ranges := [{ target := Set.Iic 0, sound := fun x _ => by exact quadForm_nonpos Q hQ x }]

/-- The native matrix expression for a negative-semidefinite quadratic form. -/
def quadFormNativeConcave {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : (-Q).PosSemidef) :
    Atom Set.univ .concave (fun x => x ⬝ᵥ (Q *ᵥ x)) :=
  quadFormConcave Q hQ

end

end Morew.DCP.Atoms
