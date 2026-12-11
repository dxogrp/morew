/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Atom
public import Morew.Fn.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.Convex

/-! DCP certificates for finite real vector norms. -/

@[expose] public section

namespace Morew.DCP.Atoms

open scoped ENNReal

noncomputable section

private theorem withLpNorm_mono {n : Nat} {p : ℝ≥0∞} (hp : 0 < p.toReal)
    {x y : WithLp p (Fin n → ℝ)} (hxy : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  simp only [PiLp.norm_eq_sum hp, Real.norm_eq_abs]
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (hxy i) hp.le)
    (one_div_nonneg.mpr hp.le)

private theorem withLpNorm_convex {n : Nat} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ConvexOn ℝ Set.univ (fun x : Fin n → ℝ => ‖WithLp.toLp p x‖) :=
  convexOn_univ_norm.comp_linearMap (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm.toLinearMap

/-- A finite `p`-norm with `1 ≤ p` is convex and nondecreasing in the coordinate magnitudes. -/
def finiteWithLpNorm {n : Nat} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 0 < p.toReal) :
    Atom Set.univ .convex (fun x : Fin n → ℝ => ‖WithLp.toLp p x‖) where
  sound := by exact withLpNorm_convex p
  monotonicity := {
    relation := fun x y => ∀ i, |x i| ≤ |y i|
    sound := by
      intro x _ y _ hxy
      exact withLpNorm_mono hp hxy }
  ranges := [{ target := Set.Ici 0, sound := fun x _ => norm_nonneg (WithLp.toLp p x) }]

/-- The native norm of a finite real function is its infinity norm. -/
def piNorm {n : Nat} : Atom Set.univ .convex (fun x : Fin n → ℝ => ‖x‖) where
  sound := convexOn_univ_norm
  monotonicity := {
    relation := fun x y => ∀ i, |x i| ≤ |y i|
    sound := by
      intro x _ y _ hxy
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i => ?_
      simpa only [Real.norm_eq_abs] using
        (hxy i).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i) }
  ranges := [{ target := Set.Ici 0, sound := fun x _ => norm_nonneg x }]

/-- The native norm on finite-dimensional Euclidean space is convex and nonnegative. -/
def euclideanNorm {n : Nat} : Atom Set.univ .convex (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖) where
  sound := convexOn_univ_norm
  monotonicity := {
    relation := fun x y => ∀ i, |x i| ≤ |y i|
    sound := by
      intro x _ y _ hxy
      exact withLpNorm_mono (p := 2) (by simp) hxy }
  ranges := [{ target := Set.Ici 0, sound := fun x _ => norm_nonneg x }]

/-- The one-norm with an explicit `WithLp.toLp` argument. -/
def withLpNormOne {n : Nat} : Atom Set.univ .convex (fun x : Fin n → ℝ => ‖WithLp.toLp 1 x‖) :=
  finiteWithLpNorm 1 (by simp)

/-- The Euclidean norm with an explicit `WithLp.toLp` argument. -/
def withLpNormTwo {n : Nat} : Atom Set.univ .convex (fun x : Fin n → ℝ => ‖WithLp.toLp 2 x‖) :=
  finiteWithLpNorm 2 (by simp)

/-- The infinity norm with an explicit `WithLp.toLp` argument. -/
def withLpNormTop {n : Nat} : Atom Set.univ .convex (fun x : Fin n → ℝ => ‖WithLp.toLp ∞ x‖) where
  sound := by exact withLpNorm_convex ∞
  monotonicity := {
    relation := fun x y => ∀ i, |x i| ≤ |y i|
    sound := by
      intro x _ y _ hxy
      simpa only [PiLp.norm_toLp] using
        (piNorm (n := n)).monotonicity.sound (Set.mem_univ x) (Set.mem_univ y) hxy }
  ranges := [{ target := Set.Ici 0, sound := fun x _ => norm_nonneg (WithLp.toLp ∞ x) }]

/-- The finite `p`-norm for a fixed exponent strictly greater than one. -/
def withLpNorm {n : Nat} (p : ℝ≥0∞) (hp : 1 < p.toReal) :
    Atom Set.univ .convex (fun x : Fin n → ℝ => ‖WithLp.toLp p x‖) := by
  have hFinite : p ≠ ∞ := by
    rintro rfl
    exact (not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1))
      (by simpa only [ENNReal.toReal_top] using hp)
  let _ : Fact (1 ≤ p) :=
    ⟨(ENNReal.toReal_le_toReal (by simp) hFinite).mp (by simpa using hp.le)⟩
  exact finiteWithLpNorm p (zero_lt_one.trans hp)

/-- The named one-norm. -/
def norm1 {n : Nat} : Atom Set.univ .convex (Fn.norm1 (n := n)) :=
  withLpNormOne

/-- The named Euclidean norm. -/
def norm2 {n : Nat} : Atom Set.univ .convex (Fn.norm2 (n := n)) :=
  withLpNormTwo

/-- The named infinity norm. -/
def normInf {n : Nat} : Atom Set.univ .convex (Fn.normInf (n := n)) :=
  piNorm

end

end Morew.DCP.Atoms
