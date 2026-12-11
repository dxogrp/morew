/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Composition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Morew.Conic.Power.Repr
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! DCP certificates for fixed real powers, reciprocals, and binary weighted geometric means. -/

@[expose] public section

namespace Morew.DCP.Atoms

noncomputable section

/-- A negative real power is convex, decreasing, and positive on positive bases. -/
def rpowNegative (p : ℝ) (hp : p < 0) :
    Atom (Set.Ioi 0) .convex (fun x : ℝ => Real.rpow x p) where
  sound := by
    change ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x ^ p)
    have scaled : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => -((-p) • Real.log x)) :=
      (strictConcaveOn_log_Ioi.concaveOn.smul (neg_nonneg.mpr hp.le)).neg
    refine (convexOn_comp_monotone scaled convexOn_exp (Set.mapsTo_univ _ _)
      (Real.exp_monotone.monotoneOn _)).congr ?_
    intro x hx
    simp only [Real.rpow_def_of_pos hx, smul_eq_mul, neg_mul, neg_neg, mul_comm]
  monotonicity := .decreasing (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hp.le)
  ranges := [{ target := Set.Ioi 0, sound := fun _ hx => Real.rpow_pos_of_pos hx p }]

/-- A negative real power written as `x ^ p`. -/
def rpowNegativeNotation (p : ℝ) (hp : p < 0) :
    Atom (Set.Ioi 0) .convex (fun x : ℝ => x ^ p) :=
  rpowNegative p hp

/-- A real power with exponent in `(0, 1)` is concave and increasing on nonnegative bases. -/
def rpowFractional (p : ℝ) (hp : 0 < p ∧ p < 1) :
    Atom (Set.Ici 0) .concave (fun x : ℝ => Real.rpow x p) where
  sound := by exact (Real.strictConcaveOn_rpow hp.1 hp.2).concaveOn
  monotonicity := .increasing (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hp.1.le)
  ranges := [{ target := Set.Ici 0, sound := fun _ hx => Real.rpow_nonneg hx p }]

/-- A real power with exponent in `(0, 1)` written as `x ^ p`. -/
def rpowFractionalNotation (p : ℝ) (hp : 0 < p ∧ p < 1) :
    Atom (Set.Ici 0) .concave (fun x : ℝ => x ^ p) :=
  rpowFractional p hp

/-- A real power with exponent above one is convex and increasing on nonnegative bases. -/
def rpowAboveOne (p : ℝ) (hp : 1 < p) :
    Atom (Set.Ici 0) .convex (fun x : ℝ => Real.rpow x p) where
  sound := by exact convexOn_rpow hp.le
  monotonicity := .increasing
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hp.le))
  ranges := [{ target := Set.Ici 0, sound := fun _ hx => Real.rpow_nonneg hx p }]

/-- A real power with exponent above one written as `x ^ p`. -/
def rpowAboveOneNotation (p : ℝ) (hp : 1 < p) :
    Atom (Set.Ici 0) .convex (fun x : ℝ => x ^ p) :=
  rpowAboveOne p hp

/-- The zeroth real power is constant with value one on the real line. -/
def rpowZero (p : ℝ) (hp : p = 0) :
    Atom Set.univ .constant (fun x : ℝ => Real.rpow x p) where
  sound := by
    subst p
    exact ⟨convex_univ, 1, fun x _ => Real.rpow_zero x⟩
  ranges := [{
    target := Set.Ici 1
    sound := by
      intro x _
      change 1 ≤ x ^ p
      rw [hp, Real.rpow_zero] }]

/-- The zeroth real power written as `x ^ p`. -/
def rpowZeroNotation (p : ℝ) (hp : p = 0) :
    Atom Set.univ .constant (fun x : ℝ => x ^ p) :=
  rpowZero p hp

/-- The first real power is the increasing affine identity on the real line. -/
def rpowOne (p : ℝ) (hp : p = 1) :
    Atom Set.univ .affine (fun x : ℝ => Real.rpow x p) where
  sound := by
    subst p
    have convexIdentity : ConvexOn ℝ Set.univ (fun x : ℝ => x) := convexOn_id convex_univ
    have concaveIdentity : ConcaveOn ℝ Set.univ (fun x : ℝ => x) := concaveOn_id convex_univ
    exact ⟨convexIdentity.congr (fun x _ => (Real.rpow_one x).symm),
      concaveIdentity.congr (fun x _ => (Real.rpow_one x).symm)⟩
  monotonicity := .increasing (by
    intro x _ y _ h
    change x ^ p ≤ y ^ p
    simpa only [hp, Real.rpow_one] using h)

/-- The first real power written as `x ^ p`. -/
def rpowOneNotation (p : ℝ) (hp : p = 1) :
    Atom Set.univ .affine (fun x : ℝ => x ^ p) :=
  rpowOne p hp

private theorem inv_antitoneOn_iio : AntitoneOn (fun x : ℝ => x⁻¹) (Set.Iio 0) := by
  intro x hx y hy hxy
  exact (inv_le_inv_of_neg hy hx).mpr hxy

/-- Reciprocal is convex, decreasing, and positive on the positive half-line. -/
def invPos : Atom (Set.Ioi 0) .convex (fun x : ℝ => x⁻¹) where
  sound := by
    change ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x⁻¹)
    have power : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x ^ (-1 : ℝ)) :=
      (rpowNegative (-1) neg_one_lt_zero).sound
    exact power.congr (fun x _ => Real.rpow_neg_one x)
  monotonicity := .decreasing inv_strictAntiOn.antitoneOn
  ranges := [{ target := Set.Ioi 0, sound := fun _ hx => inv_pos.mpr hx }]

/-- Reciprocal is concave, decreasing, and negative on the negative half-line. -/
def invNeg : Atom (Set.Iio 0) .concave (fun x : ℝ => x⁻¹) where
  sound := by
    change ConcaveOn ℝ (Set.Iio 0) (fun x : ℝ => x⁻¹)
    have reflected : ConvexOn ℝ (Set.Iio 0) (fun x : ℝ => (-x)⁻¹) :=
      (invPos.sound.comp_affineMap (-AffineMap.id ℝ ℝ)).subset
        (fun _ hx => neg_pos.mpr hx) (convex_Iio 0)
    refine reflected.neg.congr ?_
    intro x _
    change -((-x)⁻¹) = x⁻¹
    simp only [inv_neg, neg_neg]
  monotonicity := .decreasing (by exact inv_antitoneOn_iio)
  ranges := [{ target := Set.Iio 0, sound := fun _ hx => inv_lt_zero.mpr hx }]

/-- Reciprocal on the positive half-line written as division of one. -/
def oneDivPos : Atom (Set.Ioi 0) .convex (fun x : ℝ => 1 / x) where
  sound := by simpa only [one_div] using invPos.sound
  monotonicity := .decreasing (by simpa only [one_div] using inv_strictAntiOn.antitoneOn)
  ranges := [{ target := Set.Ioi 0, sound := fun _ hx => one_div_pos.mpr hx }]

/-- Reciprocal on the negative half-line written as division of one. -/
def oneDivNeg : Atom (Set.Iio 0) .concave (fun x : ℝ => 1 / x) where
  sound := by simpa only [one_div] using invNeg.sound
  monotonicity := .decreasing (by simpa only [one_div] using inv_antitoneOn_iio)
  ranges := [{ target := Set.Iio 0, sound := fun _ hx => one_div_neg.mpr hx }]

/-- The weighted geometric mean is concave and increasing in both nonnegative inputs. -/
def weightedGeoMean (α : ℝ) (hα : 0 < α ∧ α < 1) :
    Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} .concave
      (fun x => Real.rpow (x 0) α * Real.rpow (x 1) (1 - α)) where
  sound := by
    let coordinates : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      (LinearMap.proj 0).prod (LinearMap.proj 1)
    exact (Conic.Power.concaveOn_weightedGeoMean α hα).comp_linearMap coordinates
  monotonicity := .args (fun _ => .increasing) (by
    intro x hx y hy hxy
    exact mul_le_mul (Real.rpow_le_rpow hx.1 (hxy 0) hα.1.le)
      (Real.rpow_le_rpow hx.2 (hxy 1) (sub_nonneg.mpr hα.2.le))
      (Real.rpow_nonneg hx.2 _) (Real.rpow_nonneg hy.1 _))
  ranges := [{
    target := Set.Ici 0
    sound := fun _ hx => mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg hx.2 _) }]

/-- The weighted geometric mean with `^` for both powers. -/
def weightedGeoMeanNotation (α : ℝ) (hα : 0 < α ∧ α < 1) :
    Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} .concave
      (fun x => x 0 ^ α * x 1 ^ (1 - α)) :=
  weightedGeoMean α hα

/-- The weighted geometric mean with `^` for the first power. -/
def weightedGeoMeanLeftNotation (α : ℝ) (hα : 0 < α ∧ α < 1) :
    Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} .concave
      (fun x => x 0 ^ α * Real.rpow (x 1) (1 - α)) :=
  weightedGeoMean α hα

/-- The weighted geometric mean with `^` for the second power. -/
def weightedGeoMeanRightNotation (α : ℝ) (hα : 0 < α ∧ α < 1) :
    Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} .concave
      (fun x => Real.rpow (x 0) α * x 1 ^ (1 - α)) :=
  weightedGeoMean α hα

end

end Morew.DCP.Atoms
