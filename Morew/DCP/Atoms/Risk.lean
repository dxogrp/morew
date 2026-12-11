/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Composition
public import Morew.Fn.Cvar

import Morew.Rewrite.Curvature
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! DCP certificates for the sum of the largest coordinates and empirical CVaR. -/

@[expose] public section

namespace Morew.DCP.Atoms

noncomputable section

private abbrev ThresholdEpigraph {n : ℕ} (a b : ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x t, f x ≤ t ↔ ∃ τ : ℝ, ∃ u : Fin n → ℝ,
    (∀ i, 0 ≤ u i) ∧ (∀ i, x i - τ ≤ u i) ∧ a * τ + (∑ i, u i) * b ≤ t

private theorem convexOn_of_thresholdEpigraph {n : ℕ} {a b : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hExact : ThresholdEpigraph a b f) : ConvexOn ℝ Set.univ f := by
  refine Rewrite.convexOn_of_lifted_epigraph
    (lifted := {p : ((Fin n → ℝ) × ℝ) × (ℝ × (Fin n → ℝ)) |
      (∀ i, 0 ≤ p.2.2 i) ∧ (∀ i, p.1.1 i - p.2.1 ≤ p.2.2 i) ∧
        a * p.2.1 + (∑ i, p.2.2 i) * b ≤ p.1.2}) ?_ ?_
  · intro x t
    simpa only [Set.mem_univ, true_and, Prod.exists, Set.mem_ofPred_eq] using hExact x t
  · intro x hx y hy c d hc hd _
    obtain ⟨hxNonneg, hxExcess, hxBound⟩ := hx
    obtain ⟨hyNonneg, hyExcess, hyBound⟩ := hy
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · change 0 ≤ c * x.2.2 i + d * y.2.2 i
      exact add_nonneg (mul_nonneg hc (hxNonneg i)) (mul_nonneg hd (hyNonneg i))
    · change c * x.1.1 i + d * y.1.1 i - (c * x.2.1 + d * y.2.1) ≤
        c * x.2.2 i + d * y.2.2 i
      calc
        _ = c * (x.1.1 i - x.2.1) + d * (y.1.1 i - y.2.1) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hxExcess i) hc)
          (mul_le_mul_of_nonneg_left (hyExcess i) hd)
    · change a * (c * x.2.1 + d * y.2.1) + (∑ i, (c * x.2.2 i + d * y.2.2 i)) * b ≤
        c * x.1.2 + d * y.1.2
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      calc
        _ = c * (a * x.2.1 + (∑ i, x.2.2 i) * b) + d * (a * y.2.1 + (∑ i, y.2.2 i) * b) :=
          by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hxBound hc)
          (mul_le_mul_of_nonneg_left hyBound hd)

private theorem monotone_of_thresholdEpigraph {n : ℕ} {a b : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hExact : ThresholdEpigraph a b f) : Monotone f := by
  intro x y hxy
  obtain ⟨τ, u, nonneg, excess, bound⟩ := (hExact y (f y)).mp le_rfl
  exact (hExact x (f y)).mpr ⟨τ, u, nonneg,
    fun i => (sub_le_sub_right (hxy i) τ).trans (excess i), bound⟩

private theorem sumLargest_eq_min {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    Fn.sumLargest k x = Fn.sumLargest (min k n) x := by
  by_cases hk : k ≤ n
  · rw [min_eq_left hk]
  · have hn := le_of_not_ge hk
    rw [min_eq_right hn, Fn.sumLargest_of_le k x hn, Fn.sumLargest_of_le n x le_rfl]

private theorem sumLargest_threshold {n : ℕ} (k : ℕ) :
    ThresholdEpigraph (↑(min k n : ℕ)) 1 (Fn.sumLargest (n := n) k) := by
  intro x t
  rw [sumLargest_eq_min k x]
  simpa only [mul_one] using Fn.sumLargest_le_iff (min k n) x t (min_le_right k n)

/-- The sum of the largest nonnegative losses is nonnegative. -/
theorem sumLargest_nonneg {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ Fn.sumLargest k x := by
  exact Finset.sum_nonneg fun i _ => hx _

/-- The sum of the largest coordinates is jointly convex and increasing for every fixed `k`. -/
def sumLargest {n : ℕ} (k : ℕ) : Atom Set.univ .convex (Fn.sumLargest (n := n) k) where
  sound := by exact convexOn_of_thresholdEpigraph (sumLargest_threshold k)
  monotonicity := .args (fun _ => .increasing) (by
    intro x _ y _ hxy
    exact monotone_of_thresholdEpigraph (sumLargest_threshold k) hxy)

/-- Selecting no coordinates gives the constant zero. -/
def sumLargestZero {n : ℕ} (k : ℕ) (hk : k = 0) :
    Atom Set.univ .constant (Fn.sumLargest (n := n) k) where
  sound := ⟨convex_univ, 0, fun x _ => hk ▸ Fn.sumLargest_zero_left x⟩
  ranges := [{
    target := Set.Icc 0 0
    sound := by
      subst k
      intro x _
      rw [Fn.sumLargest_zero_left]
      exact ⟨le_rfl, le_rfl⟩ }]

/-- Selecting any number of coordinates from an empty vector gives the constant zero. -/
def sumLargestEmpty (k : ℕ) : Atom Set.univ .constant (Fn.sumLargest (n := 0) k) where
  sound := ⟨convex_univ, 0, fun x _ => Fn.sumLargest_empty k x⟩
  ranges := [{
    target := Set.Icc 0 0
    sound := by
      intro x _
      rw [Fn.sumLargest_empty]
      exact ⟨le_rfl, le_rfl⟩ }]

private theorem affine_sum {n : ℕ} :
    Curvature.affine.Holds Set.univ (fun x : Fin n → ℝ => ∑ i, x i) :=
  Curvature.Holds.sum .affine Finset.univ convex_univ (fun i _ =>
    Curvature.Holds.affineMap (AffineMap.proj i : (Fin n → ℝ) →ᵃ[ℝ] ℝ) convex_univ)

/-- Selecting at least the dimension gives the affine sum of all coordinates. -/
def sumLargestFull {n : ℕ} (k : ℕ) (hk : n ≤ k) :
    Atom Set.univ .affine (Fn.sumLargest (n := n) k) where
  sound := by
    exact ⟨affine_sum.1.congr (fun x _ => (Fn.sumLargest_of_le k x hk).symm),
      affine_sum.2.congr (fun x _ => (Fn.sumLargest_of_le k x hk).symm)⟩
  monotonicity := (sumLargest k).monotonicity

private theorem cvar_threshold {n : ℕ} (β : ℝ) (hn : 0 < n) (hβ : 0 ≤ β ∧ β < 1) :
    ThresholdEpigraph 1 ((n : ℝ) * (1 - β))⁻¹ (Fn.cvar (n := n) β) := by
  intro x t
  simpa only [one_mul, div_eq_mul_inv] using Fn.cvar_le_iff β x t hn hβ

private theorem cvar_nonneg_zeroLoss {n : ℕ} (β : ℝ) (hn : 0 < n)
    (hβ : 0 ≤ β ∧ β < 1) : 0 ≤ Fn.cvar β (0 : Fin n → ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmass : 0 < 1 - β := sub_pos.mpr hβ.2
  obtain ⟨τ, hτ⟩ := Fn.cvar_exists_threshold β (0 : Fin n → ℝ) hn hβ
  rw [hτ]
  simp only [Pi.zero_apply, zero_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_mul_left _ _ hn'.ne']
  rcases le_total 0 τ with hτ | hτ
  · simpa only [max_eq_right (neg_nonpos.mpr hτ), zero_div, add_zero] using hτ
  · rw [max_eq_left (neg_nonneg.mpr hτ)]
    have hnegative : -τ ≤ -τ / (1 - β) := (le_div_iff₀ hmass).mpr <| by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (sub_le_self 1 hβ.1) (neg_nonneg.mpr hτ)
    linarith only [hnegative]

/-- CVaR is nonnegative for nonnegative losses. -/
theorem cvar_nonneg {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (hn : 0 < n)
    (hβ : 0 ≤ β ∧ β < 1) (hx : ∀ i, 0 ≤ x i) : 0 ≤ Fn.cvar β x :=
  (cvar_nonneg_zeroLoss β hn hβ).trans
    (monotone_of_thresholdEpigraph (cvar_threshold β hn hβ) hx)

/-- Empirical CVaR is jointly convex and increasing for a nonempty sample and a
fixed confidence level in `[0, 1)`. -/
def cvar {n : ℕ} (β : ℝ) (hn : 0 < n) (hβ : 0 ≤ β ∧ β < 1) :
    Atom Set.univ .convex (Fn.cvar (n := n) β) where
  sound := by exact convexOn_of_thresholdEpigraph (cvar_threshold β hn hβ)
  monotonicity := .args (fun _ => .increasing) (by
    intro x _ y _ hxy
    exact monotone_of_thresholdEpigraph (cvar_threshold β hn hβ) hxy)

/-- At confidence level zero, CVaR is the affine sample mean. -/
def cvarZero {n : ℕ} (β : ℝ) (hn : 0 < n) (hβ : β = 0) :
    Atom Set.univ .affine (Fn.cvar (n := n) β) where
  sound := by
    subst β
    have hmean := (affine_sum (n := n)).smul_nonneg (n : ℝ)⁻¹ (by positivity)
    have hEqual (x : Fin n → ℝ) : (n : ℝ)⁻¹ * (∑ i, x i) = Fn.cvar 0 x := by
      rw [Fn.cvar_zero x hn, div_eq_mul_inv, mul_comm]
    exact ⟨hmean.1.congr (fun x _ => hEqual x), hmean.2.congr (fun x _ => hEqual x)⟩
  monotonicity :=
    (cvar β hn ⟨hβ ▸ le_rfl, hβ ▸ zero_lt_one⟩).monotonicity

private theorem cvar_singleton (β : ℝ) (x : Fin 1 → ℝ) (hβ : 0 ≤ β ∧ β < 1) :
    Fn.cvar β x = x 0 := by
  have hmass : 0 < 1 - β := sub_pos.mpr hβ.2
  have hmass_le_one : 1 - β ≤ 1 := sub_le_self _ hβ.1
  rw [Fn.cvar_eq_interpolate_sumLargest β x 0 (by decide) hβ (by decide)
    (by simpa using hmass.le) (by simpa using hmass_le_one)]
  rw [Fn.sumLargest_zero_left, Fn.sumLargest_of_le 1 x le_rfl]
  simp [hmass.ne']

/-- On a singleton sample, CVaR is the sole loss. -/
def cvarSingleton (β : ℝ) (hβ : 0 ≤ β ∧ β < 1) :
    Atom Set.univ .affine (Fn.cvar (n := 1) β) where
  sound := by
    have hproj := Curvature.Holds.affineMap
      (AffineMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ) convex_univ
    exact ⟨hproj.1.congr (fun x _ => (cvar_singleton β x hβ).symm),
      hproj.2.congr (fun x _ => (cvar_singleton β x hβ).symm)⟩
  monotonicity := (cvar β (by decide) hβ).monotonicity

end

end Morew.DCP.Atoms
