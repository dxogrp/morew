/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Composition
public import Morew.Fn.Cvar

import Morew.Rewrite.Curvature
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

/-- Selecting at least the dimension gives the affine sum of all coordinates. -/
def sumLargestFull {n : ℕ} (k : ℕ) (hk : n ≤ k) :
    Atom Set.univ .affine (Fn.sumLargest (n := n) k) where
  sound := by
    have hsum : Curvature.affine.Holds Set.univ (fun x : Fin n → ℝ => ∑ i, x i) :=
      Curvature.Holds.sum .affine Finset.univ convex_univ (fun i _ =>
        Curvature.Holds.affineMap (AffineMap.proj i : (Fin n → ℝ) →ᵃ[ℝ] ℝ) convex_univ)
    exact ⟨hsum.1.congr (fun x _ => (Fn.sumLargest_of_le k x hk).symm),
      hsum.2.congr (fun x _ => (Fn.sumLargest_of_le k x hk).symm)⟩
  monotonicity := (sumLargest k).monotonicity

private theorem cvar_threshold {n : ℕ} (β : ℝ) (hn : 0 < n) (hβ : 0 ≤ β ∧ β < 1) :
    ThresholdEpigraph 1 ((n : ℝ) * (1 - β))⁻¹ (Fn.cvar (n := n) β) := by
  intro x t
  simpa only [one_mul, div_eq_mul_inv] using Fn.cvar_le_iff β x t hn hβ

/-- Empirical CVaR is jointly convex and increasing for a nonempty sample and a
fixed confidence level in `[0, 1)`. -/
def cvar {n : ℕ} (β : ℝ) (hn : 0 < n) (hβ : 0 ≤ β ∧ β < 1) :
    Atom Set.univ .convex (Fn.cvar (n := n) β) where
  sound := by exact convexOn_of_thresholdEpigraph (cvar_threshold β hn hβ)
  monotonicity := .args (fun _ => .increasing) (by
    intro x _ y _ hxy
    exact monotone_of_thresholdEpigraph (cvar_threshold β hn hβ) hxy)

end

end Morew.DCP.Atoms
