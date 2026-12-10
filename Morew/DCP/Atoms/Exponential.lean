/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Composition
public import Morew.Fn.Exponential
public import Mathlib.Analysis.Complex.Trigonometric

import Morew.Conic.Exponential.Repr
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exponential and entropy DCP atoms

Each certificate states the domain on which curvature and monotonicity hold.
Entropy, relative entropy, and KL divergence include a zero first argument.
-/

@[expose] public section

namespace Morew.DCP.Atoms

noncomputable section

/-- Entropy is concave on the nonnegative half-line, including zero. -/
def entr : Atom (Set.Ici 0) .concave Fn.entr where
  sound := Real.concaveOn_negMulLog

/-- Entropy with Mathlib's function name. -/
def negMulLog : Atom (Set.Ici 0) .concave Real.negMulLog :=
  entr

/-- Entropy written as the product of a negated input and its logarithm. -/
def entrNative : Atom (Set.Ici 0) .concave (fun x : ℝ => -x * Real.log x) :=
  entr

/-- Entropy written as a negated product. -/
def entrNegProductNative : Atom (Set.Ici 0) .concave (fun x : ℝ => -(x * Real.log x)) where
  sound := by
    change ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => -(x * Real.log x))
    exact entr.sound.congr (fun x _ => neg_mul x (Real.log x))

/-- Relative entropy is jointly convex and nonincreasing in the second argument.
Its first argument is nonnegative and its second argument is positive. -/
def relEntr : Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 < x 1} .convex
    (fun x => Fn.relEntr (x 0) (x 1)) where
  sound := by
    change ConvexOn ℝ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 < x 1} (fun x => Fn.relEntr (x 0) (x 1))
    let first : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    let second : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
    let input := LinearMap.fst ℝ (Fin 2 → ℝ) ℝ
    let bound := LinearMap.snd ℝ (Fin 2 → ℝ) ℝ
    let coordinates : ((Fin 2 → ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
      (-bound).prod ((first.comp input).prod (second.comp input))
    have domain : Convex ℝ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 < x 1} :=
      ((convex_Ici (𝕜 := ℝ) 0).linear_preimage first).inter
        ((convex_Ioi (𝕜 := ℝ) 0).linear_preimage second)
    apply convexOn_of_convex_epigraph
    convert (domain.linear_preimage input).inter
      (Conic.Cone.exponential.carrier.convex.linear_preimage coordinates) using 1
    ext p
    change (_ ∧ Fn.relEntr (p.1 0) (p.1 1) ≤ p.2) ↔
      _ ∧ (-p.2, p.1 0, p.1 1) ∈ Conic.Cone.exponential.carrier
    exact and_congr_right (fun hp => Conic.Exponential.relEntr_le_iff _ _ _ hp.1 hp.2)
  monotonicity := .args (fun i => Fin.cases .unspecified (fun _ => .decreasing) i) (by
    intro x hx y hy hxy
    have first : x 0 = y 0 := hxy 0
    have second : y 1 ≤ x 1 := hxy 1
    by_cases zero : x 0 = 0
    · simp [Fn.relEntr, zero, ← first]
    · have positive : 0 < x 0 := lt_of_le_of_ne hx.1 (Ne.symm zero)
      simp only [Fn.relEntr, ← first]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos positive hx.2)
          (div_le_div_of_nonneg_left hx.1 hy.2 second)) hx.1)

/-- Relative entropy written as the product of its first argument and the
logarithm of the ratio. -/
def relEntrNative : Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 < x 1} .convex
    (fun x => x 0 * Real.log (x 0 / x 1)) :=
  relEntr

/-- KL divergence is jointly convex and nonnegative for a nonnegative first argument
and a positive second argument. -/
def klDiv : Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 < x 1} .convex
    (fun x => Fn.klDiv (x 0) (x 1)) where
  sound := by
    have h : ConvexOn ℝ {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 < x 1}
        (fun x => Fn.relEntr (x 0) (x 1)) := relEntr.sound
    have coordinate (i : Fin 2) := Curvature.Holds.affineMap
      (AffineMap.proj i : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) h.1
    exact (h.sub (coordinate 0).2).add (coordinate 1).1
  ranges := [{ target := Set.Ici 0, sound := fun _ hx => Fn.klDiv_nonneg _ _ hx.1 hx.2 }]

/-- KL divergence written as relative entropy with its affine correction. -/
def klDivNative : Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 < x 1} .convex
    (fun x => x 0 * Real.log (x 0 / x 1) - x 0 + x 1) :=
  klDiv

/-- Log-sum-exp is convex and increasing in every coordinate in positive dimension. -/
def logSumExp {n : Nat} (hn : 0 < n) :
    Atom Set.univ .convex (Fn.logSumExp (n := n)) where
  sound := by exact Conic.Exponential.convexOn_logSumExp hn
  monotonicity := .args (fun _ => .increasing) (by
    intro x _ y _ h
    unfold Fn.logSumExp
    apply Real.log_le_log
    · exact Finset.sum_pos (fun i _ => Real.exp_pos (x i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    · exact Finset.sum_le_sum (fun i _ => Real.exp_monotone (h i)))

/-- Log-sum-exp written as a logarithm of a finite exponential sum. -/
def logSumExpNative {n : Nat} (hn : 0 < n) :
    Atom Set.univ .convex (fun x : Fin n → ℝ => Real.log (∑ i, Real.exp (x i))) :=
  logSumExp hn

/-- Softplus is convex, increasing, and positive on the real line. -/
def softplus : Atom Set.univ .convex Fn.softplus where
  sound := by
    change ConvexOn ℝ Set.univ Fn.softplus
    let input : ℝ →ₗ[ℝ] (Fin 2 → ℝ) :=
      LinearMap.pi (fun i => Fin.cases (0 : ℝ →ₗ[ℝ] ℝ) (fun _ => LinearMap.id) i)
    have h := Conic.Exponential.convexOn_logSumExp (n := 2) (by decide)
    apply (h.comp_linearMap input).congr
    intro a _
    simp [Fn.logSumExp, Fn.softplus, Fin.sum_univ_succ, input, LinearMap.pi_apply, Fin.cases]
  monotonicity := .increasing (fun x _ y _ h =>
    Real.log_le_log (add_pos zero_lt_one (Real.exp_pos x))
      (add_le_add le_rfl (Real.exp_monotone h)))
  ranges := [{ target := Set.Ioi 0, sound := fun x _ =>
    Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos x)) }]

/-- Softplus written using the logarithm and exponential. -/
def softplusNative : Atom Set.univ .convex (fun x : ℝ => Real.log (1 + Real.exp x)) :=
  softplus

/-- Hyperbolic cosine is convex on the real line and is at least one. -/
def cosh : Atom Set.univ .convex Real.cosh where
  sound := by
    change ConvexOn ℝ Set.univ Real.cosh
    have reflected : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (-x)) :=
      convexOn_exp.comp_affineMap (-AffineMap.id ℝ ℝ)
    refine ((convexOn_exp.add reflected).smul (c := (2 : ℝ)⁻¹) (by positivity)).congr ?_
    intro x _
    simp only [Real.cosh_eq, smul_eq_mul, Pi.add_apply, div_eq_inv_mul]
  ranges := [
    { target := Set.Ici 0, sound := fun x _ => (Real.cosh_pos x).le },
    { target := Set.Ici 1, sound := fun x _ => by exact Real.one_le_cosh x }]

/-- Hyperbolic cosine is increasing on the nonnegative half-line. -/
def coshNonneg : Atom (Set.Ici 0) .convex Real.cosh :=
  { cosh.restrict (Set.subset_univ _) (convex_Ici 0) with
    monotonicity := .increasing (by exact Real.cosh_strictMonoOn.monotoneOn) }

/-- Hyperbolic cosine is decreasing on the nonpositive half-line. -/
def coshNonpos : Atom (Set.Iic 0) .convex Real.cosh :=
  { cosh.restrict (Set.subset_univ _) (convex_Iic 0) with
    monotonicity := .decreasing (by
      intro x hx y hy hxy
      apply Real.cosh_le_cosh.mpr
      simpa only [abs_of_nonpos hx, abs_of_nonpos hy] using neg_le_neg hxy) }

end

end Morew.DCP.Atoms
