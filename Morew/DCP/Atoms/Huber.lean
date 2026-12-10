/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Atoms.Basic
public import Morew.Fn.Huber

import Morew.Rewrite.Curvature
import Mathlib.Tactic.Linarith

/-! DCP certificates for Huber loss with a fixed nonnegative threshold. -/

@[expose] public section

namespace Morew.DCP.Atoms

noncomputable section

private theorem huber_monotone_abs (M : ℝ) (hM : 0 ≤ M) {x y : ℝ} (hxy : |x| ≤ |y|) :
    Fn.huber M x ≤ Fn.huber M y := by
  by_cases hy : |y| ≤ M
  · rw [Fn.huber_of_abs_le M x (hxy.trans hy), Fn.huber_of_abs_le M y hy, ← sq_abs x, ← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg x) hxy 2
  · have hy' := lt_of_not_ge hy
    rw [Fn.huber_of_abs_gt M y hy']
    by_cases hx : |x| ≤ M
    · rw [Fn.huber_of_abs_le M x hx, ← sq_abs x]
      calc
        |x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
        _ ≤ 2 * M * |y| - M ^ 2 := by nlinarith [mul_nonneg hM (sub_nonneg.mpr hy'.le)]
    · rw [Fn.huber_of_abs_gt M x (lt_of_not_ge hx)]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hxy (mul_nonneg zero_le_two hM)) _

/-- Huber loss is convex and nonnegative for a fixed nonnegative threshold.
Its epigraph is the projection of the epigraph of `z² + 2 M |x - z|`,
with equality attained at `z = max (-M) (min M x)`. -/
def huber (M : ℝ) (hM : 0 ≤ M) : Atom Set.univ .convex (Fn.huber M) where
  sound := by
    let cost := fun p : ℝ × ℝ => p.2 ^ (2 : Nat) + (2 * M) * |p.1 - p.2|
    refine Rewrite.convexOn_of_lifted_epigraph
      (lifted := {p : (ℝ × ℝ) × ℝ | cost (p.1.1, p.2) ≤ p.1.2}) ?_ ?_
    · intro x t
      change (x ∈ Set.univ ∧ Fn.huber M x ≤ t) ↔ ∃ z, cost (x, z) ≤ t
      simp only [Set.mem_univ, true_and]
      constructor
      · intro h
        let z := max (-M) (min M x)
        exact ⟨z, (Fn.huber_eq_square_add_abs_clamp M x hM).symm.le.trans h⟩
      · rintro ⟨z, h⟩
        exact (Fn.huber_le_square_add_abs M x z hM).trans h
    · have hSquare : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ (2 : Nat)) := square.sound
      have hAbs : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := abs.sound
      have hCost : ConvexOn ℝ Set.univ cost :=
        (hSquare.comp_affineMap (AffineMap.snd : ℝ × ℝ →ᵃ[ℝ] ℝ)).add
          ((hAbs.comp_affineMap (AffineMap.fst - AffineMap.snd : ℝ × ℝ →ᵃ[ℝ] ℝ)).smul
            (mul_nonneg zero_le_two hM))
      have hEpigraph : Convex ℝ {p : (ℝ × ℝ) × ℝ | cost p.1 ≤ p.2} := by
        simpa only [Set.mem_univ, true_and] using hCost.convex_epigraph
      let reorder : (ℝ × ℝ) × ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
        ((AffineMap.fst.comp AffineMap.fst).prod AffineMap.snd).prod
          (AffineMap.snd.comp AffineMap.fst)
      exact hEpigraph.affine_preimage reorder
  ranges := [{ target := Set.Ici 0, sound := fun x _ => Fn.huber_nonneg M x hM }]

/-- Huber loss is nondecreasing on the nonnegative half-line. -/
def huberNonneg (M : ℝ) (hM : 0 ≤ M) : Atom (Set.Ici 0) .convex (Fn.huber M) where
  sound := (huber M hM).sound.subset (fun _ _ => Set.mem_univ _) (convex_Ici 0)
  monotonicity := .increasing (by
    intro x hx y hy hxy
    apply huber_monotone_abs M hM
    rwa [abs_of_nonneg (show 0 ≤ x from hx), abs_of_nonneg (show 0 ≤ y from hy)])
  ranges := [{ target := Set.Ici 0, sound := fun x _ => Fn.huber_nonneg M x hM }]

/-- Huber loss is nonincreasing on the nonpositive half-line. -/
def huberNonpos (M : ℝ) (hM : 0 ≤ M) : Atom (Set.Iic 0) .convex (Fn.huber M) where
  sound := (huber M hM).sound.subset (fun _ _ => Set.mem_univ _) (convex_Iic 0)
  monotonicity := .decreasing (by
    intro x hx y hy hxy
    apply huber_monotone_abs M hM
    rw [abs_of_nonpos (show y ≤ 0 from hy), abs_of_nonpos (show x ≤ 0 from hx)]
    exact neg_le_neg hxy)
  ranges := [{ target := Set.Ici 0, sound := fun x _ => Fn.huber_nonneg M x hM }]

end

end Morew.DCP.Atoms
