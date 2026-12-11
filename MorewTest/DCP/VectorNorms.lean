/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.DCP
import MorewTest.DCP.CheckSupport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Curvature, composition, and source instance regressions for finite vector norms. -/

namespace MorewTest.DCP.VectorNorms

open Morew Morew.DCP MorewTest.DCP.Check
open scoped ENNReal

run_elab do
  for term in #[
      ← `(fun x : Fin 2 → ℝ => Fn.norm1 x),
      ← `(fun x : Fin 2 → ℝ => Fn.norm2 x),
      ← `(fun x : Fin 2 → ℝ => Fn.normInf x),
      ← `(fun x : Fin 2 → ℝ => ‖x‖),
      ← `(fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖),
      ← `(fun x : Fin 2 → ℝ => ‖WithLp.toLp 1 x‖),
      ← `(fun x : Fin 2 → ℝ => ‖WithLp.toLp 2 x‖),
      ← `(fun x : Fin 2 → ℝ => ‖WithLp.toLp ∞ x‖)] do
    assertDCP term .convex

private theorem piNorm_three_four : ‖(![3, 4] : Fin 2 → ℝ)‖ = 4 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num
  · simpa using norm_le_pi_norm (![3, 4] : Fin 2 → ℝ) 1

example : ‖WithLp.toLp 1 (![3, 4] : Fin 2 → ℝ)‖ = 7 := by
  change Fn.norm1 ![3, 4] = 7
  norm_num [Fn.norm1_eq_sum_abs, Fin.sum_univ_succ]

example : ‖(WithLp.toLp 2 ![3, 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
  change Fn.norm2 ![3, 4] = 5
  apply (sq_eq_sq₀ (Fn.norm2_nonneg _) (by norm_num)).mp
  norm_num [Fn.norm2_sq_eq_sum, Fin.sum_univ_succ]

example : ‖WithLp.toLp ∞ (![3, 4] : Fin 2 → ℝ)‖ = 4 :=
  (PiLp.norm_toLp _).trans piNorm_three_four

-- Absolute coordinates can have different curvature and sign certificates.
run_elab do
  assertDCP (← `(fun x : Fin 3 → ℝ =>
    (Fn.norm2 ![(x 0) ^ 2, -Real.exp (x 1), x 2]) ^ 2)) .convex
  assertDCP (← `(fun (n : ℕ) (x : Fin n → ℝ) =>
    Fn.norm1 (fun i => (x i) ^ 2))) .convex 1
  assertDCP (← `(fun (n : ℕ) (x : Fin n → ℝ) =>
    Fn.normInf (fun i => -Real.exp (x i)))) .convex 1
  assertRejected (← `(fun x : ℝ => Fn.norm2 ![x ^ 2 - 1, -(x ^ 2)])) .convex

run_elab do
  let box ← `(
    ((((Set.univ : Set (ℝ × ℝ)) ∩ {v | 0 ≤ v.1}) ∩ {v | v.1 ≤ 2}) ∩ {v | 0 ≤ v.2}) ∩
      {v | v.2 ≤ 2})
  assertDCPOn (← `(fun x : ℝ × ℝ => Fn.norm1 ![max (x.1 - 1) 0])) box
    (← `(let fst := LinearMap.fst ℝ ℝ ℝ
         let snd := LinearMap.snd ℝ ℝ ℝ
         let univ : Convex ℝ (Set.univ : Set (ℝ × ℝ)) := convex_univ
         (((univ.inter ((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage fst)).inter
           ((convex_Iic (𝕜 := ℝ) (2 : ℝ)).linear_preimage fst)).inter
           ((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage snd)).inter
           ((convex_Iic (𝕜 := ℝ) (2 : ℝ)).linear_preimage snd))) .convex

run_elab do
  assertDCP (← `(fun (n : ℕ) (p : ℝ≥0∞) (_hp : 1 < p.toReal) (x : Fin n → ℝ) =>
    ‖WithLp.toLp p (fun i => (x i) ^ 2)‖)) .convex 3
  assertDCP (← `(fun (p : ℝ≥0∞) (_hp : 1 < p) (_finite : p < ∞) (x : Fin 3 → ℝ) =>
    ‖WithLp.toLp p x‖)) .convex 3
  assertDCP (← `(fun (p : ℝ≥0∞) (_hp : 1 ≤ p) (_finite : p ≠ ∞) (x : Fin 3 → ℝ) =>
    ‖WithLp.toLp p x‖)) .convex 3
  assertDCP (← `(fun (p : ℝ≥0∞) [Fact (1 ≤ p)] (_finite : p < ∞) (x : Fin 3 → ℝ) =>
    ‖WithLp.toLp p x‖)) .convex 3
  assertDCP (← `(fun (p : ℝ≥0∞) (_bounds : p ∈ Set.Ico 1 ∞) (x : Fin 3 → ℝ) =>
    ‖WithLp.toLp p x‖)) .convex 2
  assertDCP (← `(fun (p : ℝ) (_hp : 1 < p) (x : Fin 3 → ℝ) =>
    ‖WithLp.toLp (ENNReal.ofReal p) x‖)) .convex 2
  assertDCP (← `(fun x : Fin 3 → ℝ => ‖WithLp.toLp (ENNReal.ofReal (3 / 2)) x‖)) .convex
  assertDCP (← `(fun x : Fin 3 → ℝ => ‖WithLp.toLp 1.5 x‖)) .convex
  assertDCP (← `(fun x : Fin 3 → ℝ => ‖WithLp.toLp 1.0 x‖)) .convex
  assertDCP (← `(fun (n : ℕ) (x : Fin n → ℝ) =>
    ‖WithLp.toLp (3 / 2) (fun i => (x i) ^ 2)‖)) .convex 1
  assertRejected (← `(fun (p : ℝ≥0∞) (x : Fin 2 → ℝ) => ‖WithLp.toLp p x‖)) .convex 1
  assertRejected (← `(fun (p : ℝ≥0∞) (_hp : 1 < p) (x : Fin 3 → ℝ) =>
    ‖WithLp.toLp p x‖)) .convex 2
  assertRejected (← `(fun x : ℝ × (Fin 3 → ℝ) =>
    ‖WithLp.toLp (ENNReal.ofReal (1 + |x.1|)) x.2‖)) .convex
  assertRejected (← `(fun x : Fin 2 → ℝ => ‖WithLp.toLp (1 / 2) x‖)) .convex

run_elab do
  assertDCP (← `(fun x : Fin 0 → ℝ => Fn.norm1 x + Fn.norm2 x + Fn.normInf x)) .convex
  assertDCP (← `(fun x : Fin 0 → ℝ => Fn.norm2 x)) .constant
  assertDCP (← `(fun x : Fin 0 → ℝ => ‖WithLp.toLp (3 / 2) x‖)) .convex

example (x : Fin 0 → ℝ) (p : ℝ≥0∞) (hp : 1 < p.toReal) : ‖WithLp.toLp p x‖ = 0 := by
  rw [PiLp.norm_eq_sum (zero_lt_one.trans hp)]
  simp [(zero_lt_one.trans hp).ne.symm]

run_elab do
  assertDCP (← `(fun x : Fin 2 → ℝ =>
    letI : Norm (Fin 2 → ℝ) := ⟨fun y => -((y 0) ^ 2)⟩
    Fn.normInf x)) .convex
  assertRejected (← `(fun x : Fin 2 → ℝ =>
    letI : Norm (Fin 2 → ℝ) := ⟨fun y => -((y 0) ^ 2)⟩
    ‖x‖)) .convex
  assertRejected (← `(fun x : Fin 2 → ℝ =>
    letI : Norm (EuclideanSpace ℝ (Fin 2)) := ⟨fun y => -((y 0) ^ 2)⟩
    ‖WithLp.toLp 2 x‖)) .convex

end MorewTest.DCP.VectorNorms
