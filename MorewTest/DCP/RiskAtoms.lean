/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.DCP
import MorewTest.DCP.CheckSupport

/-! Curvature, composition, and parameter boundaries for finite risk atoms. -/

namespace MorewTest.DCP.RiskAtoms

open Morew MorewTest.DCP.Check

run_elab do
  assertDCP (← `(fun x : ℝ => Fn.sumLargest 2 ![(x - 1) ^ 2 + 1, -3, Real.exp x])) .convex
  assertDCP (← `(fun (n k : ℕ) (x : Fin n → ℝ) =>
    Fn.sumLargest k (fun i => (x i) ^ 2 - 3))) .convex 2
  assertDCP (← `(fun x : ℝ => Fn.sumLargest 0 ![Real.sin x, -x ^ 2])) .constant
  assertDCP (← `(fun (n k : ℕ) (_hk : k = 0) (x : Fin n → ℝ) =>
    Fn.sumLargest k x)) .constant 3
  assertDCP (← `(fun (n k : ℕ) (_hk : n ≤ k) (x : Fin n → ℝ) =>
    Fn.sumLargest k (fun i => 2 * x i - 3))) .affine 3
  assertDCP (← `(fun (k : ℕ) (x : Fin 0 → ℝ) => Fn.sumLargest k x)) .constant 1

run_elab do
  assertDCP (← `(fun x : Fin 3 → ℝ => Fn.cvar 0 x)) .convex
  assertDCP (← `(fun (β : ℝ) (_hβ : 0 ≤ β ∧ β < 1) (x : Fin 1 → ℝ) =>
    Fn.cvar β x)) .convex 2
  assertDCP (← `(fun (n : ℕ) (_hn : 0 < n) (β : ℝ) (_hβ : 0 ≤ β ∧ β < 1)
    (x : Fin n → ℝ) => Fn.cvar β (fun i => (x i) ^ 2 - 3))) .convex 4

example {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    Fn.cvar 0 x = (∑ i, x i) / (n : ℝ) :=
  Fn.cvar_zero x hn

example (β : ℝ) (hβ : 0 ≤ β ∧ β < 1) (x : Fin 1 → ℝ) : Fn.cvar β x = x 0 := by
  have hmass : 0 < 1 - β := sub_pos.mpr hβ.2
  have hmass_le_one : 1 - β ≤ 1 := sub_le_self _ hβ.1
  rw [Fn.cvar_eq_interpolate_sumLargest β x 0 (by decide) hβ (by decide)
    (by simpa using hmass.le) (by simpa using hmass_le_one)]
  rw [Fn.sumLargest_zero_left, Fn.sumLargest_of_le 1 x le_rfl]
  simp [hmass.ne']

run_elab do
  assertRejected (← `(fun x : Fin 3 → ℝ =>
    Fn.sumLargest (if 0 ≤ x 0 then 1 else 2) x)) .convex
  assertRejected (← `(fun x : Fin 3 → ℝ => Fn.cvar 1 x)) .convex
  assertRejected (← `(fun x : Fin 3 → ℝ => Fn.cvar (-1 / 2) x)) .convex
  assertRejected (← `(fun x : Fin 0 → ℝ => Fn.cvar (1 / 2) x)) .convex
  assertRejected (← `(fun (n : ℕ) (x : Fin n → ℝ) => Fn.cvar (1 / 2) x)) .convex 1
  assertRejected (← `(fun x : ℝ × (Fin 3 → ℝ) => Fn.cvar x.1 x.2)) .convex

end MorewTest.DCP.RiskAtoms
