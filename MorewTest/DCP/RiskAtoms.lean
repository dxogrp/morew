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
  assertDCP (← `(fun (n : ℕ) (x : Fin n → ℝ) => Fn.sumLargest n x)) .affine 1
  assertDCP (← `(fun (n : ℕ) (x : Fin n → ℝ) => Fn.sumLargest (n + 1) x)) .affine 1
  assertDCP (← `(fun (n k : ℕ) (_hk : n ≤ k) (x : Fin n → ℝ) =>
    Fn.sumLargest k (fun i => 2 * x i - 3))) .affine 3
  assertDCP (← `(fun (k : ℕ) (x : Fin 0 → ℝ) => Fn.sumLargest k x)) .constant 1

run_elab do
  assertDCP (← `(fun x : Fin 3 → ℝ => Fn.cvar 0 x)) .affine
  assertDCP (← `(fun (n : ℕ) (_hn : 0 < n) (β : ℝ) (_hβ : β = 0)
    (x : Fin n → ℝ) => Fn.cvar β x)) .affine 4
  assertDCP (← `(fun (β : ℝ) (_hβ : 0 ≤ β ∧ β < 1) (x : Fin 1 → ℝ) =>
    Fn.cvar β x)) .affine 2
  assertDCP (← `(fun (n : ℕ) (_hn : 0 < n) (β : ℝ) (_hβ : 0 ≤ β ∧ β < 1)
    (x : Fin n → ℝ) => Fn.cvar β (fun i => (x i) ^ 2 - 3))) .convex 4

example {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    Fn.cvar 0 x = (∑ i, x i) / (n : ℝ) :=
  Fn.cvar_zero x hn

run_elab do
  assertDCP (← `(fun x : Fin 3 → ℝ => (Fn.sumLargest 2 (fun i => (x i) ^ 2)) ^ 2)) .convex
  assertDCP (← `(fun x : Fin 3 → ℝ => (Fn.cvar 0.95 (fun i => (x i) ^ 2)) ^ 2)) .convex
  assertDCPOn (← `(fun x : ℝ => (Fn.cvar 0.9 ![1 + x, 1 - x, (x - 1) ^ 2]) ^ 2))
    (← `((Set.univ ∩ {x : ℝ | -1 ≤ x}) ∩ {x : ℝ | x ≤ 1}))
    (← `(((convex_univ : Convex ℝ (Set.univ : Set ℝ)).inter
      (convex_Ici (-1 : ℝ))).inter (convex_Iic (1 : ℝ)))) .convex
  assertRejected (← `(fun x : Fin 3 → ℝ =>
    (Fn.sumLargest 2 (fun i => (x i) ^ 2 - 3)) ^ 2)) .convex
  assertRejected (← `(fun x : Fin 3 → ℝ =>
    (Fn.cvar 0.95 (fun i => (x i) ^ 2 - 3)) ^ 2)) .convex

run_elab do
  assertRejected (← `(fun x : Fin 3 → ℝ =>
    Fn.sumLargest (if 0 ≤ x 0 then 1 else 2) x)) .convex
  assertRejected (← `(fun x : Fin 3 → ℝ => Fn.cvar 1 x)) .convex
  assertRejected (← `(fun x : Fin 3 → ℝ => Fn.cvar (-1 / 2) x)) .convex
  assertRejected (← `(fun x : Fin 0 → ℝ => Fn.cvar (1 / 2) x)) .convex
  assertRejected (← `(fun (n : ℕ) (x : Fin n → ℝ) => Fn.cvar (1 / 2) x)) .convex 1
  assertRejected (← `(fun x : ℝ × (Fin 3 → ℝ) => Fn.cvar x.1 x.2)) .convex

end MorewTest.DCP.RiskAtoms
