/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import Morew.Elab.DCP.Evidence.Bounds
import MorewTest.ElabSupport

/-! Strictness, normalization and proof witnesses for real DCP comparisons. -/

namespace MorewTest.DCP.Evidence

open Lean Lean.Meta Lean.Elab.Term Morew.Elab.DCP.Evidence

private meta def checkGoal (graph : Bounds.Graph) (goal : Expr) (success : Bool := true) :
    TermElabM Unit := do
  match ← Bounds.prove? graph goal with
  | none => if success then throwError "expected evidence for {goal}"
  | some proof =>
    unless success do throwError "unexpected evidence for {goal}"
    MorewTest.checkCompleteWithKernel proof "incomplete comparison proof"
    unless ← isDefEq (← inferType proof) goal do throwError "wrong comparison for {goal}"

private meta def check (term : TSyntax `term) (success : Bool := true) : TermElabM Unit := do
  let e ← MorewTest.Affine.elaborate term
  lambdaTelescope e fun args goal => do
    let proofs ← args.filterM fun x => do isProp (← inferType x)
    let graph ← Bounds.build proofs
    checkGoal graph goal success

run_elab do
  check (← `(fun (x y z : ℝ) (_ : x + 1 ≤ y) (_ : z > y - 1 / 2) => x + 1 / 2 < z))
  check (← `(fun (x y z : ℝ) (_ : z ≥ y - 1 / 2) (_ : x + 1 ≤ y) => x + 1 / 2 < z)) false
  check (← `(fun (x y z : ℝ) (_ : z ≥ y - 1 / 2) (_ : x + 1 ≤ y) => x + 1 / 2 ≤ z))
  check (← `(fun (x y : ℝ) (_ : x ≤ y) => 0 < y + 1 - (x + 1 / 2)))
  check (← `(fun (x y : ℝ) (_ : 0 < y - x) => x < y))
  check (← `(fun (x y : ℝ) (_ : x - y ≤ -2) => x + 1 < y))
  check (← `(fun (x y : ℝ) (_ : y = x + 1) => y - 1 = x))
  check (← `(fun (x y : ℝ) (_ : x ≤ y) => 0 < y - x)) false

run_elab do
  check (← `(fun (x y : ℝ) (_ : 1 ≤ y) (_ : y ≤ 2 * (x + 1) - 2) => 0 < x))
  check (← `(fun (x y : ℝ) (_ : x + y ≤ 4) => 0 < 5 - x - y))
  check (← `(fun (x y : ℝ) (_ : x + y ≤ 5) => 0 < 5 - x - y)) false
  check (← `(fun (x y : ℝ) (_ : x + y = 2) => 1 ≤ x + y))
  check (← `(fun (x y : ℝ) (_ : 1 ≤ y) (_ : 3 * x + 1 < 0) => x < y))
  check (← `(fun (x : ℝ) (_ : -2 * x ≤ -1) => 1 / 2 ≤ x))
  check (← `(fun (x : ℝ) (_ : 1 ≤ (2 : ℕ) • x) => 0 < x))
  check (← `(fun (x : ℝ) (_ : 1 ≤ ((3 / 2 : ℚ) : ℝ) * x) => 0 < x))
  check (← `(fun (x : ℝ) (_ : 1 ≤ @HSMul.hSMul ℕ ℝ ℝ ⟨fun _ a => -a⟩ 2 x) => 0 < x)) false

-- A common scale on a bounded sum survives addition of a separately bounded term.
run_elab do
  check (← `(fun (x y z : ℝ) (_ : 1 ≤ 2 * x + 2 * y) (_ : 0 ≤ z) =>
    0 < 2 * x + 2 * y + z - 1 / 2))
  check (← `(fun (x y z : ℝ) (_ : x + y ≤ 1) (_ : z ≤ 0) => 2 * x + 2 * y + z ≤ 2))
  check (← `(fun (x y z : ℝ) (_ : x + y ≤ 1) (_ : z ≤ 0) => 2 * x + 2 * y + z < 2)) false

run_elab do
  check (← `(fun (a b w : ℝ) (_ : 0 ≤ a) (_ : 0 < b) (_ : 3 ≤ w) => 0 < a + b + w - 3))
  check (← `(fun (a b w : ℝ) (_ : 3 ≤ w) (_ : 0 < b) (_ : 0 ≤ a) => 0 < w + b + a - 3))
  check (← `(fun (a b w : ℝ) (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : 3 ≤ w) => 0 < a + b + w - 3)) false
  check (← `(fun (x y : ℝ) (_ : 1 ≤ x) (_ : x ≤ 0) => 0 < y)) false

run_elab do
  check (← `(fun (a b x y : ℝ) (_ : x ≤ y) (_ : a * b < 0) => 0 < y - (x + a * b)))
  check (← `(fun (a b x y : ℝ) (_ : x ≤ y) (_ : a * b ≤ 0) => 0 < y - (x + a * b))) false
  check (← `(fun (a b x y : ℝ) (_ : x ≤ y) (_ : a * b < 0) => x + a * b < y))
  check (← `(fun (x : ℝ) (_ : 1 ≤ x) [LE ℝ] [LT ℝ] [PartialOrder ℝ] [Preorder ℝ] =>
    @LT.lt ℝ Real.instLT 0 (x - 1 / 2)))
  check (← `(fun (x y : ℝ) (_ : 1 ≤ y) (_ : y ≤ 3 * x) [OfNat ℝ 1] [Div ℝ] => 0 < x))
  check (← `(fun (x : ℝ) [u : OfNat ℝ 1] (_ : @OfNat.ofNat ℝ 1 u ≤ x) => 0 < x)) false

-- A bound on a complete expression must not expand the power during reconstruction.
run_elab do
  check (← `(fun (x : ℝ) (_ : 0 ≤ (1 + x) ^ 512) => 1 ≤ (1 + x) ^ 512 + 1))

-- Both sides of a weighted bound must preserve the sharing of repeated sums.
open Qq in
run_elab do
  withLocalDeclDQ `x q(ℝ) fun x => do
    let depth := 20
    let mut sum : Q(ℝ) := x
    for _ in [:depth] do sum := q($sum + $sum)
    let cap : Q(ℝ) ← mkNumeral q(ℝ) (2 ^ (depth + 1) + 1)
    withLocalDeclD `lo q(1 ≤ $x) fun lo =>
      withLocalDeclD `hi q($x ≤ 2) fun hi => do
        let graph ← Bounds.build #[lo, hi]
        checkGoal graph q(0 < $sum)
        checkGoal graph q($sum < $cap)

end MorewTest.DCP.Evidence
