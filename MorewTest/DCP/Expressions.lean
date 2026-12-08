/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import MorewTest.DCP.CheckSupport

/-! DCP expression analysis for scalar atoms, arithmetic, domains, and finite sums. -/

namespace MorewTest.DCP.Expressions

open Lean Lean.Meta Lean.Elab.Term
open MorewTest.DCP.Check

run_elab do
  assertDCP (← `(fun _ : ℝ => (3 : ℝ))) .constant
  assertDCP (← `(fun x : ℝ => 2 * x + 3)) .affine
  assertDCP (← `(fun x : ℝ => x ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => Real.exp x)) .convex
  assertDCP (← `(fun x : ℝ => |x|)) .convex
  assertDCP (← `(fun x : ℝ => x⁺)) .convex
  assertDCP (← `(fun x : ℝ => Real.exp (x ^ 2))) .convex
  assertDCP (← `(fun x : ℝ => (x ^ 2) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (-(x ^ 2)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => |x ^ 2|)) .convex
  assertDCP (← `(fun x : ℝ => max (x ^ 2) (Real.exp x))) .convex
  assertDCP (← `(fun x : ℝ => min (-(x ^ 2)) (-Real.exp x))) .concave
  assertDCP (← `(fun x : ℝ => (max (x ^ 2) (Real.exp x)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (max (Real.exp x) (x ^ 2)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (max x 0) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (min (-(x ^ 2)) (-Real.exp x)) ^ 2)) .convex
  assertRejected (← `(fun x : ℝ => (max x (-1)) ^ 2)) .convex

run_elab do
  assertDCP (← `(fun x : ℝ => -(x ^ 2))) .concave
  assertDCP (← `(fun x : ℝ => x ^ 2 + Real.exp x)) .convex
  assertDCP (← `(fun x : ℝ => x ^ 2 - (-Real.exp x))) .convex
  assertDCP (← `(fun x : ℝ => 2 * (x ^ 2))) .convex
  assertDCP (← `(fun x : ℝ => (x ^ 2) * 2)) .convex
  assertDCP (← `(fun x : ℝ => (-2) * (x ^ 2))) .concave
  assertDCP (← `(fun x : ℝ => ((2 : ℝ) • (x ^ 2)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => ((-2 : ℝ) • (x ^ 2)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (x ^ 2) / 2)) .convex
  assertDCP (← `(fun x : ℝ => (x ^ 2) / (-2))) .concave
  assertDCP (← `(fun x : ℝ => (x ^ 2) / 0)) .convex
  assertDCP (← `(fun (a : ℝ) (_ha : 0 ≤ a) (x : ℝ) => a * (x ^ 2))) .convex 2
  assertRejected (← `(fun (a : ℝ) (x : ℝ) => a * (x ^ 2))) .convex 1

-- Zero scaling can use either sign rule according to the operand's curvature.
run_elab do
  for term in #[
      ← `(fun x : ℝ => (0 : ℝ) * (x ^ 2)),
      ← `(fun x : ℝ => (x ^ 2) * (0 : ℝ)),
      ← `(fun x : ℝ => (0 : ℝ) • (x ^ 2)),
      ← `(fun x : ℝ => (x ^ 2) / (0 : ℝ))] do
    assertDCP term .concave
  for term in #[
      ← `(fun x : ℝ => (0 : ℝ) * (-(x ^ 2))),
      ← `(fun x : ℝ => (-(x ^ 2)) * (0 : ℝ)),
      ← `(fun x : ℝ => (0 : ℝ) • (-(x ^ 2))),
      ← `(fun x : ℝ => (-(x ^ 2)) / (0 : ℝ))] do
    assertDCP term .convex
  assertDCP (← `(fun (a : ℝ) (_ha : 0 ≤ a) (_ha' : a ≤ 0) (x : ℝ) =>
    a * (x ^ 2))) .concave 3
  assertRejected (← `(fun (a : ℝ) (_ha : 0 ≤ a) (x : ℝ) => a * (x ^ 2))) .concave 2

-- Unrelated local order instances do not alter canonical real arithmetic evidence.
run_elab do
  assertDCP (← `(fun [LE ℝ] [LT ℝ] [Preorder ℝ] (x : ℝ) => (2 : ℝ) * x ^ 2)) .convex 3
  let expression ← MorewTest.Affine.elaborate (← `(fun [LT ℝ] (x : ℝ) => Real.log (x + 2)))
  lambdaBoundedTelescope expression 1 fun _ source => do
    let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
    let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
    check source { domain, convexity } .concave

-- Canonical source operations and domains retain their order under unrelated instances.
run_elab do
  for term in #[
      ← `(fun x : ℝ => Real.exp (x ^ 2)),
      ← `(fun x : ℝ => (-(x ^ 2)) ^ 2),
      ← `(fun x : ℝ => max (x ^ 2) (Real.exp x)),
      ← `(fun x : ℝ => 2 * (x ^ 2) + (x ^ 2) / 2),
      ← `(fun x : ℝ => ∑ _i : Fin 2, x ^ 2)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    for order in #[← `(LE ℝ), ← `(LT ℝ), ← `(Preorder ℝ),
        ← `(PartialOrder ℝ), ← `(LinearOrder ℝ)] do
      let type ← MorewTest.Affine.elaborate order
      withLocalDecl `ambientOrder .instImplicit type fun _ => do
        check source domain .convex

run_elab do
  assertDCP (← `(fun x : Fin 3 → ℝ => ∑ i, (x i) ^ 2)) .convex
  assertDCP (← `(fun x : Fin 0 → ℝ => ∑ i, (x i) ^ 2)) .convex
  assertDCP (← `(fun (n : ℕ) (x : Fin n → ℝ) => ∑ i, Real.exp (x i))) .convex 1
  assertDCP (← `(fun (s : Finset ℕ) (x : ℝ) => ∑ _i ∈ s, x ^ 2)) .convex 1

run_elab do
  assertDCPOn (← `(fun x : ℝ => Real.log x)) (← `(Set.Ioi (0 : ℝ)))
    (← `(convex_Ioi (𝕜 := ℝ) (0 : ℝ))) .concave
  assertDCPOn (← `(fun x : ℝ => Real.sqrt x)) (← `(Set.Ici (0 : ℝ)))
    (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))) .concave
  assertDCPOn (← `(fun x : ℝ => Real.sqrt (min x (2 * x)))) (← `(Set.Ici (0 : ℝ)))
    (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))) .concave
  assertDCPOn (← `(fun x : ℝ => Real.log (min x (2 * x)))) (← `(Set.Ioi (0 : ℝ)))
    (← `(convex_Ioi (𝕜 := ℝ) (0 : ℝ))) .concave
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => Real.sqrt (min x (-1))))
  let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
  MorewTest.DCP.Check.check source { domain, convexity } .concave false
  assertRejected (← `(fun x : ℝ => Real.log x)) .concave
  assertRejected (← `(fun x : ℝ => Real.sqrt x)) .concave
  assertRejected (← `(fun x : ℝ => Real.exp x)) .concave
  assertRejected (← `(fun x : ℝ => Real.sin x)) .convex
  assertRejected (← `(fun x : ℝ × ℝ => x.1 * x.2)) .convex
  assertRejected (← `(fun x : ℝ => (x ^ 2) / x)) .convex

-- Intersection membership retains the coordinate evidence of a product domain.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : Fin 2 → ℝ => Real.log (x 0)))
  let domain ← MorewTest.Affine.elaborate
    (← `(Set.pi Set.univ (fun _ : Fin 2 => Set.Ioi (0 : ℝ)) ∩ Set.univ))
  let convexity ← MorewTest.Affine.elaborate (← `(show Convex ℝ
      (Set.pi Set.univ (fun _ : Fin 2 => Set.Ioi (0 : ℝ)) ∩ Set.univ) from
    (convex_pi (fun _ _ => convex_Ioi (0 : ℝ))).inter convex_univ))
  check source { domain, convexity } .concave
  let domain ← MorewTest.Affine.elaborate
    (← `(Set.pi Set.univ (fun _ : Fin 2 => Set.Ici (0 : ℝ)) ∩ Set.univ))
  let convexity ← MorewTest.Affine.elaborate (← `(show Convex ℝ
      (Set.pi Set.univ (fun _ : Fin 2 => Set.Ici (0 : ℝ)) ∩ Set.univ) from
    (convex_pi (fun _ _ => convex_Ici (0 : ℝ))).inter convex_univ))
  check source { domain, convexity } .concave false

-- Typed operation instances are part of the source expression.
run_elab do
  assertRejected (← `(fun x : ℝ =>
    letI : HPow ℝ ℕ ℝ := ⟨fun _ _ => 0⟩
    x ^ (2 : ℕ))) .convex
  assertRejected (← `(fun x : ℝ =>
    letI : Max ℝ := ⟨fun a b => a - b⟩
    max (x ^ 2) (Real.exp x))) .convex
  assertRejected (← `(fun x : ℝ =>
    letI : HMul ℝ ℝ ℝ := ⟨fun a b => a - b⟩
    (2 : ℝ) * (x ^ 2))) .convex
  assertRejected (← `(fun x : ℝ =>
    letI : HSMul ℝ ℝ ℝ := ⟨fun a b => a - b⟩
    (2 : ℝ) • (x ^ 2))) .convex

noncomputable section

open Morew.DCP

private def rangeRise (x : ℝ) : ℝ := Real.exp x

@[morew_dcp] private def zRangeRise : Atom Set.univ .convex rangeRise where
  sound := convexOn_exp
  ranges := [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]

private def aRangeRise : Atom Set.univ .convex rangeRise where
  sound := convexOn_exp

-- Range metadata works before and after an earlier-sorting curvature atom is registered.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (rangeRise x) ^ 2))
  let domain ← univDomain source
  check source domain .convex
  check source domain .convex true (some { maxExpansionDepth := 0 })

attribute [morew_dcp] aRangeRise

run_elab do
  for term in #[
      ← `(fun x : ℝ => (rangeRise x) ^ 2),
      ← `(fun x : ℝ => (2 * rangeRise x + rangeRise (-x)) ^ 2),
      ← `(fun x : Fin 2 → ℝ => (∑ i, rangeRise (x i)) ^ 2)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .convex
    check source domain .convex true (some { maxExpansionDepth := 0 })

private def guardedRise (_a x : ℝ) : ℝ := Real.exp x

@[morew_dcp] private def aGuardedRise (a : ℝ) :
    Atom Set.univ .convex (guardedRise a) where
  sound := convexOn_exp

@[morew_dcp] private def zGuardedRise (a : ℝ) (_ha : 0 < a) :
    Atom (Set.Iic 0) .convex (guardedRise a) where
  sound := convexOn_exp.subset (fun _ _ => Set.mem_univ _) (convex_Iic (0 : ℝ))
  ranges := [{
    target := Set.Ioc 0 1 ∩ Set.univ
    sound := fun x hx => ⟨⟨Real.exp_pos x, Real.exp_le_one_iff.mpr hx⟩, Set.mem_univ _⟩ }]

-- Range facts retain interval bounds and conjunctions, and require every premise.
run_elab do
  let domain ← MorewTest.Affine.elaborate (← `(Set.Iic (0 : ℝ)))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_Iic (𝕜 := ℝ) (0 : ℝ)))
  for (term, parameterCount, success) in #[
      (← `(fun (a : ℝ) (_ha : 0 < a) (x : ℝ) => (guardedRise a x) ^ 2), 2, true),
      (← `(fun (a : ℝ) (x : ℝ) => (guardedRise a x) ^ 2), 1, false)] do
    let expression ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope expression parameterCount fun _ source => do
      check source { domain, convexity } .convex success (some { maxExpansionDepth := 0 })
      check source (← univDomain source) .convex false (some { maxExpansionDepth := 0 })

end

end MorewTest.DCP.Expressions
