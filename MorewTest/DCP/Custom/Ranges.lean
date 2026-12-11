/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import MorewTest.DCP.CheckSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-! Scoped output ranges and range search budgets for custom DCP atoms. -/

namespace MorewTest.DCP.Custom.Ranges

open Morew Morew.DCP
open Lean Lean.Meta Lean.Elab.Term
open MorewTest.DCP.Check

noncomputable section

private def rise (x : ℝ) : ℝ := Real.exp x

@[morew_dcp] private def riseAtom : Atom Set.univ .convex rise where
  sound := convexOn_exp
  monotonicity := .increasing (Real.exp_monotone.monotoneOn Set.univ)
  ranges := [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]

private def one (_ : ℝ) : ℝ := 1

@[morew_dcp] private def oneAtom : Atom Set.univ .constant one where
  sound := Curvature.Holds.const .constant convex_univ 1
  monotonicity := .increasing (fun _ _ _ _ _ => le_rfl)
  ranges := [{ target := Set.Ioi 0, sound := fun _ _ => zero_lt_one }]

-- Summation retains custom child ranges under its index and membership binders.
run_elab do
  for term in #[
      ← `(fun (n : Nat) (s : Finset (Fin n)) (x : Fin n → ℝ) => (∑ i ∈ s, rise (x i)) ^ 2),
      ← `(fun (n : Nat) (s : Finset (Fin n)) (x : Fin n → ℝ) => (1 + ∑ i ∈ s, rise (x i)) ^ 2)] do
    let family ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope family 2 fun _ source => do
      check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })

private def uniformSum {n : Nat} (x : Fin n → ℝ) : ℝ := ∑ i, x i

@[morew_dcp] private def uniformSumAtom (n : Nat) :
    Atom (Set.pi Set.univ (fun _ : Fin n => Set.Ici 0)) .convex (uniformSum (n := n)) where
  sound := by
    have domain : Convex ℝ (Set.pi Set.univ (fun _ : Fin n => Set.Ici (0 : ℝ))) :=
      convex_pi (fun _ _ => convex_Ici 0)
    exact Curvature.Holds.sum .convex Finset.univ domain (fun i _ =>
      (Curvature.Holds.affineMap (AffineMap.proj i : (Fin n → ℝ) →ᵃ[ℝ] ℝ) domain).1)
  monotonicity := .args (fun _ => .increasing) (by
    intro x _ y _ hxy
    exact Finset.sum_le_sum (fun i _ => hxy i))
  ranges := [{
    target := Set.Ici 0
    sound := fun _ hx => Finset.sum_nonneg (fun i _ => hx i (Set.mem_univ i)) }]

-- A symbolic family uses uniform directions and child ranges to meet a product domain.
run_elab do
  for term in #[
      ← `(fun (n : Nat) (x : Fin n → ℝ) => (uniformSum (fun i => rise (x i))) ^ 2),
      ← `(fun (n : Nat) (x : Fin n → ℝ) => uniformSum (fun i =>
        Real.cosh (x i) + Real.cosh (x i + 1) + Real.cosh (x i + 2) +
          Real.cosh (x i + 3) - 4)),
      ← `(fun (n : Nat) (x : ℝ) => uniformSum (n := n) (fun _i =>
        Real.cosh x + Real.cosh (x + 1) + Real.cosh (x + 2) + Real.cosh (x + 3) - 4))] do
    let family ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope family 1 fun _ source => do
      check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })

-- Constant-coordinate composition retains child ranges for a symbolic product domain.
section
attribute [local irreducible] one
run_elab do
  let family ← MorewTest.Affine.elaborate (←
    `(fun (n : Nat) (x : Fin n → ℝ) => uniformSum (fun i => one (x i))))
  lambdaBoundedTelescope family 1 fun _ source => do
    check source (← univDomain source) .constant
    check source (← univDomain source) .constant true (some { maxExpansionDepth := 0 })
end

-- A sum's scoped child ranges remain usable when the summand omits the index.
run_elab do
  for term in #[
      ← `(fun (s : Finset ℕ) (x : ℝ) => (∑ _i ∈ s, rise x) ^ 2),
      ← `(fun (s : Finset ℕ) (x : ℝ) => (∑ _i ∈ s, 2 * rise x) ^ 2)] do
    let expression ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope expression 1 fun _ source => do
      check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (s : Finset ℕ) (t : ℕ → Finset ℕ) (x : ℝ) =>
      (∑ i ∈ s, ∑ _j ∈ t i, rise x) ^ 2))
  lambdaBoundedTelescope expression 2 fun _ source => do
    check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })

private def positiveCap (_strictFirst : Bool) (x : ℝ) : ℝ := 2 - x ^ 2

@[morew_dcp] private def positiveCapAtom (strictFirst : Bool) :
    Atom (Set.Icc (-1) 1) .concave (positiveCap strictFirst) where
  sound := by
    have square : ConvexOn ℝ (Set.Icc (-1) 1) (fun x : ℝ => x ^ 2) :=
      (show ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) from Atoms.square.sound).subset
        (fun _ _ => Set.mem_univ _) (convex_Icc (-1) 1)
    exact (concaveOn_const 2 (convex_Icc (-1) 1)).sub square
  ranges := by
    let positive : RangeFact (Set.Icc (-1) 1) (positiveCap strictFirst) := {
      target := Set.Ioi 0
      sound := by
        intro x hx
        change 0 < 2 - x ^ 2
        have bound := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)
        nlinarith }
    let upper : RangeFact (Set.Icc (-1) 1) (positiveCap strictFirst) := {
      target := Set.Iic 2
      sound := fun x _ => sub_le_self _ (sq_nonneg x) }
    exact if strictFirst then [positive, upper] else [upper, positive]

section
attribute [local irreducible] positiveCap

-- A whole-domain obligation can use a range in either order, including weakening strictness.
run_elab do
  let domain ← `(Set.Icc (-1 : ℝ) 1)
  let convexity ← `(convex_Icc (𝕜 := ℝ) (-1 : ℝ) 1)
  for order in #[← `(false), ← `(true)] do
    onWithoutExpansion (← `(fun x : ℝ => Real.log (positiveCap $order x))) domain convexity .concave
    onWithoutExpansion (← `(fun x : ℝ => Real.sqrt (positiveCap $order x))) domain convexity .concave
    -- Positivity of the weighted argument uses the range at its evaluation point.
    onWithoutExpansion (← `(fun x : ℝ => Real.log (2 * positiveCap $order x)))
      domain convexity .concave
    onWithoutExpansion (← `(fun x : ℝ => Real.log (positiveCap $order x * 2)))
      domain convexity .concave
  -- Output ranges cannot establish their own missing input-domain premise.
  withoutExpansion (← `(fun x : ℝ => Real.log (positiveCap false x))) .concave false
  withoutExpansion (← `(fun x : ℝ => Real.sqrt (positiveCap false x))) .concave false

end

private def weightedMean (x y : ℝ) : ℝ := x ^ (1 / 3 : ℝ) * y ^ (1 - 1 / 3 : ℝ)

@[morew_dcp] private def weightedMeanAtom :
    Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} .concave (fun x => weightedMean (x 0) (x 1)) :=
  Atoms.weightedGeoMeanNotation (1 / 3) (by norm_num)

-- The range for a coordinate atom must remain visible in arithmetic on its original application.
run_elab do
  onWithoutExpansion (← `(fun p : ℝ × ℝ => Real.log (1 + weightedMean p.1 p.2)))
    (← `(Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (← `((convex_Ici (𝕜 := ℝ) (0 : ℝ)).prod (convex_Ici (𝕜 := ℝ) (0 : ℝ)))) .concave

private def expWithRanges (count : Nat) : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  ranges := List.replicate count { target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }

-- A standalone certificate has no consumer for its optional output ranges.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => Real.exp x))
  let domain ← univDomain source
  let atom ← mkAppM ``expWithRanges #[mkNatLit 128]
  check source domain .convex true (some { maxSearchSteps := 24 })
    (selection? := some (.certificate atom))

-- A strict range that does not match the domain leaves the budget for sign reasoning.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (Real.exp x) ^ 2))
  check source (← univDomain source) .convex true
    (some { maxExpansionDepth := 0, maxSearchSteps := 14 })

private def shiftedCosh (_strongFirst : Bool) (x : ℝ) : ℝ := Real.cosh x

@[morew_dcp] private def shiftedCoshAtom (strongFirst : Bool) :
    Atom Set.univ .convex (shiftedCosh strongFirst) where
  sound := Morew.DCP.Atoms.cosh.sound
  ranges := by
    let strong : RangeFact Set.univ (shiftedCosh strongFirst) :=
      { target := Set.Ici 1, sound := fun x _ => Real.one_le_cosh x }
    let weak : RangeFact Set.univ (shiftedCosh strongFirst) :=
      { target := Set.Ici 0, sound := fun x _ => (Real.cosh_pos x).le }
    exact if strongFirst then strong :: List.replicate 256 weak else [weak, strong]

-- A usable checked bound closes arithmetic without visiting the remaining ranges.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (shiftedCosh true x - 1) ^ 2))
  check source (← univDomain source) .convex true
    (some { maxExpansionDepth := 0, maxSearchSteps := 96 })
  let family ← MorewTest.Affine.elaborate (←
    `(fun (y : ℝ) (_hy : 0 ≤ y) (x : ℝ) => (shiftedCosh true x + y - 1) ^ 2))
  lambdaBoundedTelescope family 2 fun _ source => do
    check source (← univDomain source) .convex true
      (some { maxExpansionDepth := 0, maxSearchSteps := 96 })

section
attribute [local irreducible] shiftedCosh rise

-- Affine arithmetic can use a later, stronger interval in either summand order.
run_elab do
  withoutExpansion (← `(fun x : ℝ => (rise x + shiftedCosh false x - 1) ^ 2)) .convex
  withoutExpansion (← `(fun x : ℝ => (shiftedCosh false x + rise x - 1) ^ 2)) .convex
  withoutExpansion (← `(fun x : ℝ => (max (rise x) (shiftedCosh false x)) ^ 2)) .convex
  withoutExpansion (← `(fun x : ℝ => (max (shiftedCosh false x) (rise x)) ^ 2)) .convex
  -- The lower bound of 1 for the hyperbolic cosine does not apply to the exponential.
  withoutExpansion (← `(fun x : ℝ => (rise x + shiftedCosh false x - 2) ^ 2)) .convex false

end

private def deferredExp (x : ℝ) : ℝ := Real.exp x

private def deferredExpRanges : Nat → List (RangeFact Set.univ deferredExp)
  | 0 => [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]
  | n + 1 => deferredExpRanges n

@[morew_dcp] private def deferredExpAtom : Atom Set.univ .convex deferredExp where
  sound := convexOn_exp
  ranges := deferredExpRanges 512

-- An expensive optional range must leave available local domain evidence usable.
run_elab do
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (_h : Set.MapsTo deferredExp Set.univ (Set.Ici (0 : ℝ))) (x : ℝ) => (deferredExp x) ^ 2))
  lambdaBoundedTelescope expression 1 fun _ source => do
    check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })

private def nativeExpRangeDelay : Nat → List (RangeFact Set.univ Real.exp)
  | 0 => []
  | n + 1 => nativeExpRangeDelay n

private def expWithDelayedRanges : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  ranges := nativeExpRangeDelay 100000

private def expWithDelayedTail : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  ranges := { target := Set.univ, sound := fun _ _ => Set.mem_univ _ } :: nativeExpRangeDelay 100000

private def expWithTrivialRanges : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  ranges := List.replicate 128 { target := Set.univ, sound := fun _ _ => Set.mem_univ _ }

-- Intrinsic sign rules remain available when optional ranges add no usable facts.
section
attribute [-morew_dcp] Morew.DCP.Atoms.exp

section
attribute [local morew_dcp] expWithDelayedRanges
run_elab withoutExpansion (← `(fun x : ℝ => (1 + Real.exp x) ^ 2)) .convex
end

section
attribute [local morew_dcp] expWithDelayedTail
run_elab withoutExpansion (← `(fun x : ℝ => (1 + Real.exp x) ^ 2)) .convex
end

section
attribute [local morew_dcp] expWithTrivialRanges
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (1 + Real.exp x) ^ 2))
  let domain ← univDomain source
  for config in #[{ maxExpansionDepth := 0 }, { maxExpansionDepth := 0, maxSearchSteps := 96 }] do
    check source domain .convex (config? := some config)
      (selection? := some (.declaration ``Morew.DCP.Atoms.squareNonneg))
end

end

end

end MorewTest.DCP.Custom.Ranges
