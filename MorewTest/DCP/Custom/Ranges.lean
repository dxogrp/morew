/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import MorewTest.DCP.CheckSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-! Scoped output ranges and interval bounds for custom DCP atoms. -/

namespace MorewTest.DCP.Custom.Ranges

open Morew Morew.DCP
open Lean Lean.Meta Lean.Elab.Term
open MorewTest.DCP.Check

noncomputable section

-- A failed composition rolls back auxiliary simplification lemmas.
-- The next variant must reconstruct any fixed ranges that used them.
private def gain (a : ℝ) : ℝ := Real.exp a

@[morew_dcp] private def gainAtom :
    Atom {a | a ∈ (Set.univ : Set ℝ) ∧ a ∈ (Set.univ : Set ℝ)} .convex gain where
  sound := by
    have hu : {a | a ∈ (Set.univ : Set ℝ) ∧ a ∈ (Set.univ : Set ℝ)} = Set.univ := by ext; simp
    rw [hu]
    exact Atoms.exp.sound
  ranges := [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]

attribute [local irreducible] gain in
run_elab assertDCP (← `(fun (a x : ℝ) => ((gain a + 1) * Real.exp x) ^ 2)) .convex 1

-- Computing optional ranges must not prevent use of the atom itself.
private def delayed : ℕ → List (RangeFact Set.univ Real.exp)
  | 0 => []
  | n + 1 => delayed n

private def delayedExp : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  ranges := { target := Set.univ, sound := fun _ _ => Set.mem_univ _ } :: delayed 100000

section
attribute [-morew_dcp] Morew.DCP.Atoms.exp
attribute [local morew_dcp] delayedExp

run_elab assertDCP (← `(fun x : ℝ => (1 + Real.exp x) ^ 2)) .convex

end

private def rise (x : ℝ) : ℝ := Real.exp x

@[morew_dcp] private def riseAtom : Atom Set.univ .convex rise where
  sound := convexOn_exp
  monotonicity := .increasing (Real.exp_monotone.monotoneOn Set.univ)
  ranges := [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]

section
-- This later variant alone would exceed the work available to each check.
-- A root needs no output ranges, and riseAtom suffices for the square's domain.
@[local morew_dcp] private def zRise : Atom Set.univ .convex rise where
  sound := convexOn_exp
  ranges := List.replicate 256 { target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }

attribute [local irreducible] rise in
run_elab do
  let root ← MorewTest.Affine.elaborate (← `(fun x : ℝ => rise x))
  let domain ← univDomain root
  let session ← Morew.Elab.DCP.AnalysisContext.create (some { maxWork := 128 })
  let .ok proof ← session.derive root domain .convex (some (.declaration ``zRise))
    | throwError "could not certify the selected atom without its output ranges"
  checkCertificate root domain .convex proof
  -- Automatic discovery should spend the same work as one explicit match.
  let used := session.config.maxWork - (← session.remaining)
  check root domain .convex true (some { maxWork := used })
  for term in #[← `(fun x : ℝ => Real.exp (rise x)), ← `(fun x : ℝ => rise x ^ 2)] do
    let source ← MorewTest.Affine.elaborate term
    check source (← univDomain source) .convex true (some { maxWork := 128 })

  let scaled ← MorewTest.Affine.elaborate (← `(fun (a x : ℝ) => -rise a * Real.exp x))
  lambdaBoundedTelescope scaled 1 fun _ source => do
    check source (← univDomain source) .concave true (some { maxWork := 128 })

end

section
-- The first rule's bound is insufficient. A later one remains available
-- under binders, on a shared node and for an independent scalar coefficient.
@[local morew_dcp] private def aRise : Atom Set.univ .convex rise where
  sound := convexOn_exp
  ranges := [{ target := Set.univ, sound := fun _ _ => Set.mem_univ _ }]

attribute [local irreducible] rise in
run_elab do
  assertDCP (← `(fun x : ℝ => Real.exp (rise x) + rise x ^ 2)) .convex
  assertDCP (← `(fun (s : Finset ℕ) (x : ℝ) => (∑ _i ∈ s, rise x) ^ 2)) .convex 1
  assertDCP (← `(fun (a x : ℝ) => rise a * Real.exp x)) .convex 1

-- The second rule supplies the uniform bound. Neither enumeration nor the
-- third rule's ranges fit within the available work.
attribute [local morew_dcp] zRise
attribute [local irreducible] rise in
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : Fin 100 → ℝ =>
    (Finset.univ.sup' Finset.univ_nonempty (fun i => rise (x i))) ^ 2))
  check source (← univDomain source) .convex true (some { maxWork := 256 })

end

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
    assertDCP term .convex 2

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
    assertDCP term .convex 1

-- Constant-coordinate composition retains child ranges for a symbolic product domain.
section
attribute [local irreducible] one
run_elab do
  assertDCP (← `(fun (n : Nat) (x : Fin n → ℝ) => uniformSum (fun i => one (x i)))) .constant 1
end

-- A sum's scoped child ranges remain usable when the summand omits the index.
run_elab do
  for term in #[
      ← `(fun (s : Finset ℕ) (x : ℝ) => (∑ _i ∈ s, rise x) ^ 2),
      ← `(fun (s : Finset ℕ) (x : ℝ) => (∑ _i ∈ s, 2 * rise x) ^ 2)] do
    assertDCP term .convex 1
  assertDCP (← `(fun (s : Finset ℕ) (t : ℕ → Finset ℕ) (x : ℝ) =>
    (∑ i ∈ s, ∑ _j ∈ t i, rise x) ^ 2)) .convex 2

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
    assertDCPOn (← `(fun x : ℝ => Real.log (positiveCap $order x))) domain convexity .concave
    assertDCPOn (← `(fun x : ℝ => Real.sqrt (positiveCap $order x))) domain convexity .concave
    -- Positivity of the weighted argument uses the range at its evaluation point.
    assertDCPOn (← `(fun x : ℝ => Real.log (2 * positiveCap $order x)))
      domain convexity .concave
    assertDCPOn (← `(fun x : ℝ => Real.log (positiveCap $order x * 2)))
      domain convexity .concave
  -- Output ranges cannot establish their own missing input-domain premise.
  assertRejected (← `(fun x : ℝ => Real.log (positiveCap false x))) .concave
  assertRejected (← `(fun x : ℝ => Real.sqrt (positiveCap false x))) .concave

end

private def weightedMean (x y : ℝ) : ℝ := x ^ (1 / 3 : ℝ) * y ^ (1 - 1 / 3 : ℝ)

@[morew_dcp] private def weightedMeanAtom :
    Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} .concave (fun x => weightedMean (x 0) (x 1)) :=
  Atoms.weightedGeoMeanNotation (1 / 3) (by norm_num)

-- The range for a coordinate atom must remain visible in arithmetic on its original application.
run_elab do
  assertDCPOn (← `(fun p : ℝ × ℝ => Real.log (1 + weightedMean p.1 p.2)))
    (← `(Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (← `((convex_Ici (𝕜 := ℝ) (0 : ℝ)).prod (convex_Ici (𝕜 := ℝ) (0 : ℝ)))) .concave

private def shiftedCosh (_strongFirst : Bool) (x : ℝ) : ℝ := Real.cosh x

@[morew_dcp] private def shiftedCoshAtom (strongFirst : Bool) :
    Atom Set.univ .convex (shiftedCosh strongFirst) where
  sound := Morew.DCP.Atoms.cosh.sound
  ranges := by
    let strong : RangeFact Set.univ (shiftedCosh strongFirst) :=
      { target := Set.Ici 1, sound := fun x _ => Real.one_le_cosh x }
    let weak : RangeFact Set.univ (shiftedCosh strongFirst) :=
      { target := Set.Ici 0, sound := fun x _ => (Real.cosh_pos x).le }
    exact if strongFirst then [strong, weak] else [weak, strong]

section
attribute [local irreducible] shiftedCosh rise

-- Affine arithmetic can use a later, stronger interval in either summand order.
run_elab do
  assertDCP (← `(fun x : ℝ => (rise x + shiftedCosh false x - 1) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (shiftedCosh false x + rise x - 1) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (max (rise x) (shiftedCosh false x)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (max (shiftedCosh false x) (rise x)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (shiftedCosh true x - 1) ^ 2)) .convex
  -- The lower bound of 1 for the hyperbolic cosine does not apply to the exponential.
  assertRejected (← `(fun x : ℝ => (rise x + shiftedCosh false x - 2) ^ 2)) .convex

end

end

end MorewTest.DCP.Custom.Ranges
