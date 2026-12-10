/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Conic.Exponential.Repr
import Morew.Conic.Power.Repr
import Morew.DCP.Atoms
import Morew.DCP.Rules
import Mathlib.Data.Fin.VecNotation

/-! Semantic regressions for elementary atom metadata and composition. -/

namespace MorewTest.DCP.Atoms

open Morew Morew.DCP

noncomputable section

-- Decreasing evidence compares reversed inputs to recover the ordinary antitone statement.
example {domain : Set ℝ} {f : ℝ → ℝ} (antitone : AntitoneOn f domain) :
    AntitoneOn f domain :=
  fun _ hx _ hy hxy => (MonotonicityEvidence.decreasing antitone).sound hy hx hxy

private def negative : Atom (Set.Iic 0) .affine (fun x : ℝ => -x) where
  sound := ⟨(concaveOn_id (convex_Iic 0)).neg, (convexOn_id (convex_Iic 0)).neg⟩
  monotonicity := .decreasing (fun _ _ _ _ hxy => neg_le_neg hxy)
  ranges := [{ target := Set.Ici 0, sound := fun _ hx => neg_nonneg.mpr hx }]

-- Weakening an affine atom enables its decreasing nonlinear composition rule.
example : ConvexOn ℝ Set.univ (fun x : ℝ => -(-(x ^ 2))) :=
  (Derivation.compConvexAntitone (negative.weaken .affineConvex)
    (Derivation.atom Atoms.square).neg
    (fun _ hx => neg_nonpos.mpr (Atoms.square.ranges[0].sound hx))
    (fun _ hx _ hy hxy => (negative.weaken .affineConvex).monotonicity.sound hy hx hxy)).sound

example (x : ℝ) (hx : x ∈ Set.Iic 0) : 0 ≤ -x :=
  (negative.weaken .affineConvex).ranges[0].sound hx

-- Output ranges supply the sign required by a monotone outer square.
private def fourthPower : Derivation Set.univ .convex (fun x : ℝ => (x ^ 2) ^ 2) :=
  .compConvexMonotone Atoms.squareNonneg (.atom Atoms.square)
    Atoms.square.ranges[0].sound Atoms.squareNonneg.monotonicity.sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => (x ^ 2) ^ 2) := fourthPower.sound

-- A negative concave argument uses the decreasing branch of the same atom.
example : ConvexOn ℝ Set.univ (fun x : ℝ => (-(x ^ 2)) ^ 2) :=
  (Derivation.compConvexAntitone Atoms.squareNonpos (Derivation.atom Atoms.square).neg
    (fun x hx => neg_nonpos.mpr (Atoms.square.ranges[0].sound hx))
    (fun _ hx _ hy hxy => Atoms.squareNonpos.monotonicity.sound hy hx hxy)).sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => |x ^ 2|) :=
  (Derivation.compConvexMonotone Atoms.absNonneg (.atom Atoms.square)
    Atoms.square.ranges[0].sound Atoms.absNonneg.monotonicity.sound).sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => |-(Real.exp x)|) :=
  (Derivation.compConvexAntitone Atoms.absNonpos (Derivation.atom Atoms.exp).neg
    (fun x hx => neg_nonpos.mpr (Atoms.exp.ranges[0].sound hx).le)
    (fun _ hx _ hy hxy => Atoms.absNonpos.monotonicity.sound hy hx hxy)).sound

-- Both scalar output positivity and nonlinear convex composition are retained.
example : ConvexOn ℝ Set.univ (fun x : ℝ => (Real.exp x) ^ 2) :=
  (Derivation.compConvexMonotone Atoms.squareNonneg (.atom Atoms.exp)
    (fun _ hx => (Atoms.exp.ranges[0].sound hx).le)
    Atoms.squareNonneg.monotonicity.sound).sound

-- The binary atom records joint monotonicity for a vector of arguments.
private def maximumArguments (x : ℝ) : Fin 2 → ℝ := ![x ^ 2, Real.exp x]

private def maximumTerms : ∀ i : Fin 2,
    Derivation Set.univ .convex (fun x => maximumArguments x i) :=
  Fin.cases (.atom Atoms.square) (Fin.cases (.atom Atoms.exp) (fun i => Fin.elim0 i))

example : ConvexOn ℝ Set.univ (fun x : ℝ => max (x ^ 2) (Real.exp x)) :=
  (Derivation.compArgsConvex Atoms.maximum (fun _ => .increasing) convex_univ
    maximumTerms (fun _ _ => Set.mem_univ _) Atoms.maximum.monotonicity.sound).sound

-- The square-root atom includes zero; its range evidence uses the same domain.
example : ConcaveOn ℝ (Set.Ici 0) Real.sqrt := Atoms.sqrt.sound

example (x : ℝ) (hx : x ∈ Set.Ici 0) : 0 ≤ Real.sqrt x :=
  Atoms.sqrt.ranges[0].sound hx

example : ConcaveOn ℝ (Set.Ioi 0) Real.log := Atoms.log.sound

private def logSumExpAtom {n : Nat} (hn : 0 < n) :
    Atom Set.univ .convex (Fn.logSumExp (n := n)) where
  sound := Conic.Exponential.convexOn_logSumExp hn

example {n : Nat} (hn : 0 < n) :
    ConvexOn ℝ Set.univ (Fn.logSumExp (n := n)) :=
  (logSumExpAtom hn).sound

example {n : Nat} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ u, (Conic.Exponential.logSumExpEpigraph hn).target x (Fn.logSumExp x) u :=
  ((Conic.Exponential.logSumExpEpigraph hn).source_iff_exists x _).mp le_rfl

example {n : Nat} (hn : 0 < n) (x : Fin n → ℝ) (t : ℝ) (ht : t < Fn.logSumExp x) :
    ¬ ∃ u, (Conic.Exponential.logSumExpEpigraph hn).target x t u :=
  fun h => ht.not_ge (((Conic.Exponential.logSumExpEpigraph hn).source_iff_exists x t).mpr h)

private def weightedGeoMean (α : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.1 ^ α * x.2 ^ (1 - α)

private def weightedGeoMeanAtom (α : ℝ) (hα : 0 < α ∧ α < 1) :
    Atom (Set.Ici 0 ×ˢ Set.Ici 0) .concave (weightedGeoMean α) where
  sound := Conic.Power.concaveOn_weightedGeoMean α hα

-- Concavity applies when one endpoint has a zero coordinate.
example (α : ℝ) (hα : 0 < α ∧ α < 1) (y : ℝ × ℝ)
    (hy : y ∈ Set.Ici 0 ×ˢ Set.Ici 0) :
    (1 / 2 : ℝ) • weightedGeoMean α (0, 1) + (1 / 2 : ℝ) • weightedGeoMean α y ≤
      weightedGeoMean α ((1 / 2 : ℝ) • ((0, 1) : ℝ × ℝ) + (1 / 2 : ℝ) • y) := by
  have h : ConcaveOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0) (weightedGeoMean α) :=
    (weightedGeoMeanAtom α hα).sound
  obtain ⟨_, hConcave⟩ := h
  exact hConcave (x := (0, 1)) (y := y) ⟨le_rfl, zero_le_one⟩ hy
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)

-- At a zero coordinate, exactly the nonpositive bounds admit a witness.
example (α : ℝ) (hα : 0 < α ∧ α < 1) (t : ℝ) :
    (∃ u, (Conic.Power.weightedGeoMeanHypograph α hα).target
      (⟨0, le_rfl⟩, ⟨1, zero_le_one⟩) t u) ↔ t ≤ 0 := by
  rw [← (Conic.Power.weightedGeoMeanHypograph α hα).source_iff_exists]
  change t ≤ (0 : ℝ) ^ α * (1 : ℝ) ^ (1 - α) ↔ t ≤ 0
  rw [Real.zero_rpow hα.1.ne', zero_mul]

-- Generic atoms retain decision spaces in arbitrary universes.
example {X : Type u} [AddCommGroup X] [Module ℝ X]
    (domain : Set X) (hDomain : Convex ℝ domain) :
    Curvature.constant.Holds domain (fun _ : X => 0) :=
  (show Atom domain .constant (fun _ : X => 0) from
    { sound := Curvature.Holds.const .constant hDomain 0 }).sound

end

end MorewTest.DCP.Atoms
