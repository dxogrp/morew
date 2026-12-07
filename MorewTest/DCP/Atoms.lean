/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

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

-- Generic atoms retain decision spaces in arbitrary universes.
example {X : Type u} [AddCommGroup X] [Module ℝ X]
    (domain : Set X) (hDomain : Convex ℝ domain) :
    Curvature.constant.Holds domain (fun _ : X => 0) :=
  (show Atom domain .constant (fun _ : X => 0) from
    { sound := Curvature.Holds.const .constant hDomain 0 }).sound

end

end MorewTest.DCP.Atoms
