/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.DCP.Rules
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Semantic regressions for scalar and multivariate DCP composition. -/

namespace MorewTest.DCP.Composition

open Morew Morew.DCP

noncomputable section

private def squareAtom : Atom Set.univ .convex (fun x : ℝ => x ^ 2) where
  sound := even_two.convexOn_pow

private def square : Derivation Set.univ .convex (fun x : ℝ => x ^ 2) :=
  .atom squareAtom

private def expAtom : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp

private def expNegAtom : Atom Set.univ .convex (fun x : ℝ => Real.exp (-x)) where
  sound := convexOn_exp.comp_affineMap (-AffineMap.id ℝ ℝ)

private def negExpAtom : Atom Set.univ .concave (fun x : ℝ => -Real.exp x) where
  sound := convexOn_exp.neg

private def negExpNegAtom : Atom Set.univ .concave (fun x : ℝ => -Real.exp (-x)) where
  sound := expNegAtom.sound.neg

-- Empty coordinate families still require convexity of the evaluation domain.
example {domain : Set ℝ} (hDomain : Convex ℝ domain)
    {f : (Fin 0 → ℝ) → ℝ} (atom : Atom Set.univ .convex f) :
    Curvature.constant.Holds domain (fun _ : ℝ => f Fin.elim0) :=
  (Derivation.compConstantArgs atom hDomain (fun i => Fin.elim0 i)
    (fun _ _ => Set.mem_univ _)).sound

-- Constant inputs on an empty domain need no value lying in the atom's domain.
example {f : ℝ → ℝ} (atom : Atom ∅ .convex f) :
    Curvature.constant.Holds (∅ : Set ℝ) (fun x : ℝ => f x) := by
  have inner : Derivation (∅ : Set ℝ) .constant (fun x : ℝ => x) :=
    .atom { sound := ⟨convex_empty, 0, fun _ hx => False.elim hx⟩ }
  exact (Derivation.compConstantScalar atom inner (fun _ hx => False.elim hx)).sound

-- Each scalar composition direction carries its own curvature and monotonicity premises.
private def convexIncreasing :
    Derivation Set.univ .convex (fun x : ℝ => Real.exp (x ^ 2)) :=
  .compConvexMonotone expAtom square (fun _ _ => Set.mem_univ _)
    (Real.exp_monotone.monotoneOn Set.univ)

private def convexDecreasing :
    Derivation Set.univ .convex (fun x : ℝ => Real.exp (-(-(x ^ 2)))) :=
  .compConvexAntitone (f := fun x => Real.exp (-x)) (g := fun x : ℝ => -(x ^ 2))
    expNegAtom square.neg (fun _ _ => Set.mem_univ _)
    (fun _ _ _ _ h => Real.exp_le_exp.mpr (neg_le_neg h))

private def concaveIncreasing :
    Derivation Set.univ .concave (fun x : ℝ => -Real.exp (-(-(x ^ 2)))) :=
  .compConcaveMonotone (f := fun x => -Real.exp (-x)) (g := fun x : ℝ => -(x ^ 2))
    negExpNegAtom square.neg (fun _ _ => Set.mem_univ _)
    (fun _ _ _ _ h => neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg h)))

private def concaveDecreasing :
    Derivation Set.univ .concave (fun x : ℝ => -Real.exp (x ^ 2)) :=
  .compConcaveAntitone (f := fun x => -Real.exp x) (g := fun x : ℝ => x ^ 2)
    negExpAtom square (fun _ _ => Set.mem_univ _)
    (fun _ _ _ _ h => neg_le_neg (Real.exp_le_exp.mpr h))

example : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (x ^ 2)) := convexIncreasing.sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (x ^ 2)) := by
  simpa only [Curvature.Holds, neg_neg] using convexDecreasing.sound

example : ConcaveOn ℝ Set.univ (fun x : ℝ => -Real.exp (x ^ 2)) := by
  simpa only [Curvature.Holds, neg_neg] using concaveIncreasing.sound

example : ConcaveOn ℝ Set.univ (fun x : ℝ => -Real.exp (x ^ 2)) := concaveDecreasing.sound

-- Squaring is increasing on its nonnegative domain, and the inner range supplies that sign.
private def nonnegativeSquareAtom : Atom (Set.Ici 0) .convex (fun x : ℝ => x ^ 2) where
  sound := convexOn_pow 2

private def fourthPower : Derivation Set.univ .convex (fun x : ℝ => (x ^ 2) ^ 2) :=
  .compConvexMonotone nonnegativeSquareAtom square
    (fun x _ => sq_nonneg x) (fun _ ha _ _ hab => pow_le_pow_left₀ ha hab 2)

example : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 4) := by
  have h : ConvexOn ℝ Set.univ (fun x : ℝ => (x ^ 2) ^ 2) := fourthPower.sound
  exact h.congr (fun _ _ => by ring)

-- An unsupported global sign cannot replace the range-inclusion premise.
example : ¬ Set.MapsTo (fun x : ℝ => x) Set.univ (Set.Ici 0) := by
  intro h
  have := h (Set.mem_univ (-1))
  norm_num at this

private def mixedInner (x : ℝ) : Fin 3 → ℝ := ![x ^ 2, -(x ^ 2), x]

private def mixedOuter (x : Fin 3 → ℝ) : ℝ := x 0 - x 1 + (x 2) ^ 2

private def mixedDirections : Fin 3 → Monotonicity :=
  ![.increasing, .decreasing, .unspecified]

private def maxDirections : Fin 3 → Monotonicity :=
  ![.decreasing, .increasing, .unspecified]

private def coordinate (i : Fin 3) : Affine.Certified (fun x : Fin 3 → ℝ => x i) :=
  (Affine.Certified.id (Fin 3 → ℝ)).eval i

private def mixedAtom : Atom Set.univ .convex mixedOuter := by
  have h₀ := (Derivation.ofAffine (coordinate 0) convex_univ).sound
  have h₁ := (Derivation.ofAffine (coordinate 1) convex_univ).sound
  have h₂ : ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ => (x 2) ^ 2) :=
    (Derivation.compCertifiedAffine squareAtom (coordinate 2) convex_univ
    (fun _ _ => Set.mem_univ _)).sound
  exact { sound := (h₀.1.sub h₁.2).add h₂ }

-- Slice monotonicity on a product domain proves the joint signed comparison.
private theorem mixedMonotone : MonotoneArgsOn mixedDirections Set.univ mixedOuter := by
  have h : MonotoneArgsOn mixedDirections
      (Set.pi Set.univ (fun _ : Fin 3 => Set.univ)) mixedOuter := by
    apply MonotoneArgsOn.of_pi
    intro i x _
    fin_cases i
    · change MonotoneOn (fun a => a - x 1 + (x 2) ^ 2) Set.univ
      intro a _ b _ hab
      linarith
    · change AntitoneOn (fun a => x 0 - a + (x 2) ^ 2) Set.univ
      intro a _ b _ hab
      linarith
    · trivial
  simpa only [Set.pi_univ] using h

private theorem mixedMaxMonotone :
    MonotoneArgsOn maxDirections Set.univ (fun x => -mixedOuter x) := by
  intro x hx y hy hxy
  apply neg_le_neg
  apply mixedMonotone hy hx
  intro i
  fin_cases i
  · exact hxy 0
  · exact hxy 1
  · exact (hxy 2).symm

private def mixedArguments :
    ∀ i, Derivation Set.univ (mixedDirections i).convexInput (fun x => mixedInner x i) :=
  Fin.cases square (Fin.cases square.neg
    (Fin.cases (Derivation.ofAffine (Affine.Certified.id ℝ) convex_univ) (fun i => Fin.elim0 i)))

private def mixedMaxArguments :
    ∀ i, Derivation Set.univ (maxDirections i).concaveInput (fun x => mixedInner x i) :=
  Fin.cases square (Fin.cases square.neg
    (Fin.cases (Derivation.ofAffine (Affine.Certified.id ℝ) convex_univ) (fun i => Fin.elim0 i)))

private def mixedMin :
    Derivation Set.univ .convex (fun x : ℝ => mixedOuter (mixedInner x)) :=
  .compArgsConvex mixedAtom mixedDirections convex_univ mixedArguments
    (fun _ _ => Set.mem_univ _) mixedMonotone

private def mixedMax :
    Derivation Set.univ .concave (fun x : ℝ => -mixedOuter (mixedInner x)) :=
  .compArgsConcave { sound := mixedAtom.sound.neg } maxDirections convex_univ mixedMaxArguments
    (fun _ _ => Set.mem_univ _) mixedMaxMonotone

example : ConvexOn ℝ Set.univ (fun x : ℝ => 3 * x ^ 2) := by
  have h : ConvexOn ℝ Set.univ (fun x => mixedOuter (mixedInner x)) := mixedMin.sound
  exact h.congr (fun _ _ => by dsimp [mixedOuter, mixedInner]; ring)

example : ConcaveOn ℝ Set.univ (fun x : ℝ => -(3 * x ^ 2)) := by
  have h : ConcaveOn ℝ Set.univ (fun x => -mixedOuter (mixedInner x)) := mixedMax.sound
  exact h.congr (fun _ _ => by dsimp [mixedOuter, mixedInner]; ring)

-- The nonlinear image need not be convex: the endpoint midpoint is not in this image.
example : ¬ Convex ℝ (mixedInner '' Set.univ) := by
  intro h
  have hmid := h (Set.mem_image_of_mem mixedInner (Set.mem_univ (-1)))
    (Set.mem_image_of_mem mixedInner (Set.mem_univ 1))
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x, _, hx⟩ := hmid
  have hx₂ := congrFun hx 2
  have hx₀ := congrFun hx 0
  have hxzero : x = 0 := by
    simpa [mixedInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx₂
  norm_num [mixedInner, hxzero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx₀

-- A certified affine matrix-vector map feeds the same composition rule.
example (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ => mixedOuter (A.mulVec x)) :=
  (Derivation.compCertifiedAffine mixedAtom
    (Affine.Certified.mulVec A (Affine.Certified.id (Fin 3 → ℝ))) convex_univ
    (fun _ _ => Set.mem_univ _)).sound

-- An atom can also take a matrix-valued affine argument directly.
example (map : ℝ →ᵃ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    ConvexOn ℝ Set.univ (fun x => (map x 0 0) ^ 2) := by
  let entry : Matrix (Fin 2) (Fin 2) ℝ →ᵃ[ℝ] ℝ :=
    (AffineMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ).comp
      (AffineMap.proj (0 : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →ᵃ[ℝ] (Fin 2 → ℝ))
  have h : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := squareAtom.sound
  have atom : Atom Set.univ .convex (fun x : Matrix (Fin 2) (Fin 2) ℝ => (x 0 0) ^ 2) :=
    { sound := h.comp_affineMap entry }
  exact (Derivation.compAffine atom map convex_univ (fun _ _ => Set.mem_univ _)).sound

private def restrictedMixed :
    Derivation (Set.Ici 0) .convex (fun x : ℝ => mixedOuter (mixedInner x)) :=
  mixedMin.restrict (fun _ _ => Set.mem_univ _) (convex_Ici 0)

example : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => mixedOuter (mixedInner x)) :=
  restrictedMixed.sound

private def isMixedComposition {domain : Set ℝ} {curvature : Curvature} {f : ℝ → ℝ} :
    Derivation domain curvature f → Bool
  | .compArgsConvex .. => true
  | .compArgsConcave .. => true
  | _ => false

private def isRestrictedComposition {domain : Set ℝ} {curvature : Curvature} {f : ℝ → ℝ} :
    Derivation domain curvature f → Bool
  | .restrict derivation _ _ => isMixedComposition derivation
  | _ => false

example : isMixedComposition mixedMin = true := rfl
example : isMixedComposition mixedMax = true := rfl
example : isRestrictedComposition restrictedMixed = true := rfl

end

end MorewTest.DCP.Composition
