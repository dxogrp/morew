/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.DCP.Basic
import Morew.DCP.Rules
import Morew.Rewrite.Basic
import Morew.Rewrite.Curvature

/-! Semantic regressions for DCP arithmetic, constraint rules, and existing evidence. -/

namespace MorewTest.DCP.Rules

open Morew Morew.DCP

noncomputable section

private def identity : Derivation Set.univ .affine (fun x : ℝ => x) :=
  .ofAffine (Affine.Certified.id ℝ) convex_univ

private def constant (c : ℝ) : Derivation Set.univ .constant (fun _ : ℝ => c) :=
  .const convex_univ c

private def quadraticSquare : QuadConic.CertifiedMin (fun x : ℝ => x ^ 2) where
  toCertifiedExpr := QuadConic.CertifiedExpr.square (Affine.Certified.id ℝ)
  curvature := QuadConic.CertifiedExpr.square_nonneg (Affine.Certified.id ℝ)

private def quadraticNegativeSquare : QuadConic.CertifiedMax (fun x : ℝ => -(x ^ 2)) where
  toCertifiedExpr := quadraticSquare.toCertifiedExpr.neg
  curvature := quadraticSquare.toCertifiedExpr.neg_nonpos quadraticSquare.curvature

private def square : Derivation Set.univ .convex (fun x : ℝ => x ^ 2) :=
  .ofQuadraticMin quadraticSquare convex_univ

private def negativeSquare : Derivation Set.univ .concave (fun x : ℝ => -(x ^ 2)) :=
  .ofQuadraticMax quadraticNegativeSquare convex_univ

example : ConvexOn ℝ Set.univ (fun _ : ℝ => (3 : ℝ)) :=
  ((constant 3).weaken (.trans .constantAffine .affineConvex)).sound

example : ConcaveOn ℝ Set.univ (fun _ : ℝ => (3 : ℝ)) :=
  ((constant 3).weaken (.trans .constantAffine .affineConcave)).sound

example : Curvature.constant.Holds Set.univ (fun _ : ℝ => -3) :=
  (constant 3).neg.sound

example : Curvature.affine.Holds Set.univ (fun x : ℝ => -x) := identity.neg.sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := square.sound

example : ConcaveOn ℝ Set.univ (fun x : ℝ => -(x ^ 2)) := negativeSquare.sound

example : ConcaveOn ℝ Set.univ (fun x : ℝ => -(x ^ 2)) := square.neg.sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => 2 * x ^ 2) :=
  (square.smulNonneg 2 (by norm_num)).sound

example : ConcaveOn ℝ Set.univ (fun x : ℝ => -2 * x ^ 2) :=
  (square.smulNonpos (-2) (by norm_num)).sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => -2 * -(x ^ 2)) :=
  (negativeSquare.smulNonpos (-2) (by norm_num)).sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => 0 * x ^ 2) :=
  (square.smulNonneg 0 le_rfl).sound

example : ConcaveOn ℝ Set.univ (fun x : ℝ => 0 * x ^ 2) :=
  (square.smulNonpos 0 le_rfl).sound

example (a : ℝ) : Curvature.affine.Holds Set.univ (fun x : ℝ => a * x) :=
  (identity.smulAffine a).sound

example (a c : ℝ) : Curvature.constant.Holds Set.univ (fun _ : ℝ => a * c) :=
  ((constant c).smulConstant a).sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2 + x) :=
  (square.add (identity.weaken .affineConvex)).sound

example : ConcaveOn ℝ Set.univ (fun x : ℝ => -(x ^ 2) + x) :=
  (negativeSquare.add (identity.weaken .affineConcave)).sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => ∑ _i : Fin 2, x ^ 2) :=
  (Derivation.sumAll convex_univ (fun _ : Fin 2 => square)).sound

example : ConvexOn ℝ (Set.Icc 0 1)
    (fun x : ℝ => ∑ _i ∈ (∅ : Finset ℕ), x ^ 2) :=
  (Derivation.sum (curvature := .convex) (f := fun (_ : ℕ) (x : ℝ) => x ^ 2)
    ∅ (convex_Icc 0 1) (fun _ hi => False.elim (by simp at hi))).sound

example : Curvature.constant.Holds Set.univ (fun _x : ℝ => ∑ _i : Fin 2, (3 : ℝ)) :=
  (Derivation.sum Finset.univ convex_univ (fun _ _ => constant 3)).sound

private def squarePositive : Derivation (Set.Ioi 0) .convex (fun x : ℝ => x ^ 2) :=
  square.restrict (Set.subset_univ _) (convex_Ioi 0)

example : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x ^ 2) := squarePositive.sound

example : ConcaveOn ℝ (Set.Icc 0 1) (fun x : ℝ => -(x ^ 2)) :=
  (negativeSquare.restrict (Set.subset_univ _) (convex_Icc 0 1)).sound

private def positive : ConstraintDerivation Set.univ (fun x : ℝ => 0 < x) :=
  .lt ((constant 0).weaken (.trans .constantAffine .affineConvex))
    (identity.weaken .affineConcave)

private def bounded : ConstraintDerivation Set.univ (fun x : ℝ => x ^ 2 ≤ 1) :=
  .le square ((constant 1).weaken (.trans .constantAffine .affineConcave))

example : Convex ℝ (Set.univ ∩ {x : ℝ | 0 < x}) := positive.sound

example : Convex ℝ (Set.univ ∩ {x : ℝ | x ^ 2 ≤ 1}) := bounded.sound

example : Convex ℝ (Set.univ ∩ {x : ℝ | x ^ 2 < 1 - x ^ 2}) :=
  (ConstraintDerivation.lt square
    (((constant 1).weaken (.trans .constantAffine .affineConcave)).sub square)).sound

example : Convex ℝ (Set.univ ∩ {x : ℝ | 0 < x ∧ x ^ 2 ≤ 1}) :=
  (positive.and bounded).sound

example : Convex ℝ (Set.univ ∩ {x : ℝ | x = 1}) :=
  (ConstraintDerivation.eq identity ((constant 1).weaken .constantAffine)).sound

example : Convex ℝ (Set.Ici 0 ∩ {x : ℝ | x ^ 2 ≤ 1}) :=
  (bounded.restrict (Set.subset_univ _) (convex_Ici 0)).sound

private def constraintNodes {domain : Set ℝ} {predicate : ℝ → Prop} :
    ConstraintDerivation domain predicate → Nat
  | .and left right => constraintNodes left + constraintNodes right + 1
  | .restrict derivation _ _ => constraintNodes derivation + 1
  | _ => 1

example : constraintNodes
    ((positive.and bounded).restrict (Set.subset_univ _) (convex_Ioi 0)) = 4 := rfl

private def bounds : ConstraintDerivation Set.univ
    (fun x : ℝ => ∀ i : Fin 2, x ≤ (i.val : ℝ)) :=
  .allOfFintype convex_univ (fun i =>
    .le (identity.weaken .affineConvex)
      ((constant i.val).weaken (.trans .constantAffine .affineConcave)))

example : Convex ℝ (Set.univ ∩
    {x : ℝ | ∀ i : Fin 2, x ≤ (i.val : ℝ)}) := bounds.sound

example : Convex ℝ (Set.Ioi 0 ∩ {x : ℝ | ∀ _i ∈ (∅ : Finset ℕ), x = 7}) :=
  (ConstraintDerivation.all (predicate := fun (_ : ℕ) (x : ℝ) => x = 7)
    ∅ (convex_Ioi 0) (fun _ hi => False.elim (by simp at hi))).sound

example : Convex ℝ (Set.univ ∩ {x : Fin 2 → ℝ | x ∈ Set.Ici 0}) :=
  (ConstraintDerivation.certifiedAffineMem (Affine.Certified.id (Fin 2 → ℝ))
    (Set.Ici 0) convex_univ (convex_Ici 0)).sound

example : Convex ℝ (Set.univ ∩
    {x : Matrix (Fin 2) (Fin 2) ℝ | x ∈ ({0} : Set (Matrix (Fin 2) (Fin 2) ℝ))}) :=
  (ConstraintDerivation.affineMem (AffineMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ))
    {0} convex_univ (convex_singleton 0)).sound

-- Ordinary finite vector and matrix targets also work for larger decision-space universes.
example {X : Type u} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    {domain : Set X} {target : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (atom : Atom target .convex f) (map : X →ᵃ[ℝ] (Fin n → ℝ))
    (hDomain : Convex ℝ domain) (range : Set.MapsTo map domain target) :
    ConvexOn ℝ domain (fun x => f (map x)) :=
  (Derivation.compAffine atom map hDomain range).sound

example {X : Type u} [AddCommGroup X] [Module ℝ X] {m n : ℕ}
    {domain : Set X} (map : X →ᵃ[ℝ] Matrix (Fin m) (Fin n) ℝ)
    (hDomain : Convex ℝ domain) :
    Convex ℝ (domain ∩ {x | map x ∈ ({0} : Set (Matrix (Fin m) (Fin n) ℝ))}) :=
  (ConstraintDerivation.affineMem map {0} hDomain (convex_singleton 0)).sound

-- Both objective directions retain the strict domain constraint as an original row.
private def minimumData : Data ℝ where
  sense := .minimize
  domain := Set.Ioi 0
  domain_convex := convex_Ioi 0
  objective x := x ^ 2
  objective_dcp := squarePositive
  rowCount := 1
  rows _ :=
    { predicate := fun x => 0 < x
      derivation := positive.restrict (Set.subset_univ _) (convex_Ioi 0) }
  feasible_mem_domain _ hx := hx 0

private def maximumData : Data ℝ where
  sense := .maximize
  domain := Set.Ioi 0
  domain_convex := convex_Ioi 0
  objective x := -(x ^ 2)
  objective_dcp := negativeSquare.restrict (Set.subset_univ _) (convex_Ioi 0)
  rowCount := 1
  rows _ :=
    { predicate := fun x => 0 < x
      derivation := positive.restrict (Set.subset_univ _) (convex_Ioi 0) }
  feasible_mem_domain _ hx := hx 0

private def minimum : Problem ℝ ℝ where
  objective x := x ^ 2
  feasible x := 0 < x

private def maximum : Problem ℝ (OrderDual ℝ) where
  objective x := -(x ^ 2)
  feasible x := 0 < x

private def minimumForm : Form minimum where
  data := minimumData
  represents := by
    apply Problem.ext
    · intro x
      rfl
    · intro x
      change (∀ _ : Fin 1, 0 < x) ↔ 0 < x
      exact ⟨fun h => h 0, fun h _ => h⟩

private def maximumForm : Form maximum where
  data := maximumData
  represents := by
    apply Problem.ext
    · intro x
      rfl
    · intro x
      change (∀ _ : Fin 1, 0 < x) ↔ 0 < x
      exact ⟨fun h => h 0, fun h _ => h⟩

example : ConvexOn ℝ {x | minimum.feasible x} minimum.objective :=
  minimumForm.obj_convexOn_feasible rfl

example : ConcaveOn (β := ℝ) ℝ {x | maximum.feasible x} maximum.objective :=
  maximumForm.obj_concaveOn_feasible rfl

example : Convex ℝ {x | minimum.feasible x} := minimumForm.feasibleSetConvex

example : Convex ℝ {x | maximum.feasible x} := maximumForm.feasibleSetConvex

-- A curvature mismatch, a wrong coefficient sign, or a nonlinear equality is rejected.
example : True := by
  fail_if_success
    have _ : Derivation Set.univ .convex (fun x : ℝ => -(x ^ 2)) := negativeSquare
  fail_if_success
    have _ := ConstraintDerivation.le negativeSquare square
  fail_if_success
    have _ := ConstraintDerivation.eq square ((constant 1).weaken .constantAffine)
  fail_if_success
    have _ := square.smulNonneg (-1) zero_le_one
  trivial

private theorem negativeSquareNotConvex :
    ¬ ConvexOn ℝ Set.univ (fun x : ℝ => -(x ^ 2)) := by
  intro h
  obtain ⟨_, h⟩ := h
  have hmid := h (x := -1) (y := 1) (by trivial) (by trivial)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hmid

example : ¬ Nonempty (Derivation Set.univ .convex (fun x : ℝ => -(x ^ 2))) := by
  rintro ⟨derivation⟩
  exact negativeSquareNotConvex derivation.sound

private def negativeSquareEpigraph : EpigraphRepr (fun x : ℝ => -(x ^ 2)) where
  Auxiliary := ℝ
  target x t u := u = 0 ∧ -(x ^ 2) ≤ t
  source_iff_exists _ _ := ⟨fun h => ⟨0, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩

-- An exact epigraph representation can define a nonconvex set.
example :
    ¬ Convex ℝ {p : (ℝ × ℝ) × ℝ | negativeSquareEpigraph.target p.1.1 p.1.2 p.2} := by
  intro hLifted
  apply negativeSquareNotConvex
  refine Rewrite.convexOn_of_lifted_epigraph ?_ hLifted
  intro x t
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (negativeSquareEpigraph.source_iff_exists x t).mp hx.2
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨Set.mem_univ x, (negativeSquareEpigraph.source_iff_exists x t).mpr ⟨a, ha⟩⟩

private theorem squareEqualityNotConvex : ¬ Convex ℝ {x : ℝ | x ^ 2 = 1} := by
  intro h
  have hmid := h (x := -1) (y := 1) (by norm_num) (by norm_num)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hmid

example : ¬ Nonempty (ConstraintDerivation Set.univ (fun x : ℝ => x ^ 2 = 1)) := by
  rintro ⟨derivation⟩
  exact squareEqualityNotConvex (by simpa only [Set.univ_inter] using derivation.sound)

end

end MorewTest.DCP.Rules
