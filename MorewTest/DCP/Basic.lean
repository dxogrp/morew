/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.DCP
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Fin.VecNotation

/-! DCP certificates, exact representations, and domain-relative soundness. -/

assert_not_exists Morew.Syntax.ProblemView Morew.Elab.Reformulation.RunnerState

namespace MorewTest.DCP.Basic

open Morew Morew.DCP

noncomputable section

private def limits (x : ℝ × ℝ) : Prop := 0 ≤ x.1 ∧ x.1 < 3 ∧ 0 < x.2 ∧ x.2 ≤ 5

private def box : CertifiedDomain limits :=
  (CertifiedDomain.lowerBound AffineMap.fst 0 (fun _ hx => hx.1)).inter <|
    (CertifiedDomain.strictUpperBound AffineMap.fst 3 (fun _ hx => hx.2.1)).inter <|
      (CertifiedDomain.positive AffineMap.snd (fun _ hx => hx.2.2.1)).inter <|
        CertifiedDomain.upperBound AffineMap.snd 5 (fun _ hx => hx.2.2.2)

example (x : ℝ × ℝ) : x ∈ box.domain ↔ limits x := Iff.rfl

-- A family can be indexed by a support without selecting or enumerating its members.
example {ι : Type*} (s : Set ι) (f : ι → ℝ →ᵃ[ℝ] ℝ) (feasible : ℝ → Prop)
    (h : ∀ i ∈ s, ∀ x, feasible x → 0 < f i x) :
    Convex ℝ {x | ∀ i : s, 0 < f i x} :=
  (CertifiedDomain.all fun i : s => CertifiedDomain.positive (f i) (h i i.property)).domain_convex

example {X : Type*} [AddCommGroup X] [Module ℝ X] {feasible : X → Prop}
    (d : CertifiedDomain feasible) (x : X) (hx : feasible x) :
    x ∈ (CertifiedDomain.univ.inter d).domain :=
  (CertifiedDomain.univ.inter d).feasible_mem_domain x hx

private def constantAtom : Atom Set.univ .constant (fun _ : ℝ => 3) where
  sound := ⟨convex_univ, 3, fun _ _ => rfl⟩

private def affineAtom : Atom Set.univ .affine (fun x : ℝ => x) where
  sound := ⟨convexOn_id convex_univ, concaveOn_id convex_univ⟩

example : Curvature.constant.Holds Set.univ (fun _ : ℝ => 3) :=
  (Derivation.atom constantAtom).sound

example : ConvexOn ℝ Set.univ (fun x : ℝ => x) ∧
    ConcaveOn ℝ Set.univ (fun x : ℝ => x) :=
  (Derivation.atom affineAtom).sound

-- The total objective keeps its original values outside the certified domain.
private def objective (x : ℝ) : ℝ := if 0 ≤ x then x else 7

private def minimumCertificate : CertifiedMin objective where
  domain := Set.Ici 0
  domain_convex := convex_Ici 0
  derivation := .atom { sound := (convexOn_id (convex_Ici (0 : ℝ))).congr (by
    intro x hx
    change 0 ≤ x at hx
    simp only [objective, ite_eq_left hx, id_eq]) }

private def maximumCertificate : CertifiedMax (fun x : ℝ => -(x ^ 2)) where
  domain := Set.univ
  domain_convex := convex_univ
  derivation := .atom { sound := (even_two.convexOn_pow (𝕜 := ℝ)).neg }

-- This predicate has an isolated feasible point outside the certified domain.
private def relativeCertificate : CertifiedConstraint (fun x : ℝ => 0 ≤ x ∨ x = -1) where
  domain := Set.Ici 0
  domain_convex := convex_Ici 0
  derivation := .convexSet (by
    convert convex_Ici (𝕜 := ℝ) (0 : ℝ) using 1
    ext x
    change (0 ≤ x ∧ (0 ≤ x ∨ x = -1)) ↔ 0 ≤ x
    exact ⟨And.left, fun hx => ⟨hx, Or.inl hx⟩⟩)

private def relativeRow : Row ℝ (Set.Ici 0) where
  predicate x := 0 ≤ x ∨ x = -1
  derivation := relativeCertificate.derivation

private def boundRow : Row ℝ (Set.Ici 0) where
  predicate x := 1 ≤ x
  derivation := .convexSet (by
    convert convex_Ici (𝕜 := ℝ) (1 : ℝ) using 1
    ext x
    change (0 ≤ x ∧ 1 ≤ x) ↔ 1 ≤ x
    exact ⟨And.right, fun hx => ⟨le_trans zero_le_one hx, hx⟩⟩)

example : relativeRow.Holds (-1) := Or.inr rfl

example : (-1 : ℝ) ∉ relativeCertificate.domain := by
  norm_num [relativeCertificate]

example : Convex ℝ (relativeCertificate.domain ∩ {x | relativeRow.Holds x}) :=
  relativeRow.derivation.sound

private def minimumData : Data ℝ where
  sense := .minimize
  domain := minimumCertificate.domain
  domain_convex := minimumCertificate.domain_convex
  objective := objective
  objective_dcp := minimumCertificate.derivation
  rowCount := 2
  rows := ![relativeRow, boundRow]
  feasible_mem_domain _ hx := le_trans zero_le_one (hx 1)

private def minimum : Problem ℝ ℝ where
  objective := objective
  feasible x := 1 ≤ x

private def minimumForm : Form minimum where
  data := minimumData
  represents := by
    apply Problem.ext
    · intro x
      rfl
    · intro x
      change (∀ i : Fin 2, (![relativeRow, boundRow] i).Holds x) ↔ 1 ≤ x
      rw [Fin.forall_fin_two]
      change ((0 ≤ x ∨ x = -1) ∧ 1 ≤ x) ↔ 1 ≤ x
      exact ⟨And.right, fun hx => ⟨Or.inl (le_trans zero_le_one hx), hx⟩⟩

example : minimumForm.data.toProblem = minimum := minimumForm.represents
example : minimumForm.data.sense = .minimize := rfl
example : IsDCP minimum := minimumForm.isDCP

example (x : ℝ) : minimumData.toProblem.objective x = objective x := rfl

example : minimumData.toProblem.objective (-1) = 7 := by
  norm_num [minimumData, objective]

example (x : ℝ) : minimumData.toProblem.feasible x ↔ 1 ≤ x := by
  change minimumForm.data.toProblem.feasible x ↔ 1 ≤ x
  rw [minimumForm.represents]
  rfl

-- Domain membership alone does not make a point feasible.
example : (0 : ℝ) ∈ minimumForm.data.domain ∧ ¬ minimum.feasible 0 := by
  norm_num [minimumForm, minimumData, minimumCertificate, minimum]

example : Convex ℝ {x | minimum.feasible x} := minimumForm.feasibleSetConvex

example : ConvexOn ℝ minimumForm.data.domain minimum.objective :=
  minimumForm.obj_convexOn rfl

example : ConvexOn ℝ {x | minimum.feasible x} minimum.objective :=
  minimumForm.obj_convexOn_feasible rfl

example : Convex ℝ {x | minimumData.toProblem.feasible x} := minimumData.feasibleSetConvex

private def maximumData : Data ℝ where
  sense := .maximize
  domain := maximumCertificate.domain
  domain_convex := maximumCertificate.domain_convex
  objective x := -(x ^ 2)
  objective_dcp := maximumCertificate.derivation
  rowCount := 0
  rows := Fin.elim0
  feasible_mem_domain _ _ := Set.mem_univ _

private def maximum : Problem ℝ (OrderDual ℝ) where
  objective x := -(x ^ 2)
  feasible _ := True

private def maximumForm : Form maximum where
  data := maximumData
  represents := by
    apply Problem.ext
    · intro x
      rfl
    · intro x
      exact ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩

example : maximumForm.data.toProblem = maximum := maximumForm.represents
example : maximumForm.data.sense = .maximize := rfl
example : IsDCP maximum := maximumForm.isDCP
example (x : ℝ) : maximumData.toProblem.objective x = -(x ^ 2) := rfl
example (x : ℝ) : maximumData.toProblem.feasible x := fun i => Fin.elim0 i
example : Convex ℝ {x | maximum.feasible x} := maximumForm.feasibleSetConvex

-- Objective curvature uses the ordinary real order, including for maximization.
example : ConcaveOn (β := ℝ) ℝ maximumForm.data.domain maximum.objective :=
  maximumForm.obj_concaveOn rfl

example : ConcaveOn (β := ℝ) ℝ {x | maximum.feasible x} maximum.objective :=
  maximumForm.obj_concaveOn_feasible rfl

-- Transport retains the derivation as data, and soundness follows its structure.
private def expressionTransportDepth {domain : Set ℝ} {curvature : Curvature} {f : ℝ → ℝ} :
    Derivation domain curvature f → Nat
  | .transport derivation _ => expressionTransportDepth derivation + 1
  | _ => 1

private def transportedObjective : Derivation (Set.Ici 0) .convex (fun x => objective x + 0) :=
  minimumCertificate.derivation.transport (fun x => (add_zero (objective x)).symm)

example : expressionTransportDepth minimumCertificate.derivation = 1 := rfl
example : expressionTransportDepth transportedObjective = 2 := rfl
example : ConvexOn ℝ (Set.Ici 0) (fun x => objective x + 0) := transportedObjective.sound

private def constraintTransportDepth {domain : Set ℝ} {predicate : ℝ → Prop} :
    ConstraintDerivation domain predicate → Nat
  | .transport derivation _ => constraintTransportDepth derivation + 1
  | _ => 1

private def transportedConstraint : ConstraintDerivation (Set.Ici 0) (fun x : ℝ => ¬ x < 1) :=
  boundRow.derivation.transport (fun _ => not_lt.symm)

example : constraintTransportDepth boundRow.derivation = 1 := rfl
example : constraintTransportDepth transportedConstraint = 2 := rfl
example : Convex ℝ (Set.Ici 0 ∩ {x : ℝ | ¬ x < 1}) := transportedConstraint.sound

-- With no rows, inclusion in a proper domain cannot be supplied.
private def emptyRows : Fin 0 → Row ℝ (Set.Ici 0) := Fin.elim0

example : ¬ (∀ x, (∀ i, (emptyRows i).Holds x) → x ∈ Set.Ici (0 : ℝ)) := by
  intro inclusion
  have h := inclusion (-1) (fun i => Fin.elim0 i)
  norm_num at h

-- An empty domain is valid when the original constraints are infeasible.
private def infeasibleData : Data ℝ where
  sense := .minimize
  domain := ∅
  domain_convex := convex_empty
  objective _ := 0
  objective_dcp := .atom { sound := convexOn_const 0 convex_empty }
  rowCount := 1
  rows _ :=
    { predicate := fun _ => False
      derivation := .convexSet (by simpa using (convex_empty : Convex ℝ (∅ : Set ℝ))) }
  feasible_mem_domain _ hx := (hx 0).elim

example (x : ℝ) : ¬ infeasibleData.toProblem.feasible x := fun hx => hx (0 : Fin 1)
example : Convex ℝ {x | infeasibleData.toProblem.feasible x} := infeasibleData.feasibleSetConvex
example : ConvexOn ℝ {x | infeasibleData.toProblem.feasible x}
    infeasibleData.toProblem.objective := infeasibleData.obj_convexOn_feasible rfl
example : IsDCP infeasibleData.toProblem := (Form.mk infeasibleData rfl).isDCP

-- Indices and stored sense prevent applying unrelated evidence.
example : True := by
  fail_if_success
    have _ : Derivation Set.univ .convex (fun x : ℝ => -(x ^ 2)) :=
      maximumCertificate.derivation
  fail_if_success
    have _ : Derivation (Set.Ici 0) .convex (fun x : ℝ => x) := minimumCertificate.derivation
  fail_if_success
    have _ : ConstraintDerivation (Set.Ici 0) (fun x : ℝ => 1 ≤ x) :=
      relativeCertificate.derivation
  fail_if_success
    have _ := maximumForm.obj_convexOn rfl
  fail_if_success
    have _ := minimumForm.obj_concaveOn rfl
  trivial

-- The mathematical API needs neither a norm nor coordinates.
example {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {p : Problem X ℝ} (form : Form p) : Convex ℝ {x | p.feasible x} :=
  form.feasibleSetConvex

example {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {p : Problem X ℝ} (form : Form p) (sense : form.data.sense = .minimize) :
    ConvexOn ℝ {x | p.feasible x} p.objective := form.obj_convexOn_feasible sense

end

end MorewTest.DCP.Basic
