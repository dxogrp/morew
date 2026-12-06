/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

/-!
# DCP derivations

Expression derivations retain proved atoms and equality transport. Constraint
derivations certify convexity relative to an evaluation domain. Both carry
inspectable data whose soundness is proved from their constructors.
-/

@[expose] public section

namespace Morew.DCP

universe u

/-- The curvature certified for a real-valued expression. -/
inductive Curvature where
  /-- Constant on the evaluation domain. -/
  | constant
  /-- Both convex and concave on the evaluation domain. -/
  | affine
  /-- Convex on the evaluation domain. -/
  | convex
  /-- Concave on the evaluation domain. -/
  | concave
  deriving Inhabited, BEq, Repr

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- The semantic meaning of curvature on a convex evaluation domain.
Affine curvature concerns the stated domain, without asserting a global affine map. -/
def Curvature.Holds (curvature : Curvature) (domain : Set X) (f : X → ℝ) : Prop :=
  match curvature with
  | .constant => Convex ℝ domain ∧ ∃ c : ℝ, Set.EqOn f (fun _ => c) domain
  | .affine => ConvexOn ℝ domain f ∧ ConcaveOn ℝ domain f
  | .convex => ConvexOn ℝ domain f
  | .concave => ConcaveOn ℝ domain f

/-- A typed atom with proved curvature on its evaluation domain.
Fixed function parameters remain ordinary parameters of an atom declaration. -/
structure Atom (domain : Set X) (curvature : Curvature) (f : X → ℝ) : Prop where
  /-- The function has the stated curvature on the domain. -/
  sound : curvature.Holds domain f

/-- An expression derivation indexed by its domain, curvature, and total function. -/
inductive Derivation (domain : Set X) : Curvature → (X → ℝ) → Type u where
  /-- Use a proved atom for the exact indexed function. -/
  | atom {curvature : Curvature} {f : X → ℝ}
      (atom : Atom domain curvature f) : Derivation domain curvature f
  /-- Transfer a derivation along pointwise equality of the total functions. -/
  | transport {curvature : Curvature} {f g : X → ℝ}
      (derivation : Derivation domain curvature f) (correct : ∀ x, f x = g x) :
      Derivation domain curvature g

/-- Every expression derivation implies its semantic curvature statement. -/
theorem Derivation.sound {domain : Set X} {curvature : Curvature} {f : X → ℝ}
    (derivation : Derivation domain curvature f) : curvature.Holds domain f := by
  induction derivation with
  | atom atom => exact atom.sound
  | transport derivation correct ih =>
    simpa only [funext correct] using ih

/-- A constraint derivation indexed by its domain and total predicate.
Its convexity statement is relative to the domain; domain inclusion of feasible
points is a separate obligation of a problem representation. -/
inductive ConstraintDerivation (domain : Set X) : (X → Prop) → Type u where
  /-- Use a proof that the constraint set within the domain is convex. -/
  | convexSet {predicate : X → Prop}
      (convex : Convex ℝ (domain ∩ {x | predicate x})) :
      ConstraintDerivation domain predicate
  /-- Transfer a derivation along pointwise equivalence of the total predicates. -/
  | transport {predicate other : X → Prop}
      (derivation : ConstraintDerivation domain predicate)
      (correct : ∀ x, predicate x ↔ other x) : ConstraintDerivation domain other

/-- A constraint derivation certifies convexity within its evaluation domain. -/
theorem ConstraintDerivation.sound {domain : Set X} {predicate : X → Prop}
    (derivation : ConstraintDerivation domain predicate) :
    Convex ℝ (domain ∩ {x | predicate x}) := by
  induction derivation with
  | convexSet convex => exact convex
  | transport derivation correct ih =>
    simpa only [funext (fun x => propext (correct x))] using ih

end Morew.DCP
