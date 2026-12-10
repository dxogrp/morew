/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Curvature

/-!
# DCP atom certificates

Atoms record proved curvature, monotonicity, and output ranges on an explicit domain.
-/

@[expose] public section

namespace Morew.DCP

universe u

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- A comparison relation under which a function is nondecreasing on its domain. -/
structure MonotonicityEvidence (domain : Set X) (f : X → ℝ) : Type u where
  /-- The comparison required between two inputs. -/
  relation : X → X → Prop
  /-- Related inputs in the domain have ordered outputs. -/
  sound : ∀ ⦃x⦄, x ∈ domain → ∀ ⦃y⦄, y ∈ domain → relation x y → f x ≤ f y

/-- Equality supplies a comparison without any monotonicity assumption. -/
def MonotonicityEvidence.unspecified (domain : Set X) (f : X → ℝ) :
    MonotonicityEvidence domain f where
  relation := Eq
  sound := fun _ _ _ _ h => (congrArg f h).le

/-- A proved output range on the atom's evaluation domain. -/
structure RangeFact (domain : Set X) (f : X → ℝ) where
  /-- The set containing every output on the evaluation domain. -/
  target : Set ℝ
  /-- Every input in the evaluation domain produces an output in the target. -/
  sound : Set.MapsTo f domain target

/-- A typed atom with proved curvature, monotonicity, and optional output ranges.
Fixed function parameters remain ordinary parameters of an atom declaration. -/
structure Atom (domain : Set X) (curvature : Curvature) (f : X → ℝ) : Type u where
  /-- The function has the stated curvature on the domain. -/
  sound : curvature.Holds domain f
  /-- The comparison under which the atom is nondecreasing on its domain. -/
  monotonicity : MonotonicityEvidence domain f := .unspecified domain f
  /-- Additional proved output ranges on the evaluation domain. -/
  ranges : List (RangeFact domain f) := []

/-- Forget stronger atom curvature while retaining its monotonicity and output ranges. -/
def Atom.weaken {domain : Set X} {source target : Curvature} {f : X → ℝ}
    (atom : Atom domain source f) (weakening : source.WeakensTo target) :
    Atom domain target f where
  sound := atom.sound.weaken weakening
  monotonicity := atom.monotonicity
  ranges := atom.ranges

/-- Restrict an atom to a smaller convex domain, retaining its comparison and output ranges. -/
def Atom.restrict {domain smaller : Set X} {curvature : Curvature} {f : X → ℝ}
    (atom : Atom domain curvature f) (inclusion : smaller ⊆ domain)
    (hSmaller : Convex ℝ smaller) : Atom smaller curvature f where
  sound := atom.sound.restrict inclusion hSmaller
  monotonicity := {
    relation := atom.monotonicity.relation
    sound := fun _ hx _ hy h => atom.monotonicity.sound (inclusion hx) (inclusion hy) h }
  ranges := atom.ranges.map fun range => ⟨range.target, range.sound.mono_left inclusion⟩

end Morew.DCP
