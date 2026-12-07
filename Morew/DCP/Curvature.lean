/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

/-!
# DCP curvature

Curvature describes a total real-valued function on a certified convex domain.
The elementary closure rules preserve these domain-relative statements.
-/

@[expose] public section

namespace Morew.DCP

universe u v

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

/-- Curvature implications used by the DCP rules. -/
inductive Curvature.WeakensTo : Curvature → Curvature → Prop where
  /-- A curvature statement implies itself. -/
  | refl (curvature : Curvature) : WeakensTo curvature curvature
  /-- A constant function is affine on its domain. -/
  | constantAffine : WeakensTo .constant .affine
  /-- An affine function is convex on its domain. -/
  | affineConvex : WeakensTo .affine .convex
  /-- An affine function is concave on its domain. -/
  | affineConcave : WeakensTo .affine .concave
  /-- Curvature implications compose. -/
  | trans {first middle last : Curvature} :
      WeakensTo first middle → WeakensTo middle last → WeakensTo first last

/-- Negation exchanges convex and concave curvature. -/
def Curvature.neg : Curvature → Curvature
  | .constant => .constant
  | .affine => .affine
  | .convex => .concave
  | .concave => .convex

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- The semantic meaning of curvature on a convex evaluation domain.
Affine curvature concerns the stated domain, without asserting a global affine map. -/
def Curvature.Holds (curvature : Curvature) (domain : Set X) (f : X → ℝ) : Prop :=
  match curvature with
  | .constant => Convex ℝ domain ∧ ∃ c : ℝ, Set.EqOn f (fun _ => c) domain
  | .affine => ConvexOn ℝ domain f ∧ ConcaveOn ℝ domain f
  | .convex => ConvexOn ℝ domain f
  | .concave => ConcaveOn ℝ domain f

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

namespace Curvature.Holds

variable {domain smaller : Set X} {curvature other : Curvature} {f g : X → ℝ}

/-- Every curvature statement certifies convexity of its domain. -/
theorem domainConvex (hf : curvature.Holds domain f) : Convex ℝ domain := by
  cases curvature with
  | constant => exact hf.1
  | affine => exact hf.1.1
  | convex => exact hf.1
  | concave => exact hf.1

/-- A constant function has every curvature on a convex domain. -/
theorem const (curvature : Curvature) (hDomain : Convex ℝ domain) (c : ℝ) :
    curvature.Holds domain (fun _ : X => c) := by
  cases curvature with
  | constant => exact ⟨hDomain, c, fun _ _ => rfl⟩
  | affine => exact ⟨convexOn_const c hDomain, concaveOn_const c hDomain⟩
  | convex => exact convexOn_const c hDomain
  | concave => exact concaveOn_const c hDomain

/-- An affine map has affine curvature on every convex domain. -/
theorem affineMap (map : X →ᵃ[ℝ] ℝ) (hDomain : Convex ℝ domain) :
    Curvature.affine.Holds domain map := by
  constructor
  · exact ((convexOn_id (𝕜 := ℝ) convex_univ).comp_affineMap map).subset
      (fun _ _ => Set.mem_univ _) hDomain
  · exact ((concaveOn_id (𝕜 := ℝ) convex_univ).comp_affineMap map).subset
      (fun _ _ => Set.mem_univ _) hDomain

/-- Weaker curvature follows from a certified curvature implication. -/
theorem weaken (hf : curvature.Holds domain f) (h : curvature.WeakensTo other) :
    other.Holds domain f := by
  induction h with
  | refl => exact hf
  | constantAffine =>
      obtain ⟨hDomain, c, hc⟩ := hf
      exact ⟨(convexOn_const c hDomain).congr hc.symm,
        (concaveOn_const c hDomain).congr hc.symm⟩
  | affineConvex => exact hf.1
  | affineConcave => exact hf.2
  | trans _ _ first second => exact second (first hf)

/-- Negation reverses the curvature of an expression. -/
theorem neg (hf : curvature.Holds domain f) :
    curvature.neg.Holds domain (fun x => -f x) := by
  cases curvature with
  | constant =>
      obtain ⟨hDomain, c, hc⟩ := hf
      exact ⟨hDomain, -c, fun x hx => congrArg Neg.neg (hc hx)⟩
  | affine => exact ⟨hf.2.neg, hf.1.neg⟩
  | convex => exact hf.neg
  | concave => exact hf.neg

/-- Multiplication by a nonnegative scalar preserves curvature. -/
theorem smul_nonneg (hf : curvature.Holds domain f) (a : ℝ) (ha : 0 ≤ a) :
    curvature.Holds domain (fun x => a • f x) := by
  cases curvature with
  | constant =>
      obtain ⟨hDomain, c, hc⟩ := hf
      exact ⟨hDomain, a • c, fun x hx => congrArg (a • ·) (hc hx)⟩
  | affine => exact ⟨hf.1.smul ha, hf.2.smul ha⟩
  | convex => exact hf.smul ha
  | concave => exact hf.smul ha

/-- Addition preserves a common curvature. -/
theorem add (hf : curvature.Holds domain f) (hg : curvature.Holds domain g) :
    curvature.Holds domain (fun x => f x + g x) := by
  cases curvature with
  | constant =>
      obtain ⟨hDomain, c, hc⟩ := hf
      obtain ⟨_, d, hd⟩ := hg
      exact ⟨hDomain, c + d, fun x hx => congrArg₂ (· + ·) (hc hx) (hd hx)⟩
  | affine => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | convex => exact hf.add hg
  | concave => exact hf.add hg

/-- Finite sums preserve a common curvature, including the empty sum. -/
theorem sum {ι : Type v} {f : ι → X → ℝ} (curvature : Curvature) (s : Finset ι)
    (hDomain : Convex ℝ domain) (hf : ∀ i ∈ s, curvature.Holds domain (f i)) :
    curvature.Holds domain (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const curvature hDomain 0
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (hf i (Finset.mem_insert_self i s)).add
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Curvature restricts to any smaller certified convex domain. -/
theorem restrict (hf : curvature.Holds domain f) (inclusion : smaller ⊆ domain)
    (hSmaller : Convex ℝ smaller) : curvature.Holds smaller f := by
  cases curvature with
  | constant =>
      obtain ⟨_, c, hc⟩ := hf
      exact ⟨hSmaller, c, fun _ hx => hc (inclusion hx)⟩
  | affine => exact ⟨hf.1.subset inclusion hSmaller, hf.2.subset inclusion hSmaller⟩
  | convex => exact hf.subset inclusion hSmaller
  | concave => exact hf.subset inclusion hSmaller

/-- Affine precomposition preserves curvature when its range lies in the atom domain. -/
theorem compAffineMap {Y : Type v} [AddCommGroup Y] [Module ℝ Y]
    {target : Set Y} {f : Y → ℝ} (hf : curvature.Holds target f)
    (map : X →ᵃ[ℝ] Y) (hDomain : Convex ℝ domain)
    (range : Set.MapsTo map domain target) :
    curvature.Holds domain (fun x => f (map x)) := by
  cases curvature with
  | constant =>
      obtain ⟨_, c, hc⟩ := hf
      exact ⟨hDomain, c, fun _ hx => hc (range hx)⟩
  | affine =>
      exact ⟨(hf.1.comp_affineMap map).subset range hDomain,
        (hf.2.comp_affineMap map).subset range hDomain⟩
  | convex => exact (hf.comp_affineMap map).subset range hDomain
  | concave => exact (hf.comp_affineMap map).subset range hDomain

end Curvature.Holds

/-- Forget stronger atom curvature while retaining its monotonicity and output ranges. -/
def Atom.weaken {domain : Set X} {source target : Curvature} {f : X → ℝ}
    (atom : Atom domain source f) (weakening : source.WeakensTo target) :
    Atom domain target f where
  sound := atom.sound.weaken weakening
  monotonicity := atom.monotonicity
  ranges := atom.ranges

end Morew.DCP
