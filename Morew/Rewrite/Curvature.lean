/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

/-!
# Curvature from representations with auxiliary variables

An exact representation describes the epigraph or hypograph on the stated
domain as the projection of a set in the input, bound, and auxiliary variables.
If this set is convex, its projection is convex, giving convexity of the
function for an epigraph and concavity for a hypograph.

For a representation with subtype inputs, use domain membership to construct
each input and apply `source_iff_exists`. Prove convexity in the product of the
ambient input, bound, and auxiliary vector spaces.
-/

@[expose] public section

namespace Morew.Rewrite

variable {X A : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup A] [Module ℝ A]

private theorem convex_of_exact_lift {s : Set X} {lifted : Set (X × A)}
    (hExact : ∀ x, x ∈ s ↔ ∃ a, (x, a) ∈ lifted)
    (hLifted : Convex ℝ lifted) : Convex ℝ s := by
  let projection := LinearMap.fst ℝ X A
  have hImage : projection '' lifted = s := by
    ext x
    rw [hExact x]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, hp⟩
    · rintro ⟨a, ha⟩
      exact ⟨(x, a), ha, rfl⟩
  rw [← hImage]
  exact hLifted.linear_image projection

/-- If the epigraph of `f` on `domain` is the projection of a convex set,
then `f` is convex on `domain`. Exactness requires an auxiliary value at
`t = f x` for every `x ∈ domain`. -/
theorem convexOn_of_lifted_epigraph {f : X → ℝ} {domain : Set X}
    {lifted : Set ((X × ℝ) × A)}
    (hExact : ∀ x t, x ∈ domain ∧ f x ≤ t ↔ ∃ a, ((x, t), a) ∈ lifted)
    (hLifted : Convex ℝ lifted) : ConvexOn ℝ domain f :=
  convexOn_of_convex_epigraph (convex_of_exact_lift (fun p => hExact p.1 p.2) hLifted)

/-- If the hypograph of `f` on `domain` is the projection of a convex set,
then `f` is concave on `domain`. Exactness requires an auxiliary value at
`t = f x` for every `x ∈ domain`. -/
theorem concaveOn_of_lifted_hypograph {f : X → ℝ} {domain : Set X}
    {lifted : Set ((X × ℝ) × A)}
    (hExact : ∀ x t, x ∈ domain ∧ t ≤ f x ↔ ∃ a, ((x, t), a) ∈ lifted)
    (hLifted : Convex ℝ lifted) : ConcaveOn ℝ domain f :=
  concaveOn_of_convex_hypograph (convex_of_exact_lift (fun p => hExact p.1 p.2) hLifted)

end Morew.Rewrite
