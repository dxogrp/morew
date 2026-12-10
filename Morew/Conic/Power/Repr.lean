/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Conic.Power.Basic
public import Morew.Rewrite.Basic
public import Mathlib.Analysis.Convex.Function

import Morew.Rewrite.Curvature

/-!
# Exact scalar-power representations

Input types include the base-domain hypotheses. Hypographs use a nonnegative
auxiliary variable above the bound. `Real.rpow x p` and `x ^ p` have separate
representations; exponents zero and one require no sign condition on the base.
-/

@[expose] public section

namespace Morew.Conic.Power

/-- Convex positive powers on nonnegative bases. -/
def rpowEpigraph (p : ℝ) (hp : 1 < p) :
    EpigraphRepr (fun x : {x : ℝ // 0 ≤ x} => Real.rpow x.1 p) where
  Auxiliary := Unit
  target x t _ := (t, 1, x.1) ∈ (Cone.power (1 / p) (inverse_exponent_range p hp)).carrier
  source_iff_exists x t := by
    change x.1 ^ p ≤ t ↔ ∃ _ : Unit, (t, 1, x.1) ∈ POW (1 / p)
    simpa only [exists_const] using rpow_le_iff x.1 t p x.2 hp

/-- The epigraph of `x ^ p` for `p > 1` on nonnegative bases. -/
def rpowNotationEpigraph (p : ℝ) (hp : 1 < p) :
    EpigraphRepr (fun x : {x : ℝ // 0 ≤ x} => x.1 ^ p) :=
  rpowEpigraph p hp

/-- Convex negative powers on strictly positive bases. -/
def rpowNegativeEpigraph (p : ℝ) (hp : p < 0) :
    EpigraphRepr (fun x : {x : ℝ // 0 < x} => Real.rpow x.1 p) where
  Auxiliary := Unit
  target x t _ := (t, x.1, 1) ∈
    (Cone.power (1 / (1 - p)) (negative_exponent_range p hp)).carrier
  source_iff_exists x t := by
    change x.1 ^ p ≤ t ↔ ∃ _ : Unit, (t, x.1, 1) ∈ POW (1 / (1 - p))
    simpa only [exists_const] using rpow_neg_le_iff x.1 t p x.2 hp

/-- The epigraph of `x ^ p` for `p < 0` on positive bases. -/
def rpowNegativeNotationEpigraph (p : ℝ) (hp : p < 0) :
    EpigraphRepr (fun x : {x : ℝ // 0 < x} => x.1 ^ p) :=
  rpowNegativeEpigraph p hp

/-- Concave fractional powers, including negative hypograph bounds. -/
def rpowHypograph (p : ℝ) (hp : 0 < p ∧ p < 1) :
    HypographRepr (fun x : {x : ℝ // 0 ≤ x} => Real.rpow x.1 p) where
  Auxiliary := ℝ
  target x t u := 0 ≤ u ∧ t ≤ u ∧ (x.1, 1, u) ∈ (Cone.power p hp).carrier
  source_iff_exists x t := le_rpow_iff x.1 t p x.2 hp

/-- The hypograph of `x ^ p` for `0 < p < 1` on nonnegative bases. -/
def rpowNotationHypograph (p : ℝ) (hp : 0 < p ∧ p < 1) :
    HypographRepr (fun x : {x : ℝ // 0 ≤ x} => x.1 ^ p) :=
  rpowHypograph p hp

/-- The binary weighted geometric mean on nonnegative inputs. -/
def weightedGeoMeanHypograph (α : ℝ) (hα : 0 < α ∧ α < 1) :
    HypographRepr (fun x : {x : ℝ // 0 ≤ x} × {y : ℝ // 0 ≤ y} =>
      Real.rpow x.1.1 α * Real.rpow x.2.1 (1 - α)) where
  Auxiliary := ℝ
  target x t u := 0 ≤ u ∧ t ≤ u ∧ (x.1.1, x.2.1, u) ∈ (Cone.power α hα).carrier
  source_iff_exists x t := le_weightedGeomMean_iff x.1.1 x.2.1 t α x.1.2 x.2.2 hα

/-- For `0 < α < 1`, the weighted geometric mean of two nonnegative inputs is concave.
The constraints in `weightedGeoMeanHypograph`, together with the domain
conditions, define a convex set whose projection is the hypograph. -/
theorem concaveOn_weightedGeoMean (α : ℝ) (hα : 0 < α ∧ α < 1) :
    ConcaveOn ℝ (Set.Ici 0 ×ˢ Set.Ici 0) (fun x : ℝ × ℝ => x.1 ^ α * x.2 ^ (1 - α)) := by
  let domain : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Ici 0
  let Lift := ((ℝ × ℝ) × ℝ) × ℝ
  let lifted : Set Lift := {p | p.1.1 ∈ domain ∧ 0 ≤ p.2 ∧ p.1.2 ≤ p.2 ∧
    (p.1.1.1, p.1.1.2, p.2) ∈ (Cone.power α hα).carrier}
  apply Rewrite.concaveOn_of_lifted_hypograph (domain := domain) (lifted := lifted)
  · intro x t
    change (_ ∧ _) ↔ ∃ u : ℝ, x ∈ domain ∧ 0 ≤ u ∧ t ≤ u ∧
      (x.1, x.2, u) ∈ (Cone.power α hα).carrier
    by_cases hx : x ∈ domain
    · simp only [hx, true_and]
      exact (weightedGeoMeanHypograph α hα).source_iff_exists (⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩) t
    · simp only [hx, false_and, exists_false]
  · let input : Lift →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.fst.comp AffineMap.fst
    let bound : Lift →ᵃ[ℝ] ℝ := AffineMap.snd.comp AffineMap.fst
    let auxiliary : Lift →ᵃ[ℝ] ℝ := AffineMap.snd
    let coneMap : Lift →ᵃ[ℝ] (ℝ × ℝ × ℝ) :=
      (AffineMap.fst.comp input).prod ((AffineMap.snd.comp input).prod auxiliary)
    have hDomain : Convex ℝ domain := (convex_Ici 0).prod (convex_Ici 0)
    have hBound : Convex ℝ {p : Lift | p.1.2 ≤ p.2} := by
      convert Convex.affine_preimage (auxiliary - bound) (convex_Ici 0) using 1
      ext p
      exact sub_nonneg.symm
    exact (hDomain.affine_preimage input).inter
      (((convex_Ici 0).affine_preimage auxiliary).inter
        (hBound.inter ((Cone.power α hα).carrier.convex.affine_preimage coneMap)))

/-- Weighted geometric mean with notation for both powers. -/
def weightedGeoMeanNotationHypograph (α : ℝ) (hα : 0 < α ∧ α < 1) :
    HypographRepr (fun x : {x : ℝ // 0 ≤ x} × {y : ℝ // 0 ≤ y} =>
      x.1.1 ^ α * x.2.1 ^ (1 - α)) := weightedGeoMeanHypograph α hα

/-- Weighted geometric mean with notation only for the left power. -/
def weightedGeoMeanLeftNotationHypograph (α : ℝ) (hα : 0 < α ∧ α < 1) :
    HypographRepr (fun x : {x : ℝ // 0 ≤ x} × {y : ℝ // 0 ≤ y} =>
      x.1.1 ^ α * Real.rpow x.2.1 (1 - α)) := weightedGeoMeanHypograph α hα

/-- Weighted geometric mean with notation only for the right power. -/
def weightedGeoMeanRightNotationHypograph (α : ℝ) (hα : 0 < α ∧ α < 1) :
    HypographRepr (fun x : {x : ℝ // 0 ≤ x} × {y : ℝ // 0 ≤ y} =>
      Real.rpow x.1.1 α * x.2.1 ^ (1 - α)) := weightedGeoMeanHypograph α hα

/-- The zeroth real power is the constant one on every real input. -/
def rpowZeroEpigraph : EpigraphRepr (fun x : ℝ => Real.rpow x 0) where
  Auxiliary := Unit
  target _ t _ := 1 ≤ t
  source_iff_exists x t := by
    change x ^ (0 : ℝ) ≤ t ↔ ∃ _ : Unit, 1 ≤ t
    simp only [Real.rpow_zero, exists_const]

/-- The zeroth real power has the constant-one hypograph on every real input. -/
def rpowZeroHypograph : HypographRepr (fun x : ℝ => Real.rpow x 0) where
  Auxiliary := Unit
  target _ t _ := t ≤ 1
  source_iff_exists x t := by
    change t ≤ x ^ (0 : ℝ) ↔ ∃ _ : Unit, t ≤ 1
    simp only [Real.rpow_zero, exists_const]

/-- The first real power has the unchanged epigraph on every real input. -/
def rpowOneEpigraph : EpigraphRepr (fun x : ℝ => Real.rpow x 1) where
  Auxiliary := Unit
  target x t _ := x ≤ t
  source_iff_exists x t := by
    change x ^ (1 : ℝ) ≤ t ↔ ∃ _ : Unit, x ≤ t
    simp only [Real.rpow_one, exists_const]

/-- The first real power has the unchanged hypograph on every real input. -/
def rpowOneHypograph : HypographRepr (fun x : ℝ => Real.rpow x 1) where
  Auxiliary := Unit
  target x t _ := t ≤ x
  source_iff_exists x t := by
    change t ≤ x ^ (1 : ℝ) ↔ ∃ _ : Unit, t ≤ x
    simp only [Real.rpow_one, exists_const]

/-- The epigraph of `x ^ (0 : ℝ)`. -/
def rpowZeroNotationEpigraph : EpigraphRepr (fun x : ℝ => x ^ (0 : ℝ)) :=
  rpowZeroEpigraph

/-- The hypograph of `x ^ (0 : ℝ)`. -/
def rpowZeroNotationHypograph : HypographRepr (fun x : ℝ => x ^ (0 : ℝ)) :=
  rpowZeroHypograph

/-- The epigraph of `x ^ (1 : ℝ)`. -/
def rpowOneNotationEpigraph : EpigraphRepr (fun x : ℝ => x ^ (1 : ℝ)) :=
  rpowOneEpigraph

/-- The hypograph of `x ^ (1 : ℝ)`. -/
def rpowOneNotationHypograph : HypographRepr (fun x : ℝ => x ^ (1 : ℝ)) :=
  rpowOneHypograph

end Morew.Conic.Power
