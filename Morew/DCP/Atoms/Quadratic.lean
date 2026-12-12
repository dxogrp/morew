/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Derivation
public import Morew.Fn.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Morew.Conic.SecondOrder
import Morew.QuadConic.Basic

/-! DCP certificates for quadratic forms, squared Euclidean norms, and their perspectives. -/

@[expose] public section

namespace Morew.DCP.Atoms

open Matrix

noncomputable section

/-- A real vector's self-dot product is convex and nonnegative. -/
def dotProductSelf {ι : Type*} [Fintype ι] :
    Atom Set.univ .convex (fun x : ι → ℝ => x ⬝ᵥ x) where
  sound := by
    change ConvexOn ℝ Set.univ (fun x : ι → ℝ => x ⬝ᵥ x)
    exact QuadConic.convexOn_quadratic
      (LinearMap.BilinMap.toQuadraticMap (dotProductBilin ℝ ℝ))
      (fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
  ranges := [{ target := Set.Ici 0, sound := fun x _ =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i) }]

/-- The square of the Euclidean norm is convex and nonnegative, including in dimension zero. -/
def norm2Sq {n : Nat} : Atom Set.univ .convex (fun x : Fin n → ℝ => Fn.norm2 x ^ 2) where
  sound := by
    change ConvexOn ℝ Set.univ (fun x : Fin n → ℝ => Fn.norm2 x ^ 2)
    have convex : ConvexOn ℝ Set.univ (fun x : Fin n → ℝ => x ⬝ᵥ x) := dotProductSelf.sound
    refine convex.congr fun x _ => ?_
    rw [Fn.norm2_sq_eq_sum]
    simp only [dotProduct, pow_two]
  ranges := [{ target := Set.Ici 0, sound := fun x _ => sq_nonneg (Fn.norm2 x) }]

private theorem quadForm_nonpos {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : (-Q).PosSemidef) (x : Fin n → ℝ) : Fn.quadForm x Q ≤ 0 := by
  have h := Fn.quadForm_nonneg x (-Q) hQ
  rw [Fn.quadForm_eq_dotProduct_mulVec, Matrix.neg_mulVec, dotProduct_neg] at h
  exact neg_nonneg.mp h

/-- A fixed positive-semidefinite matrix gives a convex, nonnegative quadratic form. -/
def quadForm {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
    Atom Set.univ .convex (fun x => Fn.quadForm x Q) where
  sound := by
    refine (QuadConic.convexOn_quadratic Q.toQuadraticForm' ?_).congr fun x _ =>
      (Fn.quadForm_eq_toQuadraticForm x Q).symm
    intro x
    rw [← Fn.quadForm_eq_toQuadraticForm]
    exact Fn.quadForm_nonneg x Q hQ
  ranges := [{ target := Set.Ici 0, sound := fun x _ => Fn.quadForm_nonneg x Q hQ }]

/-- The native matrix expression for a positive-semidefinite quadratic form. -/
def quadFormNative {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) :
    Atom Set.univ .convex (fun x => x ⬝ᵥ (Q *ᵥ x)) :=
  quadForm Q hQ

/-- A fixed negative-semidefinite matrix gives a concave, nonpositive quadratic form. -/
def quadFormConcave {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : (-Q).PosSemidef) :
    Atom Set.univ .concave (fun x => Fn.quadForm x Q) where
  sound := by
    refine (QuadConic.concaveOn_quadratic Q.toQuadraticForm' ?_).congr fun x _ =>
      (Fn.quadForm_eq_toQuadraticForm x Q).symm
    intro x
    rw [← Fn.quadForm_eq_toQuadraticForm]
    exact quadForm_nonpos Q hQ x
  ranges := [{ target := Set.Iic 0, sound := fun x _ => by exact quadForm_nonpos Q hQ x }]

/-- The native matrix expression for a negative-semidefinite quadratic form. -/
def quadFormNativeConcave {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : (-Q).PosSemidef) :
    Atom Set.univ .concave (fun x => x ⬝ᵥ (Q *ᵥ x)) :=
  quadFormConcave Q hQ

private theorem convexOn_sumSquaresDiv {n : Nat} :
    ConvexOn ℝ {x : (Fin n → ℝ) × ℝ | 0 < x.2}
      (fun x => (∑ i, x.1 i ^ 2) / x.2) := by
  let input := LinearMap.fst ℝ ((Fin n → ℝ) × ℝ) ℝ
  let bound := LinearMap.snd ℝ ((Fin n → ℝ) × ℝ) ℝ
  let numerator := (LinearMap.fst ℝ (Fin n → ℝ) ℝ).comp input
  let denominator := (LinearMap.snd ℝ (Fin n → ℝ) ℝ).comp input
  let coordinates := bound.prod (((1 / 2 : ℝ) • denominator).prod numerator)
  apply convexOn_of_convex_epigraph
  convert ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).linear_preimage denominator).inter
    ((Conic.Cone.rotatedSecondOrder n).carrier.convex.linear_preimage coordinates) using 1
  ext p
  change (0 < p.1.2 ∧ (∑ i, p.1.1 i ^ 2) / p.1.2 ≤ p.2) ↔
    0 < p.1.2 ∧ (p.2, (1 / 2 : ℝ) * p.1.2, p.1.1) ∈ (Conic.Cone.rotatedSecondOrder n).carrier
  rw [one_div_mul_eq_div]
  exact and_congr_right (fun hy => Conic.SecondOrder.sumSquares_div_le_iff _ _ _ hy)

private theorem vectorSquareDiv_compare {X : Type*} (square : X → ℝ)
    {x y : X × ℝ} (hy : 0 < y.2) (nonnegative : 0 ≤ square y.1)
    (hxy : x.1 = y.1 ∧ y.2 ≤ x.2) : square x.1 / x.2 ≤ square y.1 / y.2 := by
  rw [hxy.1]
  exact div_le_div_of_nonneg_left nonnegative hy hxy.2

/-- A sum of squares divided by a positive scalar is jointly convex and nonnegative.
It is nonincreasing in the denominator when the numerator vector is fixed. -/
def sumSquaresDiv {n : Nat} :
    Atom {x : (Fin n → ℝ) × ℝ | 0 < x.2} .convex (fun x => (∑ i, x.1 i ^ 2) / x.2) where
  sound := by exact convexOn_sumSquaresDiv
  monotonicity := {
    relation := fun x y => x.1 = y.1 ∧ y.2 ≤ x.2
    sound := by
      intro x _ y hy hxy
      exact vectorSquareDiv_compare (fun z => ∑ i, z i ^ 2) hy
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) hxy }
  ranges := [{
    target := Set.Ici 0
    sound := fun _ hx => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hx.le }]

/-- The self-dot product of a finite vector divided by a positive scalar. -/
def dotProductSelfDiv {n : Nat} :
    Atom {x : (Fin n → ℝ) × ℝ | 0 < x.2} .convex (fun x => (x.1 ⬝ᵥ x.1) / x.2) where
  sound := by
    change ConvexOn ℝ {x : (Fin n → ℝ) × ℝ | 0 < x.2} (fun x => (x.1 ⬝ᵥ x.1) / x.2)
    refine convexOn_sumSquaresDiv.congr fun x _ => ?_
    simp only [dotProduct, pow_two]
  monotonicity := {
    relation := fun x y => x.1 = y.1 ∧ y.2 ≤ x.2
    sound := by
      intro x _ y hy hxy
      exact vectorSquareDiv_compare (fun z => z ⬝ᵥ z) hy
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hxy }
  ranges := [{
    target := Set.Ici 0
    sound := fun _ hx => div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) hx.le }]

/-- The squared Euclidean norm of a finite vector divided by a positive scalar. -/
def norm2SqDiv {n : Nat} :
    Atom {x : (Fin n → ℝ) × ℝ | 0 < x.2} .convex (fun x => Fn.norm2 x.1 ^ 2 / x.2) where
  sound := by
    change ConvexOn ℝ {x : (Fin n → ℝ) × ℝ | 0 < x.2} (fun x => Fn.norm2 x.1 ^ 2 / x.2)
    refine convexOn_sumSquaresDiv.congr fun x _ => ?_
    rw [Fn.norm2_sq_eq_sum]
  monotonicity := {
    relation := fun x y => x.1 = y.1 ∧ y.2 ≤ x.2
    sound := by
      intro x _ y hy hxy
      exact vectorSquareDiv_compare (fun z => Fn.norm2 z ^ 2) hy (sq_nonneg _) hxy }
  ranges := [{ target := Set.Ici 0, sound := fun _ hx => div_nonneg (sq_nonneg _) hx.le }]

/-- The squared norm on Euclidean space divided by a positive scalar. -/
def euclideanNormSqDiv {n : Nat} :
    Atom {x : EuclideanSpace ℝ (Fin n) × ℝ | 0 < x.2} .convex (fun x => ‖x.1‖ ^ 2 / x.2) where
  sound := by
    let coordinates := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    let input := (coordinates.comp (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)).prod
      (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
    have convex : ConvexOn ℝ {x : (Fin n → ℝ) × ℝ | 0 < x.2}
        (fun x => Fn.norm2 x.1 ^ 2 / x.2) := norm2SqDiv.sound
    exact convex.comp_linearMap input
  monotonicity := {
    relation := fun x y => x.1 = y.1 ∧ y.2 ≤ x.2
    sound := by
      intro x _ y hy hxy
      exact vectorSquareDiv_compare (fun z => ‖z‖ ^ 2) hy (sq_nonneg _) hxy }
  ranges := [{ target := Set.Ici 0, sound := fun _ hx => div_nonneg (sq_nonneg _) hx.le }]

private theorem squareDiv_compare {x y : Fin 2 → ℝ} (hy : 0 < y 1)
    (hSquare : x 0 ^ 2 ≤ y 0 ^ 2) (hDenominator : y 1 ≤ x 1) :
    x 0 ^ 2 / x 1 ≤ y 0 ^ 2 / y 1 :=
  (div_le_div_of_nonneg_left (sq_nonneg _) hy hDenominator).trans
    (div_le_div_of_nonneg_right hSquare hy.le)

/-- A square divided by a positive scalar is jointly convex and nonnegative.
It is nonincreasing in the denominator when the first argument is fixed. -/
def squareDiv : Atom {x : Fin 2 → ℝ | 0 < x 1} .convex (fun x => x 0 ^ 2 / x 1) where
  sound := by
    let input : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) × ℝ :=
      (LinearMap.pi fun _ : Fin 1 => LinearMap.proj 0).prod (LinearMap.proj 1)
    change ConvexOn ℝ {x : Fin 2 → ℝ | 0 < x 1} (fun x => x 0 ^ 2 / x 1)
    refine (convexOn_sumSquaresDiv.comp_linearMap input).congr fun x _ => ?_
    change (∑ _ : Fin 1, x 0 ^ 2) / x 1 = x 0 ^ 2 / x 1
    rw [Fin.sum_univ_one]
  monotonicity := .args (fun i => Fin.cases .unspecified (fun _ => .decreasing) i) (by
    intro x _ y hy hxy
    have hFirst : x 0 = y 0 := hxy 0
    exact squareDiv_compare hy (le_of_eq (congrArg (· ^ (2 : Nat)) hFirst)) (hxy 1))
  ranges := [{ target := Set.Ici 0, sound := fun x hx => div_nonneg (sq_nonneg (x 0)) hx.le }]

private theorem convex_squareDivDomain {s : Set ℝ} (hs : Convex ℝ s) :
    Convex ℝ {x : Fin 2 → ℝ | x 0 ∈ s ∧ 0 < x 1} := by
  let first : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let second : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  exact (hs.linear_preimage first).inter ((convex_Ioi (𝕜 := ℝ) 0).linear_preimage second)

/-- With a nonnegative first argument, a square divided by a positive scalar is
nondecreasing in the first argument and nonincreasing in the denominator. -/
def squareDivNonneg :
    Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 < x 1} .convex (fun x => x 0 ^ 2 / x 1) :=
  { squareDiv.restrict (smaller := {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 < x 1}) (fun _ hx => hx.2)
      (by exact convex_squareDivDomain (convex_Ici 0)) with
    monotonicity := .args (fun i => Fin.cases .increasing (fun _ => .decreasing) i) (by
      intro x hx y hy hxy
      exact squareDiv_compare hy.2 (pow_le_pow_left₀ hx.1 (hxy 0) 2) (hxy 1)) }

/-- With a nonpositive first argument, a square divided by a positive scalar is
nonincreasing in both arguments. -/
def squareDivNonpos :
    Atom {x : Fin 2 → ℝ | x 0 ≤ 0 ∧ 0 < x 1} .convex (fun x => x 0 ^ 2 / x 1) :=
  { squareDiv.restrict (smaller := {x : Fin 2 → ℝ | x 0 ≤ 0 ∧ 0 < x 1}) (fun _ hx => hx.2)
      (by exact convex_squareDivDomain (convex_Iic 0)) with
    monotonicity := .args (fun _ => .decreasing) (by
      intro x hx y hy hxy
      exact squareDiv_compare hy.2 (even_two.pow_le_pow_of_nonpos hx.1 (hxy 0)) (hxy 1)) }

end

end Morew.DCP.Atoms

namespace Morew.DCP.Derivation

open Matrix

variable {X : Type u} [AddCommGroup X] [Module ℝ X] {domain : Set X} {n : ℕ}

/-- Compose the scalar perspective with a nonnegative convex Euclidean norm. -/
noncomputable def compNorm2SqDiv (v : X → Fin n → ℝ) (t : X → ℝ)
    (norm : Derivation domain .convex (fun x => Fn.norm2 (v x)))
    (denom : Derivation domain .concave t)
    (range : Set.MapsTo (fun x => (v x, t x)) domain {p | 0 < p.2}) :
    Derivation domain .convex (fun x => Fn.norm2 (v x) ^ 2 / t x) :=
  .compArgsConvex (g := fun x => ![Fn.norm2 (v x), t x]) Atoms.squareDivNonneg
    (Fin.cases (motive := fun _ => Monotonicity) .increasing (fun _ => .decreasing))
    norm.sound.domainConvex (Fin.cons norm (Fin.cons denom (fun i => i.elim0)))
    (fun x hx => ⟨Fn.norm2_nonneg (v x), range hx⟩) Atoms.squareDivNonneg.monotonicity.sound

/-- Express the perspective of a sum of squares using its Euclidean norm. -/
noncomputable def compSumSquaresDiv (v : X → Fin n → ℝ) (t : X → ℝ)
    (norm : Derivation domain .convex (fun x => Fn.norm2 (v x)))
    (denom : Derivation domain .concave t)
    (range : Set.MapsTo (fun x => (v x, t x)) domain {p | 0 < p.2}) :
    Derivation domain .convex (fun x => (∑ i, v x i ^ 2) / t x) :=
  (compNorm2SqDiv v t norm denom range).transport (fun x => by rw [Fn.norm2_sq_eq_sum])

/-- Express the perspective of a self-dot product as a sum of squares. -/
noncomputable def compDotProductSelfDiv (v : X → Fin n → ℝ) (t : X → ℝ)
    (norm : Derivation domain .convex (fun x => Fn.norm2 (v x)))
    (denom : Derivation domain .concave t)
    (range : Set.MapsTo (fun x => (v x, t x)) domain {p | 0 < p.2}) :
    Derivation domain .convex (fun x => (v x ⬝ᵥ v x) / t x) :=
  (compSumSquaresDiv v t norm denom range).transport (fun x => by simp only [dotProduct, pow_two])

end Morew.DCP.Derivation
