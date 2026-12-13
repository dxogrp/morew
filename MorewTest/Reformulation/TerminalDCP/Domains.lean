/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.DCP

/-! Terminal DCP domain evidence from bounds, aliases, and scoped premises. -/

@[expose] public section

namespace MorewTest.Reformulation.TerminalDCP

open Morew Morew.DCP
open scoped Matrix
noncomputable section

def klProjection (q : Fin 4 → ℝ) :=
  problem (x : Fin 4 → ℝ)
    minimize ∑ i, (x i * Real.log (x i / q i) - x i + q i)
    subject to
      nonnegative : 0 ≤ x
      mass : ∑ i, x i = 1

abbrev klReference : Fin 4 → ℝ := ![1, 2, 3, 4]

reformulation certifiedLiteralKlProjection : (klProjection klReference) := by dcp

example : certifiedLiteralKlProjection.dcpForm.data.toProblem = klProjection klReference :=
  certifiedLiteralKlProjection.dcpForm.represents

def klTransport (q : Matrix (Fin 2) (Fin 3) ℝ) :=
  problem (x : Fin 2 → Fin 3 → ℝ)
    minimize ∑ i, ∑ j, Fn.klDiv (x i j) (q i j)
    subject to
      nonnegative : 0 ≤ x
      rows : ∀ i, ∑ j, x i j = 1
      columns : ∀ j, ∑ i, x i j = 2 / 3

reformulation certifiedLiteralKlTransport : (klTransport !![1, 2, 3; 4, 5, 6]) := by dcp

example : certifiedLiteralKlTransport.dcpForm.data.toProblem = klTransport !![1, 2, 3; 4, 5, 6] :=
  certifiedLiteralKlTransport.dcpForm.represents

abbrev margin (x : ℝ) : ℝ := x + 1

def directLogMargin :=
  problem (x : ℝ)
    maximize Real.log (x + 1)
    subject to
      lower : 1 ≤ x + 1

def aliasedLogMargin :=
  problem (x : ℝ)
    maximize Real.log (x + 1)
    subject to
      lower : 1 ≤ margin x

reformulation certifiedDirectLogMargin : directLogMargin := by dcp

reformulation certifiedAliasedLogMargin : aliasedLogMargin := by dcp

example : certifiedDirectLogMargin.dcpForm.data.toProblem = directLogMargin :=
  certifiedDirectLogMargin.dcpForm.represents

example : certifiedAliasedLogMargin.dcpForm.data.toProblem = aliasedLogMargin :=
  certifiedAliasedLogMargin.dcpForm.represents

def shiftedCoshSquare :=
  problem (x : Fin 2 → ℝ) (w t : ℝ)
    minimize (Real.cosh (x 0) + w - 2)^2
    subject to
      lower : 1 ≤ w
      upper : t ≥ ∑ i, x i

reformulation certifiedShiftedCoshSquare : shiftedCoshSquare := by dcp

example : ConvexOn ℝ {p | shiftedCoshSquare.feasible p} shiftedCoshSquare.objective :=
  certifiedShiftedCoshSquare.dcpForm.obj_convexOn_feasible rfl

def shiftedRootUtility (n : ℕ) (i : Fin n) :=
  problem (x : Fin n → ℝ) (w t : ℝ)
    maximize Real.log (Real.sqrt (x i.rev + ((1 / 2 : ℚ) : ℝ)) + w - 1)
    subject to
      nonnegative : 0 ≤ (2 : ℝ) • x
      lower : 1 ≤ w
      upper : t ≥ ∑ i, x i

section
variable (n : ℕ) (i : Fin n)

reformulation certifiedShiftedRootUtility : (shiftedRootUtility n i) := by dcp

example : ConcaveOn (β := ℝ) ℝ {p | (shiftedRootUtility n i).feasible p}
    (shiftedRootUtility n i).objective :=
  (certifiedShiftedRootUtility.dcpForm n i).obj_concaveOn_feasible rfl

end

def shiftedRootWithAffineBounds :=
  problem (x w z : ℝ)
    maximize Real.log (Real.sqrt x + w - 1)
    subject to
      margin : 1 ≤ z
      bridge : z ≤ x
      lower : 1 ≤ w

reformulation certifiedShiftedRootWithAffineBounds : shiftedRootWithAffineBounds := by dcp

example : certifiedShiftedRootWithAffineBounds.dcpForm.data.toProblem = shiftedRootWithAffineBounds :=
  certifiedShiftedRootWithAffineBounds.dcpForm.represents

def shiftedRootWithScaledBound :=
  problem (x w : ℝ)
    maximize Real.log (Real.sqrt (2 * x - 1) + w - 2)
    subject to
      lower : 1 ≤ x
      margin : 2 ≤ w

reformulation certifiedShiftedRootWithScaledBound : shiftedRootWithScaledBound := by dcp

example : certifiedShiftedRootWithScaledBound.dcpForm.data.toProblem = shiftedRootWithScaledBound :=
  certifiedShiftedRootWithScaledBound.dcpForm.represents

def shiftedRootWithAffineBridge :=
  problem (x y w : ℝ)
    maximize Real.log (Real.sqrt (y + 1 - (x + 1 / 2)) + w - 2)
    subject to
      bridge : x ≤ y
      lower : 2 ≤ w

reformulation certifiedShiftedRootWithAffineBridge : shiftedRootWithAffineBridge := by dcp

example : certifiedShiftedRootWithAffineBridge.dcpForm.data.toProblem = shiftedRootWithAffineBridge :=
  certifiedShiftedRootWithAffineBridge.dcpForm.represents

def shiftedRootWithScopedBound (i : Fin 2) :=
  problem (x y : Fin 2 → ℝ) (w : ℝ)
    maximize Real.log (Real.sqrt (x i + y i) + w - 2)
    subject to
      margin : 1 ≤ x + y
      lower : 2 ≤ w

section
variable (i : Fin 2)

reformulation certifiedShiftedRootWithScopedBound : (shiftedRootWithScopedBound i) := by dcp

example : (certifiedShiftedRootWithScopedBound.dcpForm i).data.toProblem =
    shiftedRootWithScopedBound i :=
  (certifiedShiftedRootWithScopedBound.dcpForm i).represents

end

abbrev Support (n : ℕ) := Finset (Fin n)
abbrev LowerBound (x : ℝ) : Prop := 1 ≤ x

-- The two bounds on the radicand and the offset use the summand's support.
def supportedRootUtility {n : ℕ} (s : Support n) :=
  problem (x y z w : Fin n → ℝ)
    maximize ∑ i ∈ s, Real.log (Real.sqrt (x i - y i) + w i - 1)
    subject to
      margin : ∀ i ∈ s, y i + 1 ≤ z i
      bridge : ∀ i ∈ s, z i ≤ x i
      lower : ∀ i ∈ s, LowerBound (w i)

section
variable {n : ℕ} (s : Support n)

reformulation certifiedSupportedRootUtility : (supportedRootUtility s) := by dcp

example : (certifiedSupportedRootUtility.dcpForm s).data.toProblem = supportedRootUtility s :=
  (certifiedSupportedRootUtility.dcpForm s).represents

end

-- The summation supplies the membership needed to use the bounds on y.
def supportedLogUtility {n : ℕ} (s : Finset (Fin n)) :=
  problem (x : Fin n → ℝ) (y : s → ℝ)
    maximize ∑ i ∈ s, Real.log (x i)
    subject to
      lower : ∀ i : s, 1 ≤ y i
      bridge : ∀ i : s, y i ≤ x i

section
variable {n : ℕ} (s : Finset (Fin n))

reformulation certifiedSupportedLogUtility : (supportedLogUtility s) := by dcp

example : (certifiedSupportedLogUtility.dcpForm s).data.toProblem = supportedLogUtility s :=
  (certifiedSupportedLogUtility.dcpForm s).represents

end

abbrev positiveScale (a : ℝ) : Prop := a ∈ Set.Ici 1
abbrev nonnegativeWeights {n : ℕ} (w : Fin n → ℝ) : Prop := 0 ≤ w

def scaledSquares {n : ℕ} (a : ℝ) (w : Fin n → ℝ) :=
  problem (x : Fin n → ℝ)
    minimize a * ∑ i, w i * (x i)^2

section
variable {n : ℕ} (a : ℝ) (w : Fin n → ℝ) (ha : positiveScale a) (hw : nonnegativeWeights w)

include ha hw in
reformulation certifiedScaledSquares : (scaledSquares a w) := by dcp

end

def shiftedRootWithParameter (a : ℝ) :=
  problem (w : ℝ)
    maximize Real.log (Real.sqrt a + w - 2)
    subject to
      lower : 2 ≤ w

abbrev positiveParameter (a : ℝ) : Prop := a > 0

section
variable (a : ℝ) (ha : positiveParameter a)

include ha in
reformulation certifiedShiftedRootWithParameter : (shiftedRootWithParameter a) := by dcp

example : (certifiedShiftedRootWithParameter.dcpForm a ha).data.toProblem =
    shiftedRootWithParameter a :=
  (certifiedShiftedRootWithParameter.dcpForm a ha).represents

end

section
variable (a : Fin 2 → ℝ) (i : Fin 2) (ha : ∀ j, positiveParameter (a j))

include ha in
reformulation certifiedShiftedRootWithScopedParameter : (shiftedRootWithParameter (a i)) := by dcp

example : (certifiedShiftedRootWithScopedParameter.dcpForm a i ha).data.toProblem =
    shiftedRootWithParameter (a i) :=
  (certifiedShiftedRootWithScopedParameter.dcpForm a i ha).represents

end

def sumOfRootsUtility (offset : ℝ) :=
  problem (x y : ℝ)
    maximize Real.log (Real.sqrt (y - 1) + Real.sqrt (x + offset))
    subject to
      xBound : 0 ≤ x
      yBound : 1 ≤ y

reformulation certifiedSumOfRootsUtility : (sumOfRootsUtility (1 / 2)) := by dcp

example : (certifiedSumOfRootsUtility.dcpForm).data.toProblem = sumOfRootsUtility (1 / 2) :=
  certifiedSumOfRootsUtility.dcpForm.represents

section
variable (hpi : 0 < Real.pi)

include hpi in
reformulation certifiedSumOfRootsWithPi : (sumOfRootsUtility Real.pi) := by dcp

example : (certifiedSumOfRootsWithPi.dcpForm hpi).data.toProblem = sumOfRootsUtility Real.pi :=
  (certifiedSumOfRootsWithPi.dcpForm hpi).represents

end

def squaredParameterMargin (a : ℝ) :=
  problem (w : ℝ)
    maximize Real.log (a ^ 2 + w - 2)
    subject to
      lower : 2 ≤ w

section
variable (a : ℝ) (ha : a ≠ 0 ∧ True)

include ha in
reformulation certifiedSquaredParameterMargin : (squaredParameterMargin a) := by dcp

example : (certifiedSquaredParameterMargin.dcpForm a ha).data.toProblem =
    squaredParameterMargin a :=
  (certifiedSquaredParameterMargin.dcpForm a ha).represents

end

section
variable (a : Fin 2 → ℝ) (ha : ¬ a 0 = 0)

include ha in
reformulation certifiedFixedSquaredParameterMargin : (squaredParameterMargin (a 0)) := by dcp

example : (certifiedFixedSquaredParameterMargin.dcpForm a ha).data.toProblem =
    squaredParameterMargin (a 0) :=
  (certifiedFixedSquaredParameterMargin.dcpForm a ha).represents

end

section
variable (a : Fin 2 → ℝ) (i : Fin 2) (ha : ∀ j, (![a j, 0] : Fin 2 → ℝ) 0 ≠ 0)

include ha in
reformulation certifiedLiteralSquaredParameterMargin : (squaredParameterMargin (a i)) := by dcp

example : (certifiedLiteralSquaredParameterMargin.dcpForm a i ha).data.toProblem =
    squaredParameterMargin (a i) :=
  (certifiedLiteralSquaredParameterMargin.dcpForm a i ha).represents

end

def scopedSquaredParameterMargin {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) :=
  problem (w : Fin n → ℝ)
    maximize ∑ i ∈ s, Real.log (a i ^ 2 + w i - 2)
    subject to
      lower : 2 ≤ w

abbrev scopedMember {n : ℕ} (i : Fin n) (s : Finset (Fin n)) : Prop := i ∈ s

section
variable {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n))
  (ha : ∀ i, scopedMember i s → (a i = 0 → False))

include ha in
reformulation certifiedScopedSquaredMargin : (scopedSquaredParameterMargin a s) := by dcp

example : (certifiedScopedSquaredMargin.dcpForm a s ha).data.toProblem =
    scopedSquaredParameterMargin a s :=
  (certifiedScopedSquaredMargin.dcpForm a s ha).represents

end

section
variable (n : ℕ) (s : Finset (Fin n))

abbrev secondVector : ((Fin n → ℝ) × (Fin n → ℝ)) →ᵃ[ℝ] (Fin n → ℝ) := AffineMap.snd

section
variable (ι : Type) [Fintype ι]

def rootUtility :=
  problem (x y : ι → Fin n → ℝ)
    maximize ∑ i, ∑ j, Real.sqrt (y i j)
    subject to
      bound : ∀ i j, Real.exp (x i j) ≤ y i j

reformulation certifiedRootUtility : (rootUtility n ι) := by
  dcp (domain := CertifiedDomain.affinePreimage
    (AffineMap.snd : ((ι → Fin n → ℝ) × (ι → Fin n → ℝ)) →ᵃ[ℝ] (ι → Fin n → ℝ))
    (Set.Ici 0) (convex_Ici _) (fun p h i j => ((Real.exp_pos (p.1 i j)).trans_le (h i j)).le))

end

def logUtility :=
  problem (x y : Fin n → ℝ)
    maximize ∑ i, Real.log (y i)
    subject to
      bound : ∀ i, Real.exp (x i) ≤ y i

reformulation certifiedLogUtility : (logUtility n) := by
  dcp (domain := CertifiedDomain.affinePreimage (secondVector n)
    (Set.pi Set.univ (fun _ => Set.Ioi 0)) (convex_pi (fun _ _ => convex_Ioi _))
    (fun p h i _ => (Real.exp_pos (p.1 i)).trans_le (h i)))

def supportedUtility :=
  problem (x y : Fin n → ℝ)
    maximize ∑ i ∈ s, Real.log (y i)
    subject to
      bound : ∀ i ∈ s, Real.exp (x i) ≤ y i

reformulation certifiedSupportedUtility : (supportedUtility n s) := by
  dcp (domain := CertifiedDomain.all (fun i : s =>
    CertifiedDomain.positive ((AffineMap.proj i.val).comp (secondVector n))
      (fun p h => (Real.exp_pos (p.1 i)).trans_le (h i.val i.property))))

end

def scaledLogUtility :=
  problem (x y : ℝ)
    maximize Real.log (y + 3 * x)
    subject to
      bound : Real.exp x ≤ y + 3 * x

reformulation certifiedScaledLogUtility : scaledLogUtility := by
  dcp (domain := CertifiedDomain.positive (AffineMap.snd + (3 : ℝ) • AffineMap.fst)
    (fun p h => (Real.exp_pos p.1).trans_le h))

example : certifiedScaledLogUtility.dcpForm.data.toProblem = scaledLogUtility :=
  certifiedScaledLogUtility.dcpForm.represents

-- An arbitrary convex set is usable as an exact domain, including as one
-- component of a certified intersection.
def restrictedValue (_s : Set ℝ) (f : ℝ → ℝ) (x : ℝ) := f x

def restrictedAtom (s : Set ℝ) (f : ℝ → ℝ) (hf : ConvexOn ℝ s f) :
    Atom s .convex (restrictedValue s f) := { sound := hf }

attribute [local morew_dcp] restrictedAtom

abbrev costDomain (s : Set ℝ) := s

section
variable (f : ℝ → ℝ) (s : Set ℝ) (hf : ConvexOn ℝ s f)
  (h : ∀ x : ℝ, 0 ≤ x → x ∈ s) (n : ℕ)

def restrictedCost :=
  problem (x y : ℝ)
    minimize restrictedValue s f y
    subject to
      bound : Real.exp x ≤ y

def costPreimage : CertifiedDomain (restrictedCost f s).feasible :=
  CertifiedDomain.affinePreimage AffineMap.snd s hf.1
    (fun p hp => h _ ((Real.exp_pos p.1).trans_le hp).le)

include hf in
reformulation certifiedRestrictedCost : (restrictedCost f s) := by
  dcp (domain := (costPreimage f s hf h).inter .univ)

def coordinateCost (u : Finset (Fin n)) :=
  problem (x y : Fin n → ℝ)
    minimize ∑ i ∈ u, restrictedValue s f (y i)
    subject to
      bound : ∀ i, Real.exp (x i) ≤ y i

variable (u : Finset (Fin n))

include hf in
reformulation certifiedCoordinateCost : (coordinateCost f s n u) := by
  dcp (domain := CertifiedDomain.all (fun i : u =>
    CertifiedDomain.affinePreimage ((AffineMap.proj i.val).comp (secondVector n)) s hf.1
      (fun p hp => h _ ((Real.exp_pos (p.1 i)).trans_le (hp i)).le)))

variable (d : CertifiedDomain (fun x : ℝ => 0 ≤ x)) (hd : ConvexOn ℝ d.domain f)

def scalarCost :=
  problem (x : ℝ)
    minimize restrictedValue d.domain f x
    subject to
      bound : 0 ≤ x

include hd in
reformulation manualRestrictedCost : (scalarCost f d) := by
  dcp (domain := CertifiedDomain.inter .univ d) using
    ⟨costDomain d.domain, d.domain_convex, .atom (restrictedAtom _ f hd)⟩

-- A type ascription preserves the opaque domain. The affine guard supplies
-- the other conjunct of the objective's domain.
include hd in
reformulation restrictedCostOnIntersection : (scalarCost f d) := by
  dcp (domain := (show CertifiedDomain (scalarCost f d).feasible from d)) using
    ⟨d.domain ∩ Set.Ici 0, d.domain_convex.inter (convex_Ici 0),
      .restrict (.atom (restrictedAtom _ f hd)) Set.inter_subset_left
        (d.domain_convex.inter (convex_Ici 0))⟩

end

section
variable (n : ℕ) (f : ℝ → ℝ) (s : Fin n → Set ℝ)
  (hf : ∀ i, ConvexOn ℝ (s i) f) (h : ∀ i, ∀ x : ℝ, 0 ≤ x → x ∈ s i)

def indexedCost :=
  problem (y : Fin n → ℝ)
    minimize ∑ i, restrictedValue (s i) f (y i)
    subject to
      bound : 0 ≤ y

include hf in
reformulation certifiedIndexedCost : (indexedCost n f s) := by
  dcp (domain := CertifiedDomain.all (fun i : Fin n =>
    CertifiedDomain.affinePreimage (AffineMap.proj i) (s i) (hf i).1
      (fun _ hp => h i _ (hp i))))

example : (certifiedIndexedCost.dcpForm n f s hf h).data.toProblem = indexedCost n f s :=
  (certifiedIndexedCost.dcpForm n f s hf h).represents

end

end
end MorewTest.Reformulation.TerminalDCP
