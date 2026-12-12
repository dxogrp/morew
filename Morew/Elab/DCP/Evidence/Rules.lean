/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Fn.Power
public import Morew.Elab.Evidence.Matrix

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-! Elementary sign rules with fixed real operations for DCP evidence search. -/

public section

namespace Morew.Elab.DCP.Evidence

-- These specialized rules fix the real operations independently of ambient instances.
theorem nonnegNeg (a : ℝ) (h : a ≤ 0) : 0 ≤ -a := neg_nonneg.mpr h
theorem nonposNeg (a : ℝ) (h : 0 ≤ a) : -a ≤ 0 := neg_nonpos.mpr h
theorem positiveNeg (a : ℝ) (h : a < 0) : 0 < -a := neg_pos.mpr h
theorem negativeNeg (a : ℝ) (h : 0 < a) : -a < 0 := neg_neg_of_pos h
theorem nonnegAdd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  add_nonneg ha hb
theorem nonposAdd (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 :=
  add_nonpos ha hb
theorem positiveAddLeft (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b :=
  add_pos_of_pos_of_nonneg ha hb
theorem positiveAddRight (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b :=
  add_pos_of_nonneg_of_pos ha hb
theorem negativeAddLeft (a b : ℝ) (ha : a < 0) (hb : b ≤ 0) : a + b < 0 :=
  add_neg_of_neg_of_nonpos ha hb
theorem negativeAddRight (a b : ℝ) (ha : a ≤ 0) (hb : b < 0) : a + b < 0 :=
  add_neg_of_nonpos_of_neg ha hb
theorem nonnegSub (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) : 0 ≤ a - b := by
  rw [sub_eq_add_neg]
  exact add_nonneg ha (neg_nonneg.mpr hb)
theorem nonposSub (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) : a - b ≤ 0 := by
  rw [sub_eq_add_neg]
  exact add_nonpos ha (neg_nonpos.mpr hb)
theorem positiveSubLeft (a b : ℝ) (ha : 0 < a) (hb : b ≤ 0) : 0 < a - b := by
  rw [sub_eq_add_neg]
  exact add_pos_of_pos_of_nonneg ha (neg_nonneg.mpr hb)
theorem positiveSubRight (a b : ℝ) (ha : 0 ≤ a) (hb : b < 0) : 0 < a - b := by
  rw [sub_eq_add_neg]
  exact add_pos_of_nonneg_of_pos ha (neg_pos.mpr hb)
theorem negativeSubLeft (a b : ℝ) (ha : a < 0) (hb : 0 ≤ b) : a - b < 0 := by
  rw [sub_eq_add_neg]
  exact add_neg_of_neg_of_nonpos ha (neg_nonpos.mpr hb)
theorem negativeSubRight (a b : ℝ) (ha : a ≤ 0) (hb : 0 < b) : a - b < 0 := by
  rw [sub_eq_add_neg]
  exact add_neg_of_nonpos_of_neg ha (neg_neg_of_pos hb)
theorem nonnegMul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  mul_nonneg ha hb
theorem nonnegMulNegative (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b :=
  mul_nonneg_of_nonpos_of_nonpos ha hb
theorem nonposMulLeft (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg ha hb
theorem nonposMulRight (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos ha hb
theorem positiveMul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  mul_pos ha hb
theorem positiveMulNegative (a b : ℝ) (ha : a < 0) (hb : b < 0) : 0 < a * b :=
  mul_pos_of_neg_of_neg ha hb
theorem negativeMulLeft (a b : ℝ) (ha : a < 0) (hb : 0 < b) : a * b < 0 :=
  mul_neg_of_neg_of_pos ha hb
theorem negativeMulRight (a b : ℝ) (ha : 0 < a) (hb : b < 0) : a * b < 0 :=
  mul_neg_of_pos_of_neg ha hb
theorem nonnegInv (a : ℝ) (h : 0 ≤ a) : 0 ≤ a⁻¹ := inv_nonneg.mpr h
theorem nonposInv (a : ℝ) (h : a ≤ 0) : a⁻¹ ≤ 0 := inv_nonpos.mpr h
theorem positiveInv (a : ℝ) (h : 0 < a) : 0 < a⁻¹ := inv_pos.mpr h
theorem negativeInv (a : ℝ) (h : a < 0) : a⁻¹ < 0 := inv_neg''.mpr h
theorem nonnegDiv (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b :=
  div_nonneg ha hb
theorem nonnegDivNegative (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a / b :=
  div_nonneg_of_nonpos ha hb
theorem nonposDivLeft (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) : a / b ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg ha hb
theorem nonposDivRight (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) : a / b ≤ 0 :=
  div_nonpos_of_nonneg_of_nonpos ha hb
theorem positiveDiv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  div_pos ha hb
theorem positiveDivNegative (a b : ℝ) (ha : a < 0) (hb : b < 0) : 0 < a / b :=
  div_pos_of_neg_of_neg ha hb
theorem negativeDivLeft (a b : ℝ) (ha : a < 0) (hb : 0 < b) : a / b < 0 :=
  div_neg_of_neg_of_pos ha hb
theorem negativeDivRight (a b : ℝ) (ha : 0 < a) (hb : b < 0) : a / b < 0 :=
  div_neg_of_pos_of_neg ha hb
theorem weakenPositive (a : ℝ) (h : 0 < a) : 0 ≤ a := h.le
theorem weakenNegative (a : ℝ) (h : a < 0) : a ≤ 0 := h.le
theorem nonzeroPositive (a : ℝ) (h : 0 < a) : a ≠ 0 := ne_of_gt h
theorem nonzeroNegative (a : ℝ) (h : a < 0) : a ≠ 0 := ne_of_lt h
theorem nonzeroSymmetric (a : ℝ) (h : a ≠ 0) : (0 : ℝ) ≠ a := h.symm
theorem nonnegAbs (a : ℝ) : 0 ≤ |a| := abs_nonneg a
theorem positiveAbs (a : ℝ) (h : a ≠ 0) : 0 < |a| := abs_pos.mpr h
theorem nonnegPosPart (a : ℝ) : 0 ≤ a⁺ := posPart_nonneg a
theorem positivePosPart (a : ℝ) (h : 0 < a) : 0 < a⁺ := posPart_pos h
theorem nonnegMaxLeft (a b : ℝ) (h : 0 ≤ a) : 0 ≤ max a b :=
  h.trans (le_max_left a b)
theorem nonnegMaxRight (a b : ℝ) (h : 0 ≤ b) : 0 ≤ max a b :=
  h.trans (le_max_right a b)
theorem nonposMax (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : max a b ≤ 0 :=
  max_le ha hb
theorem positiveMaxLeft (a b : ℝ) (h : 0 < a) : 0 < max a b :=
  h.trans_le (le_max_left a b)
theorem positiveMaxRight (a b : ℝ) (h : 0 < b) : 0 < max a b :=
  h.trans_le (le_max_right a b)
theorem negativeMax (a b : ℝ) (ha : a < 0) (hb : b < 0) : max a b < 0 :=
  max_lt_iff.mpr ⟨ha, hb⟩
theorem nonnegMin (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ min a b :=
  le_min ha hb
theorem nonposMinLeft (a b : ℝ) (h : a ≤ 0) : min a b ≤ 0 :=
  (min_le_left a b).trans h
theorem nonposMinRight (a b : ℝ) (h : b ≤ 0) : min a b ≤ 0 :=
  (min_le_right a b).trans h
theorem positiveMin (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < min a b :=
  lt_min ha hb
theorem negativeMinLeft (a b : ℝ) (h : a < 0) : min a b < 0 :=
  (min_le_left a b).trans_lt h
theorem negativeMinRight (a b : ℝ) (h : b < 0) : min a b < 0 :=
  (min_le_right a b).trans_lt h
theorem nonnegSquare (a : ℝ) : 0 ≤ a ^ 2 := sq_nonneg a
theorem positiveSquare (a : ℝ) (h : a ≠ 0) : 0 < a ^ 2 := sq_pos_of_ne_zero h
theorem nonnegExp (a : ℝ) : 0 ≤ Real.exp a := (Real.exp_pos a).le
theorem positiveExp (a : ℝ) : 0 < Real.exp a := Real.exp_pos a
theorem nonnegSqrt (a : ℝ) : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
theorem positiveSqrt (a : ℝ) (h : 0 < a) : 0 < Real.sqrt a := Real.sqrt_pos.mpr h
theorem nonnegRpow (a p : ℝ) (h : 0 ≤ a) : 0 ≤ Real.rpow a p := Real.rpow_nonneg h p
theorem positiveRpow (a p : ℝ) (h : 0 < a) : 0 < Real.rpow a p := Real.rpow_pos_of_pos h p
theorem nonnegSum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg h
theorem nonposSum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, f i ≤ 0) : (∑ i ∈ s, f i) ≤ 0 := Finset.sum_nonpos h
theorem nonnegEmptySum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (empty : s = ∅) : 0 ≤ ∑ i ∈ s, f i := by simp [empty]
theorem nonposEmptySum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (empty : s = ∅) : (∑ i ∈ s, f i) ≤ 0 := by simp [empty]

theorem nonnegSupOfMember {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (i : ι) (hi : i ∈ s) (h : 0 ≤ f i) : 0 ≤ s.sup' hs f :=
  h.trans (Finset.le_sup' f hi)
theorem positiveSupOfMember {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (i : ι) (hi : i ∈ s) (h : 0 < f i) : 0 < s.sup' hs f :=
  h.trans_le (Finset.le_sup' f hi)
theorem nonposInfOfMember {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (i : ι) (hi : i ∈ s) (h : f i ≤ 0) : s.inf' hs f ≤ 0 :=
  (Finset.inf'_le f hi).trans h
theorem negativeInfOfMember {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (i : ι) (hi : i ∈ s) (h : f i < 0) : s.inf' hs f < 0 :=
  (Finset.inf'_le f hi).trans_lt h

theorem nonnegSup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ s.sup' hs f := by
  obtain ⟨i, hi⟩ := hs
  exact nonnegSupOfMember s ⟨i, hi⟩ f i hi (h i hi)
theorem nonposSup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (h : ∀ i ∈ s, f i ≤ 0) : s.sup' hs f ≤ 0 := Finset.sup'_le hs f h
theorem positiveSup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 < f i) : 0 < s.sup' hs f := by
  obtain ⟨i, hi⟩ := hs
  exact positiveSupOfMember s ⟨i, hi⟩ f i hi (h i hi)
theorem negativeSup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (h : ∀ i ∈ s, f i < 0) : s.sup' hs f < 0 := (Finset.sup'_lt_iff hs).mpr h
theorem nonnegInf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ s.inf' hs f := Finset.le_inf' hs f h
theorem nonposInf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (h : ∀ i ∈ s, f i ≤ 0) : s.inf' hs f ≤ 0 := by
  obtain ⟨i, hi⟩ := hs
  exact nonposInfOfMember s ⟨i, hi⟩ f i hi (h i hi)
theorem positiveInf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 < f i) : 0 < s.inf' hs f := (Finset.lt_inf'_iff hs).mpr h
theorem negativeInf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (h : ∀ i ∈ s, f i < 0) : s.inf' hs f < 0 := by
  obtain ⟨i, hi⟩ := hs
  exact negativeInfOfMember s ⟨i, hi⟩ f i hi (h i hi)

/-- A property verified on a vector's head and tail holds at every coordinate. -/
theorem vecConsProperty {α : Type*} {n : ℕ} (p : α → Prop) (a : α) (v : Fin n → α)
    (head : p a) (tail : ∀ i, p (v i)) (i : Fin (n + 1)) :
    p (Matrix.vecCons a v i) :=
  Fin.cases head (fun j => (Matrix.cons_val_succ a v j).symm ▸ tail j) i

/-- A real diagonal matrix is positive semidefinite when its entries are nonnegative. -/
theorem posSemidefDiagonal {ι : Type*} (eq : DecidableEq ι) (d : ι → ℝ)
    (h : ∀ i, 0 ≤ d i) : (@Matrix.diagonal ι ℝ eq _ d).PosSemidef :=
  @Matrix.PosSemidef.diagonal ι ℝ _ _ _ _ eq d h

/-- The zero coefficient matrix is positive semidefinite in every dimension. -/
theorem posSemidefZero {n : Nat} : (0 : Matrix (Fin n) (Fin n) ℝ).PosSemidef :=
  Matrix.PosSemidef.zero

/-- A coefficient matrix in dimension zero has no entries and is positive semidefinite. -/
theorem posSemidefEmpty (Q : Matrix (Fin 0) (Fin 0) ℝ) : Q.PosSemidef :=
  Subsingleton.elim 0 Q ▸ posSemidefZero

/-- Every real positive semidefinite matrix is symmetric. -/
theorem isSymmOfPosSemidef {n : Nat} (P : Matrix (Fin n) (Fin n) ℝ)
    (h : P.PosSemidef) : P.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp h.isHermitian

/-- The identity itself supplies a unit positive margin. -/
theorem posDefOfUnitMargin {n : Nat} (P : Matrix (Fin n) (Fin n) ℝ)
    (h : (P - 1).PosSemidef) : P.PosDef := by
  simpa only [add_sub_cancel] using Matrix.PosDef.one.add_posSemidef h

end Morew.Elab.DCP.Evidence
