/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Atom
public import Morew.DCP.Matrix
public import Morew.Fn.Matrix
import Morew.Conic.PSD.MatrixFraction

/-! Joint convexity of the matrix fraction on the positive definite domain. -/

@[expose] public section

namespace Morew.DCP.Atoms

open Matrix

noncomputable section

variable {n : Nat}

private theorem fraction_le_iff (x : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (t : ℝ) :
    Fn.matFrac x P ≤ t ↔
      (Matrix.fromBlocks P (Matrix.of fun i (_ : Fin 1) => x i) (Matrix.of fun _ : Fin 1 => x)
        (Matrix.diagonal (fun _ : Fin 1 => t))).PosSemidef :=
  (Conic.MatrixFraction.matFrac_le_iff x P hP t).trans
    (Matrix.posSemidef_fromBlocksFin_iff _ _ _ _)

private theorem convexOn_matFrac :
    ConvexOn ℝ {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | p.2.PosDef}
      (fun p => Fn.matFrac p.1 p.2) := by
  refine ⟨convex_posDef.linear_preimage (LinearMap.snd ℝ _ _), ?_⟩
  intro p hp q hq a b ha hb hab
  have h := (((fraction_le_iff p.1 p.2 hp _).mp le_rfl).smul ha).add
    (((fraction_le_iff q.1 q.2 hq _).mp le_rfl).smul hb)
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
    ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add] at h
  have hPD := convex_posDef (x := p.2) (y := q.2) hp hq ha hb hab
  exact (fraction_le_iff _ _ hPD _).mpr h

private theorem matFrac_antitone (x : Fin n → ℝ) {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hQP : (Q - P).PosSemidef) :
    Fn.matFrac x Q ≤ Fn.matFrac x P := by
  have hpad : (Matrix.fromBlocks (Q - P) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hQP.isHermitian.fromBlocks (by simp) Matrix.isHermitian_zero) ?_
    intro z
    rw [← Sum.elim_comp_inl_inr z]
    simpa [Matrix.fromBlocks_mulVec, Function.comp_def, sumElim_dotProduct_sumElim]
      using hQP.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
  have h := hpad.add ((fraction_le_iff x P hP _).mp le_rfl)
  rw [Matrix.fromBlocks_add, sub_add_cancel, zero_add, zero_add, zero_add] at h
  exact (fraction_le_iff x Q hQ _).mpr h

/-- The matrix fraction is jointly convex, nonnegative, and decreasing in the
positive definite matrix for a fixed vector. -/
def matFrac :
    Atom {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | p.2.PosDef} .convex
      (fun p => Fn.matFrac p.1 p.2) where
  sound := by exact convexOn_matFrac
  monotonicity := {
    relation := fun p q => p.1 = q.1 ∧ (p.2 - q.2).PosSemidef
    sound := by
      intro p hp q hq h
      rw [h.1]
      exact matFrac_antitone _ hq hp h.2 }
  ranges := [{ target := Set.Ici 0, sound := fun p hp =>
    Fn.quadForm_nonneg p.1 p.2⁻¹ (Matrix.PosDef.inv hp).posSemidef }]

/-- The native inverse-matrix expression for the matrix fraction. -/
def matFracNative :
    Atom {p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ | p.2.PosDef} .convex
      (fun p => p.1 ⬝ᵥ (p.2⁻¹ *ᵥ p.1)) :=
  matFrac

end

end Morew.DCP.Atoms
