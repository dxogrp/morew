/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Atom
public import Morew.Fn.Matrix

import Morew.Conic.PSD.TriangularBlock
import Morew.Matrix.Determinant
import Morew.Rewrite.Curvature
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Concavity and monotonicity of the log-determinant on positive definite matrices. -/

@[expose] public section

namespace Morew.DCP.Atoms

noncomputable section

open Matrix

variable {n : Nat}

private theorem concaveOn_logDet (hn : 0 < n) :
    ConcaveOn ℝ {P : Matrix (Fin n) (Fin n) ℝ | P.PosDef} Fn.logDet := by
  refine Rewrite.concaveOn_of_lifted_hypograph (A := LowerTriangularEntries n × (Fin n → ℝ))
    (lifted := {p | (fromBlocksFin p.1.1 p.2.1.toMatrix p.2.1.toMatrix.transpose
      (diagonal (fun i => p.2.1.toMatrix i i))).PosSemidef ∧
        (∀ i, Real.exp (p.2.2 i) ≤ p.2.1.toMatrix i i) ∧ p.1.2 ≤ ∑ i, p.2.2 i}) ?_ ?_
  · intro X t
    simpa only [Set.mem_ofPred_eq, Prod.exists] using Conic.LogDet.hypograph_iff_exp_le X t hn
  rintro ⟨⟨X, s⟩, z, u⟩ ⟨hX, hu, hs⟩ ⟨⟨Y, t⟩, w, v⟩ ⟨hY, hv, ht⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · rw [posSemidef_fromBlocksFin_iff] at hX hY ⊢
    have h := (hX.smul ha).add (hY.smul hb)
    rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add, ← diagonal_smul,
      ← diagonal_smul, diagonal_add] at h
    simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      LowerTriangularEntries.toMatrix_add, LowerTriangularEntries.toMatrix_smul,
      transpose_add, transpose_smul, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply] using h
  · intro i
    have h := convexOn_exp.2 (Set.mem_univ (u i)) (Set.mem_univ (v i)) ha hb hab
    refine h.trans ?_
    simpa only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      LowerTriangularEntries.toMatrix_add, LowerTriangularEntries.toMatrix_smul,
      Matrix.add_apply, Matrix.smul_apply] using
      add_le_add (smul_le_smul_of_nonneg_left (hu i) ha)
        (smul_le_smul_of_nonneg_left (hv i) hb)
  · change a • s + b • t ≤ ∑ i, (a • u i + b • v i)
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
    exact add_le_add (smul_le_smul_of_nonneg_left hs ha) (smul_le_smul_of_nonneg_left ht hb)

/-- The log-determinant is concave and increasing in the positive semidefinite order. -/
def logDet (hn : 0 < n) :
    Atom {P : Matrix (Fin n) (Fin n) ℝ | P.PosDef} .concave Fn.logDet where
  sound := by exact concaveOn_logDet hn
  monotonicity := {
    relation := fun X Y => (Y - X).PosSemidef
    sound := by
      intro _ hX _ _ h
      exact Real.log_le_log (Matrix.PosDef.det_pos hX) (Matrix.PosDef.det_le_det hX h) }

/-- The native logarithm of the determinant on the same positive definite domain. -/
def logDetNative (hn : 0 < n) :
    Atom {P : Matrix (Fin n) (Fin n) ℝ | P.PosDef} .concave
      (fun P => Real.log P.det) :=
  logDet hn

end

end Morew.DCP.Atoms
