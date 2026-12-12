/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Atom
public import Morew.DCP.Matrix
public import Morew.Fn.Matrix
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Morew.Conic.PSD.LambdaMax
import Morew.Conic.PSD.NuclearNormBounds
import Morew.Rewrite.Curvature
import Mathlib.Analysis.Normed.Module.Convex

/-! DCP certificates for extreme eigenvalues and the spectral and nuclear norms. -/

@[expose] public section

namespace Morew.DCP.Atoms

open Conic.Spectral

noncomputable section

/-- The largest eigenvalue is convex and increasing in the positive semidefinite
order on symmetric matrices of positive dimension. -/
def lambdaMax {n : Nat} (hn : 0 < n) :
    Atom {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm} .convex Fn.lambdaMax where
  sound := by
    refine ⟨convex_isSymm, ?_⟩
    intro A hA B hB a b ha hb hab
    rw [lambdaMax_le_iff _ (convex_isSymm hA hB ha hb hab) hn, add_smul,
      smul_assoc, smul_assoc, add_sub_add_comm, ← smul_sub, ← smul_sub]
    exact (((lambdaMax_le_iff A hA hn _).mp le_rfl).smul ha).add
      (((lambdaMax_le_iff B hB hn _).mp le_rfl).smul hb)
  monotonicity := {
    relation := fun A B => (B - A).PosSemidef
    sound := by
      intro A hA B hB hAB
      apply (lambdaMax_le_iff A hA hn _).mpr
      simpa only [sub_add_sub_cancel] using ((lambdaMax_le_iff B hB hn _).mp le_rfl).add hAB }

/-- The smallest eigenvalue is concave and increasing in the positive semidefinite
order on symmetric matrices of positive dimension. -/
def lambdaMin {n : Nat} (hn : 0 < n) :
    Atom {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm} .concave Fn.lambdaMin where
  sound := by
    refine ⟨convex_isSymm, ?_⟩
    intro A hA B hB a b ha hb hab
    rw [le_lambdaMin_iff _ (convex_isSymm hA hB ha hb hab) hn, add_smul,
      smul_assoc, smul_assoc, add_sub_add_comm, ← smul_sub, ← smul_sub]
    exact (((le_lambdaMin_iff A hA hn _).mp le_rfl).smul ha).add
      (((le_lambdaMin_iff B hB hn _).mp le_rfl).smul hb)
  monotonicity := {
    relation := fun A B => (B - A).PosSemidef
    sound := by
      intro A hA B hB hAB
      apply (le_lambdaMin_iff B hB hn _).mpr
      simpa only [sub_add_sub_cancel] using hAB.add ((le_lambdaMin_iff A hA hn _).mp le_rfl) }

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of a rectangular matrix is convex and nonnegative. -/
def spectralNorm {m n : Nat} :
    Atom Set.univ .convex (fun A : Matrix (Fin m) (Fin n) ℝ => ‖A‖) where
  sound := convexOn_univ_norm
  ranges := [{ target := Set.Ici 0, sound := fun A _ => norm_nonneg A }]

private theorem convexOn_normNuc {m n : Nat} :
    ConvexOn ℝ Set.univ (Fn.normNuc (m := m) (n := n)) := by
  refine Rewrite.convexOn_of_lifted_epigraph (A := SymmMatrix m × SymmMatrix n)
    (lifted := {p | (Matrix.fromBlocks p.2.1.toMatrix p.1.1 p.1.1.transpose
      p.2.2.toMatrix).PosSemidef ∧
        (p.2.1.toMatrix.trace + p.2.2.toMatrix.trace) / 2 ≤ p.1.2}) ?_ ?_
  · intro A t
    simpa only [Set.mem_univ, Set.mem_ofPred_eq, true_and, Prod.exists] using
      normNuc_le_iff_exists_posSemidef A t
  · rintro ⟨⟨A, t⟩, W, V⟩ ⟨hA, ht⟩ ⟨⟨B, u⟩, X, Y⟩ ⟨hB, hu⟩ a b ha hb _
    constructor
    · simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        SymmMatrix.toMatrix_add, SymmMatrix.toMatrix_smul, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add] using
        (hA.smul ha).add (hB.smul hb)
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        SymmMatrix.toMatrix_add, SymmMatrix.toMatrix_smul, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left ht ha, mul_le_mul_of_nonneg_left hu hb]

/-- The sum of the singular values of a rectangular matrix is convex and nonnegative. -/
def normNuc {m n : Nat} : Atom Set.univ .convex (Fn.normNuc (m := m) (n := n)) where
  sound := by exact convexOn_normNuc
  ranges := [{ target := Set.Ici 0, sound := fun A _ => Fn.normNuc_nonneg A }]

end

end Morew.DCP.Atoms
