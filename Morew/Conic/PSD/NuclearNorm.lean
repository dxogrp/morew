/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Conic.PSD
public import Morew.Conic.PSD.NuclearNormBounds

/-! # Semidefinite cone representation of the nuclear norm -/

public section

namespace Morew.Conic.Spectral

/-- The nuclear-norm epigraph uses two auxiliary symmetric matrices and a half-trace bound. -/
theorem normNuc_le_iff {m n : Nat} (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) :
    Fn.normNuc A ≤ t ↔ ∃ W : SymmMatrix m, ∃ V : SymmMatrix n,
      SymmMatrix.fromBlocks W A V ∈ PSD (m + n) ∧
        (W.toMatrix.trace + V.toMatrix.trace) / 2 ≤ t := by
  simpa only [Cone.mem_psd, SymmMatrix.toMatrix_fromBlocks,
    Matrix.posSemidef_fromBlocksFin_iff] using normNuc_le_iff_exists_posSemidef A t

end Morew.Conic.Spectral
