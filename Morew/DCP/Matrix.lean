/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Morew.Matrix.SymmMatrix

/-! Convex domains for affine real matrix expressions. -/

public section

namespace Morew.DCP

variable {n : Nat}

/-- The symmetric real matrices form a convex set in the ambient matrix space. -/
theorem convex_isSymm : Convex ℝ {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm} :=
  fun _ hA _ hB a b _ _ _ => (Matrix.IsSymm.smul hA a).add (Matrix.IsSymm.smul hB b)

/-- The positive semidefinite cone is convex in the ambient matrix space. -/
theorem convex_posSemidef : Convex ℝ {A : Matrix (Fin n) (Fin n) ℝ | A.PosSemidef} :=
  fun _ hA _ hB _ _ ha hb _ =>
    (Matrix.PosSemidef.smul hA ha).add (Matrix.PosSemidef.smul hB hb)

/-- The positive definite real matrices form a convex set. -/
theorem convex_posDef : Convex ℝ {A : Matrix (Fin n) (Fin n) ℝ | A.PosDef} :=
  convex_iff_forall_pos.mpr fun _ hA _ hB _ _ ha hb _ =>
    (Matrix.PosDef.smul hA ha).add (Matrix.PosDef.smul hB hb)

end Morew.DCP
