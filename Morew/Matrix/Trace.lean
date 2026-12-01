/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Trace bounds for positive-semidefinite quadratic forms on orthonormal families. -/

@[expose] public section

namespace Matrix

open scoped RealInnerProductSpace

private theorem trace_outer {n : Nat} (v : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec v.ofLp v.ofLp).trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace_vecMulVec]
  change ⟪v, v⟫ = _
  exact real_inner_self_eq_norm_sq v

private theorem quadratic_outer {n : Nat} (v u : EuclideanSpace ℝ (Fin n)) :
    u.ofLp ⬝ᵥ Matrix.vecMulVec v.ofLp v.ofLp *ᵥ u.ofLp = ⟪v, u⟫ ^ 2 := by
  simp [Matrix.vecMulVec_mulVec, dotProduct_smul, EuclideanSpace.inner_eq_star_dotProduct,
    smul_eq_mul, pow_two, dotProduct_comm]

/-- A positive-semidefinite quadratic form summed over a finite orthonormal family
is bounded above by its trace. -/
theorem PosSemidef.sum_dotProduct_mulVec_le_trace {n : Nat} {ι : Type*} [Fintype ι]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef)
    (u : ι → EuclideanSpace ℝ (Fin n)) (hu : Orthonormal ℝ u) :
    (∑ i, (u i).ofLp ⬝ᵥ W *ᵥ (u i).ofLp) ≤ W.trace := by
  classical
  obtain ⟨k, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hW
  simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum, Matrix.trace_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (v j)
  change (∑ i, (u i).ofLp ⬝ᵥ Matrix.vecMulVec w.ofLp w.ofLp *ᵥ (u i).ofLp) ≤ _
  simp_rw [quadratic_outer]
  rw [show v j = w.ofLp from rfl, trace_outer]
  simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
    (hu.sum_inner_products_le (s := Finset.univ) w)

end Matrix
