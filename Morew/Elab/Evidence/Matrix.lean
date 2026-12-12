/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Matrix.SymmMatrix
public meta import Lean.Expr

/-! Shared structural symmetry rules and positive-definiteness bounds for real matrices. -/

public section

namespace Morew.Elab.Evidence.MatrixRules

open Lean

theorem congruence {m n : Type*} [Fintype m]
    (A : Matrix m m ℝ) (C : Matrix m n ℝ) (h : A.IsSymm) :
    (C.transpose * A * C).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    h.eq, Matrix.mul_assoc]

theorem congruenceRight {m n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (C : Matrix m n ℝ) (h : A.IsSymm) :
    (C * A * C.transpose).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    h.eq, Matrix.mul_assoc]

theorem sumSymmetricOn {ι n : Type*} (s : Finset ι)
    (f : ι → Matrix n n ℝ) (h : ∀ i ∈ s, (f i).IsSymm) :
    (∑ i ∈ s, f i).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).eq

/-- Select candidate symmetry rules by the matrix operation, before proving premises. -/
meta def structuralRules (matrix : Expr) : Array Name := Id.run do
  let head := matrix.getAppFn.constName?
  if head == some ``HAdd.hAdd then
    -- A transpose pair is symmetric even when neither summand is.
    let args := matrix.getAppArgs
    let mut rules := #[]
    if args[5]!.consumeMData.isAppOf ``Matrix.transpose then
      rules := rules.push ``Matrix.isSymm_add_transpose_self
    if args[4]!.consumeMData.isAppOf ``Matrix.transpose then
      rules := rules.push ``Matrix.isSymm_transpose_add_self
    return rules.push ``Matrix.IsSymm.add
  if head == some ``HSub.hSub then return #[``Matrix.IsSymm.sub]
  if head == some ``Neg.neg then return #[``Matrix.IsSymm.neg]
  if head == some ``HSMul.hSMul then return #[``Matrix.IsSymm.smul]
  if head == some ``HMul.hMul then return #[``congruence, ``congruenceRight]
  if head == some ``Matrix.transpose then return #[``Matrix.IsSymm.transpose]
  if head == some ``Matrix.diagonal then return #[``Matrix.isSymm_diagonal]
  if head == some ``Finset.sum then return #[``sumSymmetricOn]
  if head == some ``Matrix.fromBlocks then return #[``Matrix.IsSymm.fromBlocks]
  if head == some ``Matrix.fromBlocksFin then
    return #[``Matrix.IsSymm.fromBlocksFin]
  if head == some ``Matrix.reindex then return #[``Matrix.IsSymm.reindex]
  if head == some ``DFunLike.coe && matrix.getAppNumArgs == 6 then
    let operation := matrix.getAppArgs[4]!
    if operation.isAppOf ``Matrix.reindex then return #[``Matrix.IsSymm.reindex]
  if head == some ``Matrix.submatrix then return #[``Matrix.IsSymm.submatrix]
  if head == some ``Morew.SymmMatrix.toMatrix then
    return #[``Morew.SymmMatrix.toMatrix_isSymm]
  if head == some ``OfNat.ofNat then return #[``Matrix.isSymm_zero, ``Matrix.isSymm_one]
  if head == some ``Zero.zero then return #[``Matrix.isSymm_zero]
  return #[]

theorem posDefOfMargin {n : Nat} (P : Matrix (Fin n) (Fin n) ℝ)
    (epsilon : ℝ) (positive : 0 < epsilon) (bound : (P - epsilon • 1).PosSemidef) :
    P.PosDef := by
  have identity : (epsilon • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul positive
  simpa only [add_sub_cancel] using identity.add_posSemidef bound

end Morew.Elab.Evidence.MatrixRules
