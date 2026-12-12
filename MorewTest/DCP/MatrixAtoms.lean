/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.DCP
import MorewTest.DCP.CheckSupport
import Mathlib.Analysis.Matrix.Normed

/-! Exact matrix atom domains, dimension assumptions and source instances. -/

namespace MorewTest.DCP.MatrixAtoms

open Matrix Morew Morew.DCP MorewTest.DCP.Check

private abbrev unitMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1

-- A fixed identity supplies positive definiteness and hence semidefiniteness.
run_elab do
  for term in #[
      ← `(fun (n : ℕ) (x : Fin n → ℝ) => Fn.matFrac x 1),
      ← `(fun (n : ℕ) (x : Fin n → ℝ) => x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ x)),
      ← `(fun (n : ℕ) (x : Fin n → ℝ) => Fn.quadForm x 1),
      ← `(fun (n : ℕ) (x : Fin n → ℝ) => Fn.quadForm x (unitMatrix n)),
      ← `(fun (n : ℕ) (x : Fin n → ℝ) => x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x))] do
    assertDCP term .convex 1
  assertRejected (← `(fun x : Fin 2 → ℝ => Fn.matFrac x 0)) .convex

-- Spectral comparisons are valid on symmetric matrices with nonempty spectrum.
run_elab do
  assertDCP (← `(fun (n : ℕ) [NeZero n] (A : SymmMatrix n) =>
    Fn.lambdaMax A.toMatrix)) .convex 2
  assertDCP (← `(fun (n : ℕ) [Nonempty (Fin n)] (x : Fin n → ℝ) =>
    Fn.lambdaMin (Matrix.diagonal x))) .concave 2
  assertDCP (← `(fun A : Matrix (Fin 3) (Fin 3) ℝ =>
    Fn.lambdaMax (A + A.transpose))) .convex
  assertDCP (← `(fun (A : Matrix (Fin 2) (Fin 2) ℝ) (P : SymmMatrix 2) =>
    let L := A * P.toMatrix
    Fn.lambdaMin (-(L + L.transpose)))) .concave 1
  assertDCP (← `(fun A : SymmMatrix 2 =>
    Fn.lambdaMax (Matrix.fromBlocksFin A.toMatrix 1 1 A.toMatrix))) .convex
  assertDCP (← `(fun A : SymmMatrix 2 =>
    Fn.lambdaMax (Matrix.fromBlocksFin 1 A.toMatrix A.toMatrix 1))) .convex
  assertRejected (← `(fun A : Matrix (Fin 2) (Fin 2) ℝ =>
    Fn.lambdaMax (Matrix.fromBlocksFin 1 A A 1))) .convex
  assertRejected (← `(fun A : SymmMatrix 2 =>
    Fn.lambdaMax (Matrix.fromBlocksFin A.toMatrix 1 0 A.toMatrix))) .convex
  assertRejected (← `(fun A : SymmMatrix 0 => Fn.lambdaMax A.toMatrix)) .convex
  assertRejected (← `(fun (n : ℕ) (A : SymmMatrix n) => Fn.lambdaMin A.toMatrix)) .concave 1
  assertRejected (← `(fun A : Matrix (Fin 2) (Fin 2) ℝ => Fn.lambdaMin A)) .concave
  for term in #[← `(fun P : Matrix (Fin 2) (Fin 2) ℝ => Fn.logDet P),
      ← `(fun P : Matrix (Fin 2) (Fin 2) ℝ => Real.log P.det)] do
    assertDCPOn term (← `({P : Matrix (Fin 2) (Fin 2) ℝ | P.PosDef}))
      (← `(convex_posDef (n := 2))) .concave
    assertDCPOn term (← `({P : Matrix (Fin 2) (Fin 2) ℝ | P.PosSemidef}))
      (← `(convex_posSemidef (n := 2))) .concave false
  assertDCPOn (← `(fun P : Matrix (Fin 0) (Fin 0) ℝ => Fn.logDet P))
    (← `({P : Matrix (Fin 0) (Fin 0) ℝ | P.PosDef})) (← `(convex_posDef (n := 0))) .concave false

-- Both inputs may vary. A positive determinant alone cannot supply the PD premise.
run_elab do
  assertDCP (← `(fun (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (_ : P.PosDef)
    (x : Fin n → ℝ) => (Fn.matFrac x P) ^ 2)) .convex 3
  assertRejected (← `(fun (P : Matrix (Fin 2) (Fin 2) ℝ) (_ : 0 < P.det)
    (x : Fin 2 → ℝ) => Fn.matFrac x P)) .convex 2
  assertDCP (← `(fun (P : Matrix (Fin 2) (Fin 2) ℝ) (_ : (P⁻¹).PosSemidef)
    (x : Fin 2 → ℝ) => x ⬝ᵥ (P⁻¹ *ᵥ x))) .convex 2
  for term in #[
      ← `(fun p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ => Fn.matFrac p.1 p.2),
      ← `(fun p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ => p.1 ⬝ᵥ (p.2⁻¹ *ᵥ p.1))] do
    assertDCPOn term (← `({p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ | p.2.PosDef}))
      (← `(convex_posDef.linear_preimage (LinearMap.snd ℝ (Fin 2 → ℝ)
        (Matrix (Fin 2) (Fin 2) ℝ)))) .convex
    assertDCPOn term (← `({p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ | p.2.PosSemidef}))
      (← `(convex_posSemidef.linear_preimage (LinearMap.snd ℝ (Fin 2 → ℝ)
        (Matrix (Fin 2) (Fin 2) ℝ)))) .convex false
  assertDCPOn (← `(fun p : (Fin 0 → ℝ) × Matrix (Fin 0) (Fin 0) ℝ =>
    p.1 ⬝ᵥ (p.2⁻¹ *ᵥ p.1)))
    (← `({p : (Fin 0 → ℝ) × Matrix (Fin 0) (Fin 0) ℝ | p.2.PosDef}))
    (← `(convex_posDef.linear_preimage (LinearMap.snd ℝ (Fin 0 → ℝ)
      (Matrix (Fin 0) (Fin 0) ℝ)))) .convex

private noncomputable def shifted (A : SymmMatrix 3) := A.toMatrix + 1

-- The matrix argument must expose its affine operations.
run_elab do
  let term ← `(fun A : SymmMatrix 3 => Fn.lambdaMax (shifted A))
  assertRejected term .convex
  assertDCP (← `(fun A : SymmMatrix 3 => Fn.lambdaMax (A.toMatrix + 1))) .convex

open scoped Matrix.Norms.L2Operator in
run_elab do
  assertDCP (← `(fun A : Matrix (Fin 0) (Fin 2) ℝ => ‖A‖)) .convex
  assertDCP (← `(fun A : Matrix (Fin 2) (Fin 0) ℝ => (Fn.normNuc A) ^ 2)) .convex
  assertRejected (← `(fun A : Matrix (Fin 2) (Fin 3) ℝ =>
    letI : Norm (Matrix (Fin 2) (Fin 3) ℝ) := ⟨fun B => -(B 0 0) ^ 2⟩
    ‖A‖)) .convex

open scoped Matrix.Norms.Frobenius in
run_elab do
  assertRejected (← `(fun A : Matrix (Fin 2) (Fin 3) ℝ => ‖A‖)) .convex

end MorewTest.DCP.MatrixAtoms
