/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic

/-!
# Exported second-order reformulations

The producer retains section dimensions and coefficients, positive-margin
constraints, and generated cone-row labels for a later module.
-/

@[expose] public section

namespace MorewTest.ImportCompatibility.SecondOrder

open Morew Morew.Conic
noncomputable section

-- These fixtures preserve concrete section instances across imports.
set_option linter.concreteInstances false

class Parameter where
  size : Nat
  offset : ℝ

variable [Parameter]

def source :=
  problem (v : Fin Parameter.size → ℝ) (x y t : ℝ)
    minimize t
    subject to
      norm : ‖WithLp.toLp 2 v‖ ≤ t
      margin : 1 / 2 ≤ y
      quotient : (x - Parameter.offset) ^ 2 / y ≤ t
      remaining : |x| ≤ 5

reformulation lowered : source := by
  conic at norm
  conic at quotient

example : GlobalEquiv source lowered := lowered.equiv

def quadraticSource {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) :=
  problem (x : Fin n → ℝ) (t : ℝ)
    minimize t
    subject to
      bound : Fn.quadForm x Q ≤ t

variable {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)

include hQ in
reformulation quadraticLowered : (quadraticSource Q) := by conic

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator in
example (x : Fin n → ℝ) (t : ℝ) :
    (quadraticLowered Q).feasible (x, t) ↔
      (t, 1 / 2, CFC.sqrt Q *ᵥ x) ∈ RSOC n := Iff.rfl

end
end MorewTest.ImportCompatibility.SecondOrder
