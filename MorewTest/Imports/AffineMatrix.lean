/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Affine.Matrix
import Morew.Affine.SymmMatrix

/-! Both matrix affine adapters are usable independently of conic support. -/

assert_not_imported Morew.Conic.Cone

run_cmd do
  for name in (← Lean.getEnv).header.moduleNames do
    if (`Morew.Conic).isPrefixOf name then
      Lean.throwError "matrix affine adapters imported {name}"

namespace MorewTest.Imports.AffineMatrix

open Morew

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {m n : Nat}

example (f : X →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ) (h : ∀ x, (f x).IsSymm) (x : X) :
    (f.toSymmMatrix h x).toMatrix = f x := rfl

example {f : X → Matrix (Fin n) (Fin n) ℝ}
    (a : Affine.Certified f) (h : ∀ x, (f x).IsSymm) (x : X) :
    (a.toSymmMatrix h).map x = SymmMatrix.ofMatrix (f x) (h x) :=
  (a.toSymmMatrix h).correct x

example {f : X → SymmMatrix n} (a : Affine.Certified f) (x : X) :
    a.ofSymmMatrix.map x = (f x).toMatrix := a.ofSymmMatrix.correct x

example {f : X → Matrix (Fin m) (Fin m) ℝ} {g : X → Matrix (Fin m) (Fin n) ℝ}
    {h : X → Matrix (Fin n) (Fin m) ℝ} {k : X → Matrix (Fin n) (Fin n) ℝ}
    (a : Affine.Certified f) (b : Affine.Certified g)
    (c : Affine.Certified h) (d : Affine.Certified k) (x : X) :
    (Affine.Certified.fromBlocksFin a b c d).map x =
      Matrix.fromBlocksFin (f x) (g x) (h x) (k x) :=
  (Affine.Certified.fromBlocksFin a b c d).correct x

end MorewTest.Imports.AffineMatrix
