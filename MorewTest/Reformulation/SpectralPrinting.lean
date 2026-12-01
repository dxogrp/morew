/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import MorewTest.Reformulation.MatrixFraction
import MorewTest.Reformulation.Spectral

/-! Stable source spelling, scalar rows, block dimensions, and auxiliary order. -/

namespace MorewTest.Reformulation.SpectralPrinting

open Morew Morew.Conic
open MorewTest.Reformulation.Spectral MorewTest.Reformulation.MatrixFraction

/--
info: problem (A : SymmMatrix n) (t : ℝ)
  minimize t
  subject to
    bound : Fn.lambdaMax A.toMatrix ≤ t
-/
#guard_msgs in
#printp largestSource

/--
info: problem (A : SymmMatrix n) (t : ℝ)
  minimize t
  subject to
    bound_conic_1 : t • 1 - A.toMatrix ∈ PSD n
-/
#guard_msgs in
#printp largestTarget

/--
info: problem (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
  minimize t
  subject to
    bound : ‖A‖ ≤ t
-/
#guard_msgs in
#printp normSource

/--
info: problem (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
  minimize t
  subject to
    bound_conic_1 : t ∈ ℝ₊
    bound_conic_2 : (t • 1).fromBlocksFin A A.transpose (t • 1) ∈ PSD (m + n)
-/
#guard_msgs in
#printp normTarget

/--
info: problem (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) (bound_aux : SymmMatrix m × SymmMatrix n)
  minimize t
  subject to
    bound_conic_1 : bound_aux.1.fromBlocks A bound_aux.2 ∈ PSD (m + n)
    bound_conic_2 : t - (bound_aux.1.toMatrix.trace + bound_aux.2.toMatrix.trace) / 2 ∈ ℝ₊
-/
#guard_msgs in
#printp nuclearTarget

/--
info: problem (x : Fin n → ℝ) (P : SymmMatrix n) (t : ℝ) (domain_aux : ↥(SymmMatrix.submodule n))
  minimize t
  subject to
    domain_conic_1 : (P.toMatrix.fromBlocksFin 1 1 (SymmMatrix.toMatrix domain_aux)).PosSemidef
    bound : Fn.matFrac x P.toMatrix ≤ t
-/
#guard_msgs in
#printp domainIntermediate

/--
info: problem (x : Fin n → ℝ) (P : SymmMatrix n) (t : ℝ) (domain_aux : ↥(SymmMatrix.submodule n))
  minimize t
  subject to
    domain_conic_1 : P.toMatrix.fromBlocksFin 1 1 (SymmMatrix.toMatrix domain_aux) ∈ PSD (n + n)
    bound_conic_1 : P.toMatrix.fromBlocksFin (fun i x_1 => x i) (fun x_1 => x) (Matrix.diagonal fun _ => t) ∈
      PSD (n + 1)
-/
#guard_msgs in
#printp terminal

end MorewTest.Reformulation.SpectralPrinting
