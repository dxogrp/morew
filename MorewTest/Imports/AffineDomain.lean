/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Elab.Affine.Domain

assert_not_imported Morew.Conic.Cone
assert_not_imported Morew.Elab.Cone.Space
assert_not_imported Morew.DCP.Basic

open Morew.Elab.Cone.Space in
example (m n : ℕ) : Domain ((Fin m → ℝ) × Morew.SymmMatrix n) :=
  .prod (.pi _ .real) (.symmetricMatrix n)
