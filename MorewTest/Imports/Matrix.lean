/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Matrix.Blocks
import Morew.Matrix.SymmMatrix
import Morew.Matrix.Triangular
import Morew.Matrix.LDL
import Morew.Matrix.Determinant
import Morew.Matrix.SingularVectors
import Morew.Matrix.Trace
import Morew.Matrix.QuadForm

/-! Neutral matrix support has no transitive dependency on modelling or cones. -/

assert_not_imported Morew.Conic.Cone
assert_not_imported Morew.Fn.Matrix

run_cmd do
  for name in (← Lean.getEnv).header.moduleNames do
    if (`Morew.Conic).isPrefixOf name || (`Morew.Fn).isPrefixOf name then
      Lean.throwError "neutral matrix support imported {name}"
