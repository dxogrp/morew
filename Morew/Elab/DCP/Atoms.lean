/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atoms
public meta import Morew.Elab.DCP.Registry

/-! Register scalar DCP atoms, the two-argument extrema, and fixed linear operators. -/

attribute [morew_dcp]
  Morew.DCP.Atoms.dotProductConstLeft
  Morew.DCP.Atoms.dotProductConstRight
  Morew.DCP.Atoms.mulVecCoord
  Morew.DCP.Atoms.vecMulCoord
  Morew.DCP.Atoms.abs
  Morew.DCP.Atoms.absNonneg
  Morew.DCP.Atoms.absNonpos
  Morew.DCP.Atoms.posPart
  Morew.DCP.Atoms.maximum
  Morew.DCP.Atoms.minimum
  Morew.DCP.Atoms.square
  Morew.DCP.Atoms.squareNonneg
  Morew.DCP.Atoms.squareNonpos
  Morew.DCP.Atoms.exp
  Morew.DCP.Atoms.log
  Morew.DCP.Atoms.sqrt
