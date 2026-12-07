/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atoms
public meta import Morew.Elab.DCP.Registry

/-! Register the initial scalar DCP atoms and the two-argument extrema. -/

attribute [morew_dcp]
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
