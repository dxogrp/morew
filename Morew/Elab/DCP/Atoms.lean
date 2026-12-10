/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atoms
public meta import Morew.Elab.DCP.Registry

/-! Register the built-in DCP atoms. -/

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
  Morew.DCP.Atoms.huber
  Morew.DCP.Atoms.huberNonneg
  Morew.DCP.Atoms.huberNonpos
  Morew.DCP.Atoms.quadForm
  Morew.DCP.Atoms.quadFormNative
  Morew.DCP.Atoms.quadFormConcave
  Morew.DCP.Atoms.quadFormNativeConcave
  Morew.DCP.Atoms.dotProductSelf
  Morew.DCP.Atoms.norm2Sq
  Morew.DCP.Atoms.entr
  Morew.DCP.Atoms.negMulLog
  Morew.DCP.Atoms.entrNative
  Morew.DCP.Atoms.entrNegProductNative
  Morew.DCP.Atoms.relEntr
  Morew.DCP.Atoms.relEntrNative
  Morew.DCP.Atoms.klDiv
  Morew.DCP.Atoms.klDivNative
  Morew.DCP.Atoms.softplus
  Morew.DCP.Atoms.softplusNative
  Morew.DCP.Atoms.logSumExp
  Morew.DCP.Atoms.logSumExpNative
  Morew.DCP.Atoms.cosh
  Morew.DCP.Atoms.coshNonneg
  Morew.DCP.Atoms.coshNonpos
