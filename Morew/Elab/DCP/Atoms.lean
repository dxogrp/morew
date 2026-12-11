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
  Morew.DCP.Atoms.norm1
  Morew.DCP.Atoms.norm2
  Morew.DCP.Atoms.normInf
  Morew.DCP.Atoms.piNorm
  Morew.DCP.Atoms.euclideanNorm
  Morew.DCP.Atoms.withLpNormOne
  Morew.DCP.Atoms.withLpNormTwo
  Morew.DCP.Atoms.withLpNormTop
  Morew.DCP.Atoms.withLpNorm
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
  Morew.DCP.Atoms.rpowNegative
  Morew.DCP.Atoms.rpowNegativeNotation
  Morew.DCP.Atoms.rpowFractional
  Morew.DCP.Atoms.rpowFractionalNotation
  Morew.DCP.Atoms.rpowAboveOne
  Morew.DCP.Atoms.rpowAboveOneNotation
  Morew.DCP.Atoms.rpowZero
  Morew.DCP.Atoms.rpowZeroNotation
  Morew.DCP.Atoms.rpowOne
  Morew.DCP.Atoms.rpowOneNotation
  Morew.DCP.Atoms.invPos
  Morew.DCP.Atoms.invNeg
  Morew.DCP.Atoms.oneDivPos
  Morew.DCP.Atoms.oneDivNeg
  Morew.DCP.Atoms.squareDiv
  Morew.DCP.Atoms.squareDivNonneg
  Morew.DCP.Atoms.squareDivNonpos
  Morew.DCP.Atoms.sumSquaresDiv
  Morew.DCP.Atoms.norm2SqDiv
  Morew.DCP.Atoms.dotProductSelfDiv
  Morew.DCP.Atoms.euclideanNormSqDiv
  Morew.DCP.Atoms.weightedGeoMean
  Morew.DCP.Atoms.weightedGeoMeanNotation
  Morew.DCP.Atoms.weightedGeoMeanLeftNotation
  Morew.DCP.Atoms.weightedGeoMeanRightNotation
  Morew.DCP.Atoms.geoMean
  Morew.DCP.Atoms.invProd
  Morew.DCP.Atoms.sumLargest
  Morew.DCP.Atoms.sumLargestZero
  Morew.DCP.Atoms.sumLargestEmpty
  Morew.DCP.Atoms.sumLargestFull
  Morew.DCP.Atoms.cvar
  Morew.DCP.Atoms.cvarZero
  Morew.DCP.Atoms.cvarSingleton
