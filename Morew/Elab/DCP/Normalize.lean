/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.DCP.Curvature
public meta import Morew.Elab.DCP.Evidence.Normalization

/-! Typed structural normalization for DCP expressions and atom patterns. -/

public meta section

namespace Morew.Elab.DCP.Normalize

open Lean Lean.Meta
open Morew.DCP (Curvature)

/-- Decode a curvature constructor after the caller has reduced the expression. -/
def curvature? (value : Expr) : Option Curvature := do
  if value.isConstOf ``Curvature.constant then return .constant
  if value.isConstOf ``Curvature.affine then return .affine
  if value.isConstOf ``Curvature.convex then return .convex
  if value.isConstOf ``Curvature.concave then return .concave
  none

-- Expose reducible abbreviations, retaining mathematical definitions and
-- their operation instances for matching and certificate validation.
private partial def expose (e : Expr) (point? : Option Expr) (preserveLets : Bool)
    (check : MetaM Unit) : MetaM Expr := do
  let e ← Expr.reduceStructure e preserveLets point? (unfoldProblems := point?.isSome)
    (reduceSubtypes := true) (check := check) (reduceVectors := true)
  if point?.isSome && Evidence.Comparison.isCoordinate e then
    let coordinate ← Evidence.Comparison.exposeCoordinate e
    if coordinate != e then return ← expose coordinate point? preserveLets check
  let some name := e.getAppFn.constName? | return e
  unless getReducibilityStatusCore (← getEnv) name == .reducible do return e
  if e.isAppOf ``Matrix.vecCons || e.isAppOf ``Matrix.vecEmpty ||
      (← getProjectionFnInfo? name).isSome then return e
  if ← isType e then
    unless ← isProp e do return e
  let some expanded ← delta? e | return e
  if expanded == e then return e
  expose expanded point? preserveLets check

/-- View an atom pattern without unfolding a problem container. -/
def structural (expression : Expr) (check : MetaM Unit := pure ()) : MetaM Expr :=
  expose expression none false check

/-- Reduce projections and abbreviations. Keep independent proof lets in scope. -/
def reduce (point expression : Expr) (preserveLets : Bool := true) : MetaM Expr :=
  expose expression (some point) preserveLets (Core.checkSystem "DCP normalization")

end Morew.Elab.DCP.Normalize
