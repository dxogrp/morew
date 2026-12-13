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

/-- Keep finite sums and extrema symbolic when reducing projections or
comparing reconstructed inputs with the original source. -/
def withSymbolicAggregates [Monad m] [MonadControlT MetaM m] (action : m α) : m α :=
  withCanUnfoldPred (fun cfg info => do
    if cfg.transparency == .default &&
        (info.name == ``Finset.sum || info.name == ``Finset.sup' || info.name == ``Finset.inf') then
      return false
    canUnfoldDefault cfg info) action

/-- Compare sources symbolically first. On complete terms the kernel can
also check conversions that require reduction, such as an empty sum to zero. -/
def isDefEqSource (actual expected : Expr) : MetaM Bool := do
  if ← withSymbolicAggregates (isDefEq actual expected) then return true
  if actual.hasMVar || expected.hasMVar then return false
  return Kernel.isDefEqGuarded (← getEnv) (← getLCtx) actual expected

-- Expose reducible abbreviations, retaining mathematical definitions and
-- their operation instances for matching and certificate validation.
private partial def expose (e : Expr) (point? : Option Expr) (preserveLets : Bool)
    (check : MetaM Unit) : MetaM Expr := do
  let e ← Expr.reduceStructure e preserveLets point? (unfoldProblems := point?.isSome)
    (reduceSubtypes := true) (check := check) (reduceVectors := true)
  let again := fun value => expose value point? preserveLets check
  if let .proj name i base := e.getAppFn then
    -- Expose only the base of a projection, leaving unused fields untouched.
    let value ← again base
    if value != base then return ← again (mkAppN (.proj name i value) e.getAppArgs)
    if name == ``Prod && (Evidence.Comparison.arithmeticApplication? base).isSome then
      let projection ← mkAppM (if i == 0 then ``Prod.fst else ``Prod.snd) #[base]
      let scalar ← Evidence.Comparison.exposeCoordinate projection
      if scalar != projection && scalar != e.getAppFn then
        return ← again (mkAppN scalar e.getAppArgs)
    return e
  if let some lookup := Evidence.Comparison.matrixOfLookup? e then
    if ← withoutModifyingState (isDefEq lookup e) then return ← again lookup
  if Evidence.Comparison.isCoordinate e then
    let coordinate ← Evidence.Comparison.exposeCoordinate e
    if coordinate != e then return ← again coordinate
  let some name := e.getAppFn.constName? | return e
  unless getReducibilityStatusCore (← getEnv) name == .reducible do return e
  if e.isAppOf ``Matrix.vecCons || e.isAppOf ``Matrix.vecEmpty ||
      (← getProjectionFnInfo? name).isSome then return e
  if ← isType e then
    unless ← isProp e do return e
  let some expanded ← delta? e | return e
  if expanded == e then return e
  again expanded

/-- View an atom pattern without unfolding a problem container. -/
def structural (expression : Expr) (check : MetaM Unit := pure ()) : MetaM Expr :=
  withSymbolicAggregates <| expose expression none false check

/-- Reduce projections and abbreviations. Keep independent proof lets in scope. -/
def reduce (point expression : Expr) (preserveLets : Bool := true) : MetaM Expr :=
  withSymbolicAggregates <|
    expose expression (some point) preserveLets (Core.checkSystem "DCP normalization")

end Morew.Elab.DCP.Normalize
