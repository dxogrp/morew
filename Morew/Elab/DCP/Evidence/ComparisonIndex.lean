/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.DCP.Evidence.Comparison
public meta import Morew.Elab.DCP.Evidence.Context

/-! Index typed comparison terms and select bounds connected to a DCP obligation. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Search

open Lean Lean.Meta Comparison

/-- Read the two operands of a recognized comparison. -/
def comparisonEndpoints (comparison : Expr) : Array Expr :=
  let args := comparison.getAppArgs
  #[args[args.size - 2]!, args[args.size - 1]!]

-- A named constant or a fixed application can connect two comparisons.
-- Numerals and casts of numerals must not connect unrelated bounds.
private partial def hasClosedAnchor (term : Expr) : Bool :=
  if isNumeralCast term then
    hasClosedAnchor term.appArg!
  else if let some (_, operands) := arithmeticApplication? term then
    operands.any hasClosedAnchor
  else
    term.isConst || term.isProj || (term.isApp && !term.isAppOfArity ``OfNat.ofNat 3)

/-- A comparison can supply a typed match through a local value or a
named closed term, including an application at a fixed index. -/
def hasComparisonAnchor (term : Expr) : Bool :=
  term.hasFVar || term.hasMVar || hasClosedAnchor term

/-- Keep projections and function applications intact as arithmetic terms. -/
def comparisonTerms (comparison : Expr) (seen : ExprSet := {})
    (opaqueNonlinear : Bool := false) (closedRangeAnchors : Bool := false) :
    MetaM (Array Expr) := do
  let mut pending := (comparisonEndpoints comparison).toList
  let mut visited := seen
  let mut terms := #[]
  while let value :: rest := pending do
    pending := rest
    let openTerm := value.hasFVar || value.hasMVar
    if !(openTerm || closedRangeAnchors) || visited.contains value then continue
    visited := visited.insert value
    Core.checkSystem "DCP comparison terms"
    if let some (head, operands) := arithmeticApplication? value then
      let varies := fun (operand : Expr) => operand.hasFVar || operand.hasMVar
      let keepTerm := opaqueNonlinear && match head with
        | ``HMul.hMul | ``HSMul.hSMul => operands.all varies
        | ``HDiv.hDiv => varies operands[1]!
        | _ => false
      unless keepTerm do
        pending := operands.toList ++ pending
        continue
    let term ← if opaqueNonlinear then Expr.reduceStructure value (preserveLets := true)
      else pure value
    if openTerm || hasClosedAnchor term then
      terms := terms.push term
  return terms

/-- Retain symbolic coefficients and named closed parameters when following
a comparison through the guard index or a local proof. -/
def connectedTerms (comparison : Expr) : MetaM (Array Expr) :=
  comparisonTerms comparison (opaqueNonlinear := true) (closedRangeAnchors := true)

/-- Collect typed endpoints and terms for matching scoped comparison templates. -/
def comparisonTargets (comparisons : Array Expr) (closedRangeAnchors : Bool := true) :
    MetaM (Array Expr) := do
  let mut seen : ExprSet := {}
  let mut targets := #[]
  for comparison in comparisons do
    let endpoints := (comparisonEndpoints comparison).filter fun term =>
      if closedRangeAnchors then hasComparisonAnchor term else term.hasFVar
    let terms ← comparisonTerms comparison (opaqueNonlinear := true)
      (closedRangeAnchors := closedRangeAnchors)
    for term in endpoints ++ terms do
      unless seen.contains term do
        seen := seen.insert term
        targets := targets.push term
  return targets

end Morew.Elab.DCP.Evidence.Search
