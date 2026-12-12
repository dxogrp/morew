/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.Expansion
public meta import Morew.Elab.Expr

/-! Structural reduction and helper expansion in one DCP accounting session. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta

/-- Source reduction shared by DCP checking and its affine subproblems.
Proof-state rollback does not restore consumed expansion resources. -/
structure Reduction where
  /-- Helper-expansion limits for this analysis. -/
  config : Expansion.Config
  /-- Persistent accounting shared by all candidate attempts. -/
  session : IO.Ref Expansion.Session
  /-- Helper whose expanded body is currently being reduced. -/
  helper? : Option Expr := none

namespace Reduction

private def expansionLimitTag : Name := `morew.dcp.expansionLimit

/-- Recognize a denied helper expansion across composition alternatives. -/
def isExpansionLimit (reason : MessageData) : Bool :=
  reason.hasTag (· == expansionLimitTag)

/-- Structural reduction for atom templates and queries outside an analysis session. -/
def structural (expression : Expr) (check : MetaM Unit := pure ()) : MetaM Expr :=
  Expr.reduceStructure expression (unfoldProblems := false) (reduceSubtypes := true)
    (check := check) (reduceVectors := true)

/-- Start one reduction session for an expression. -/
def create (config : Expansion.Config) : MetaM Reduction :=
  return { config, session := ← IO.mkRef {} }

/-- Run a reduction action, preserving accounting on failure. -/
private def run (reduction : Reduction) (action : Expansion.ExpandM α) :
    MetaM (Except Expr.Error α) := do
  match ← Expansion.runWithSession action reduction.session with
  | .ok value => return .ok value
  | .error error => return .error {
      expression := error.expression
      reason := .tagged expansionLimitTag (← addMessageContext (error.toMessageData reduction.config.label)) }

private def checked (reduction : Reduction) (action : Expansion.ExpandM α) : MetaM α := do
  match ← reduction.run action with
  | .ok value => return value
  | .error error => throwError error.reason

/-- Substitute a dependent let, charging its size in an expanded helper body.
Native source lets remain available when helper expansion is disabled. -/
def substituteLet (reduction : Reduction) (type value body : Expr) : MetaM Expr := do
  if reduction.helper?.isSome then
    reduction.checked <| Expansion.chargeBeta (.lam `_dcpLet type body .default) #[value]
      reduction.config reduction.helper?
  return body.instantiate1 value

/-- Reduce source structure without unfolding named helpers. Coordinate selection and
substitution use the same accounting as helper expansion. -/
partial def reduce (reduction : Reduction) (point expression : Expr)
    (preserveLets : Bool := true) (check : MetaM Unit := pure ()) : MetaM Expr := do
  let expression ← reduction.checked <| Expansion.reduceChecked expression
    (fun expression preserve => Expr.reduceStructure expression preserve (some point)
      (reduceSubtypes := true) (check := check) (reduceVectors := true))
    reduction.config reduction.helper? (reduceSubtypes := true) (check := check)
    (reduceVectors := true)
  if !preserveLets then
    if let .letE _ type value body _ := expression then
      return ← reduction.reduce point (← reduction.substituteLet type value body) false check
  return expression

/-- Inspect the matching view without consuming the caller's helper-expansion budget. -/
def probe (reduction : Reduction) (point expression : Expr) : MetaM Expr := do
  let session ← IO.mkRef (← reduction.session.get)
  { reduction with session }.reduce point expression false
    (Core.checkSystem "DCP operand discovery")

/-- Unfold one helper head and retain attribution, including for a projected problem field. -/
def unfoldStep? (reduction : Reduction) (expression : Expr) (depth : Nat) :
    MetaM (Except Expr.Error (Option Expansion.Step)) :=
  reduction.run (Expansion.unfoldProjectedStep? reduction.config expression depth)

/-- Unfold one helper head, including a helper supplying a projected problem field. -/
def unfold? (reduction : Reduction) (expression : Expr) (depth : Nat) :
    MetaM (Except Expr.Error (Option Expr)) := do
  return (← reduction.unfoldStep? expression depth).map (·.map (·.expression))

end Reduction
end Morew.Elab.DCP
