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

namespace Reduction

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
      reason := ← addMessageContext (error.toMessageData reduction.config.label) }

private def checked (reduction : Reduction) (action : Expansion.ExpandM α) : MetaM α := do
  match ← reduction.run action with
  | .ok value => return value
  | .error error => throwError error.reason

/-- Substitute a dependent let, charging its size after helper expansion has started.
Native source lets remain available when helper expansion is disabled. -/
def substituteLet (reduction : Reduction) (type value body : Expr) : MetaM Expr := do
  if (← reduction.session.get).steps > 0 then
    reduction.checked <| Expansion.chargeBeta (.lam `_dcpLet type body .default) #[value]
      reduction.config
  return body.instantiate1 value

/-- Reduce source structure without unfolding named helpers. Coordinate selection and
substitution use the same accounting as helper expansion. -/
partial def reduce (reduction : Reduction) (point expression : Expr)
    (preserveLets : Bool := true) : MetaM Expr := do
  let expression ← reduction.checked <| Expansion.reduceChecked expression
    (fun expression preserve => Expr.reduceStructure expression preserve (some point)) reduction.config
  if !preserveLets then
    if let .letE _ type value body _ := expression then
      return ← reduction.reduce point (← reduction.substituteLet type value body) false
  let arguments := expression.getAppArgs
  if expression.isAppOfArity ``Matrix.vecCons 5 then
    let some index ← getNatValue? (← whnf (← mkAppM ``Fin.val #[arguments[4]!]))
      | return expression
    if index == 0 then return ← reduction.reduce point arguments[2]! preserveLets
    let tailIndex ← mkAppM ``Fin.ofNat #[arguments[1]!, mkNatLit (index - 1)]
    return ← reduction.reduce point (mkApp arguments[3]! tailIndex) preserveLets
  return expression

/-- Unfold one helper head, including a helper supplying a projected problem field. -/
partial def unfold? (reduction : Reduction) (expression : Expr) (depth : Nat) :
    MetaM (Except Expr.Error (Option Expr)) := do
  match ← reduction.run (Expansion.unfoldHead? reduction.config expression depth) with
  | .error error => return .error error
  | .ok (some step) => return .ok (some step.expression)
  | .ok none => pure ()
  let head := expression.getAppFn
  let arguments := expression.getAppArgs
  if (head.isConstOf ``Morew.Problem.objective || head.isConstOf ``Morew.Problem.feasible) &&
      arguments.size ≥ 3 then
    return (← reduction.unfold? arguments[2]! depth).map (·.map fun problem =>
      mkAppN head (arguments.set! 2 problem))
  match expression with
  | .proj name index value =>
    return (← reduction.unfold? value depth).map (·.map (.proj name index ·))
  | .app function argument =>
    if !head.isConst then
      return (← reduction.unfold? function depth).map (·.map (mkApp · argument))
  | _ => pure ()
  return .ok none

end Reduction
end Morew.Elab.DCP
