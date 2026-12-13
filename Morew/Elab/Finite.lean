/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Finset.Defs
public meta import Lean.Meta.AppBuilder

/-! Construction of dependent functions on finite index types. -/

public meta section

namespace Morew.Elab

open Lean Lean.Meta

/-- Construct a term of `∀ i : Fin values.size, motive i` from values in index order.
Each value must have the corresponding type given by `motive`. -/
def mkFiniteFamily (motive : Expr) (values : Array Expr) : MetaM Expr := do
  let rec go (n : Nat) (motive : Expr) (offset : Nat) : MetaM Expr := do
    match n with
    | 0 =>
      withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit 0]) fun i => do
        mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[some (mkApp motive i), some i])
    | n + 1 =>
      let restMotive ← withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit n]) fun i => do
        mkLambdaFVars #[i] (mkApp motive (← mkAppM ``Fin.succ #[i]))
      let rest ← go n restMotive (offset + 1)
      mkAppOptM ``Fin.cases #[some (mkNatLit n), some motive,
        some values[offset]!, some rest]
  go values.size motive 0

/-- Expose a membership predicate or its negation without reducing the instance. -/
def exposeMembership (term : Expr) : MetaM Expr :=
  withReducible <| whnfHeadPred term fun t =>
    pure (!t.isAppOf ``Membership.mem && !t.isAppOf ``Not)

/-- Recognize a finite support, including reducible carrier aliases. The
membership instance is retained for checking the complete proposition. -/
def isFinsetMembership (term : Expr) : MetaM Bool := do
  unless term.isAppOfArity ``Membership.mem 5 do return false
  let carrier := term.getAppArgs[1]!
  if carrier.isAppOfArity ``Finset 1 then return true
  return (← withReducible (whnf carrier)).isAppOfArity ``Finset 1

/-- Use an exact local proof or decide a closed finite-set membership proposition
in the requested polarity. -/
def proveFinsetMembership? (membership : Expr) (negated : Bool := false) :
    MetaM (Option Expr) := do
  if membership.hasMVar || membership.hasLooseBVars then return none
  let membership ← exposeMembership membership
  unless ← isFinsetMembership membership do return none
  let goal := if negated then mkApp (mkConst ``Not) membership else membership
  let context ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - context.initHeartbeats
  let allowance := if context.maxHeartbeats == 0 then 100_000
    else min 100_000 ((context.maxHeartbeats - elapsed) / 8)
  if allowance == 0 then return none
  withoutModifyingState <| tryCatchRuntimeEx
    (withTheReader Core.Context (fun context => { context with maxHeartbeats := elapsed + allowance }) do
      for decl in ← getLCtx do
        if decl.isImplementationDetail || decl.type.hasMVar then continue
        let candidate ← exposeMembership decl.type
        unless candidate.isAppOfArity ``Not 1 == negated do continue
        let premise ← if negated then exposeMembership candidate.appArg! else pure candidate
        unless premise.isAppOfArity ``Membership.mem 5 do continue
        if ← isDefEq candidate goal then return some decl.toExpr
      let closed ← zetaReduce membership (beta := false)
      if closed.hasFVar || closed.hasMVar || closed.hasLooseBVars then return none
      let decision ← mkDecide goal
      unless ← isDefEq decision (mkConst ``Bool.true) do return none
      return some (← instantiateMVars (← mkDecideProof goal)))
    fun exception => do
      if exception.isMaxRecDepth then return none
      if exception.isMaxHeartbeat then
        Core.checkMaxHeartbeats "finite-set membership"
        return none
      if exception.isInterrupt then throw exception
      return none

end Morew.Elab
