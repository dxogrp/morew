/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import MorewTest.DCP.Evidence.Support
import Lean.Meta.Tactic.AuxLemma

/-! Evidence caches, callback proofs, and resource failures preserve caller state. -/

namespace MorewTest.DCP.Evidence

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open Matrix

-- Failed membership search leaves its simp rules usable by later attempts.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (p : Prop) (_ : PLift ((0 : ℕ) ∈ (Set.univ : Set ℕ) → p)) => p))
  let impossible ← MorewTest.Affine.elaborate (← `((0 : ℕ) ∈ (∅ : Set ℕ)))
  let membership ← MorewTest.Affine.elaborate (← `((0 : ℕ) ∈ (Set.univ : Set ℕ)))
  lambdaTelescope statement fun parameters goal => do
    let implication ← mkProjection parameters[1]! `down
    let rules : Evidence.RuleProvider := fun target prove use => do
      unless target == goal do return none
      unless (← prove impossible).isNone do return none
      let some proof ← prove membership | return none
      use (mkApp implication proof)
    let before ← getMCtx
    let some proof ← Evidence.prove? goal (rules := rules)
      | throwError "true membership failed after false membership"
    MorewTest.assertExprMVarStateUnchanged before "DCP membership alternatives"
    MorewTest.checkCompleteWithKernel proof "incomplete membership-based evidence"
    unless ← isDefEq (← inferType proof) goal do
      throwError "membership-based evidence proves the wrong proposition"

-- Membership evidence also works when an exported pass follows an internal pass.
run_cmd Lean.Elab.Command.liftTermElabM <| withDeclNameForAuxNaming `MorewMembershipVisibility do
  let goal ← MorewTest.Affine.elaborate (← `((0 : ℕ) ∈ (Set.univ : Set ℕ)))
  withoutExporting (checkEvidenceExpr goal)
  withExporting (checkEvidenceExpr goal)

private structure Nonnegative (x : ℝ) where
  proof : 0 ≤ x

/-! Callback proofs are checked, and generated declarations obey the transaction boundary. -/

private meta def checkCallback (fail : Bool) : TermElabM Unit := do
  let expression ← MorewTest.Affine.elaborate
    (← `(fun x : ℝ => fun (_ : Nonnegative x) => 0 ≤ x))
  lambdaTelescope expression fun parameters goal => do
    let created ← IO.mkRef (#[] : Array Name)
    let callback (target : Expr) : MetaM (Option Expr) := do
      let proof ← mkProjection parameters[1]! `proof
      unless ← isDefEq (← inferType proof) target do return none
      let proof ← mkLambdaFVars parameters proof
      let name ← mkAuxLemma [] (← inferType proof) proof (cache := false)
      created.modify (·.push name)
      return some (mkAppN (mkConst name) parameters)
    let target ← if fail then mkAppM ``And #[goal, ← mkAppM ``LT.lt #[parameters[0]!,
      (← elabTerm (← `((0 : ℝ))) none)]] else pure goal
    let before ← getMCtx
    let proof? ← Evidence.prove? target #[] callback
    MorewTest.assertExprMVarStateUnchanged before "DCP evidence callback"
    unless proof?.isSome == !fail do throwError "unexpected callback evidence result"
    if let some proof := proof? then
      MorewTest.checkCompleteWithKernel proof "incomplete callback evidence"
    let names ← created.get
    unless !names.isEmpty do throwError "DCP callback was not exercised"
    for name in names do
      unless (← getEnv).contains name == !fail do
        throwError "DCP evidence retained or discarded the wrong callback declaration"

run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (f : ℝ → ℝ) (x y : Fin 2 → ℝ)
      (_ : ∀ i, f (x i) ≤ y i) (_ : Nonnegative (f (x 0))) => 0 ≤ y 0 ∧ 0 < y 0))
  lambdaTelescope statement fun parameters goals => do
    let args := goals.getAppArgs
    if (← Evidence.prove? args[0]!).isSome then
      throwError "the comparison unexpectedly succeeds without range evidence"
    for (goal, success) in #[(args[0]!, true), (args[1]!, false)] do
      let names ← IO.mkRef (#[] : Array Name)
      let ranges : Evidence.RangeProvider := fun _ _ use => do
        let proof ← mkProjection parameters[4]! `proof
        let closed ← mkLambdaFVars parameters proof
        let name ← mkAuxLemma [] (← inferType closed) closed (cache := false)
        names.modify (·.push name)
        use (mkAppN (mkConst name) parameters)
      let before ← getMCtx
      let proof? ← Evidence.proveWithRanges? goal (ranges := ranges)
      MorewTest.assertExprMVarStateUnchanged before "DCP range callback"
      unless proof?.isSome == success do throwError "unexpected range callback evidence result"
      if let some proof := proof? then
        MorewTest.checkCompleteWithKernel proof "incomplete range callback evidence"
        unless ← isDefEq (← inferType proof) goal do
          throwError "range callback evidence proves the wrong proposition"
      let created ← names.get
      unless !created.isEmpty do throwError "DCP range callback was not exercised"
      for name in created do
        unless (← getEnv).contains name == success do
          throwError "DCP evidence retained or discarded the wrong range callback declaration"

run_cmd Lean.Elab.Command.liftTermElabM do
  checkCallback false
  checkCallback true
  let hole ← mkFreshExprMVar (mkConst ``Real)
  let goal ← mkAppM ``LE.le #[← elabTerm (← `((0 : ℝ))) none, hole]
  let before ← getMCtx
  if (← Evidence.prove? goal).isSome then throwError "incomplete goal was accepted"
  MorewTest.assertExprMVarStateUnchanged before "incomplete DCP evidence"
  let goal ← elabTerm (← `((0 : ℝ) ≤ 1)) none
  let before ← getMCtx
  let names ← IO.mkRef (#[] : Array Name)
  let callback (target : Expr) : MetaM (Option Expr) := do
    let name ← mkAuxLemma [] (mkConst ``True) (mkConst ``True.intro) (cache := false)
    names.modify (·.push name)
    return some (← mkSorry target true)
  -- The invalid callback is ignored; the closed numerical goal still has a checked proof.
  let some proof ← Evidence.prove? goal #[] callback | throwError "numeric evidence failed"
  MorewTest.checkCompleteWithKernel proof "callback placeholder escaped"
  MorewTest.assertExprMVarStateUnchanged before "invalid DCP evidence callback"
  let created ← names.get
  unless !created.isEmpty do throwError "the invalid callback was not exercised"
  for name in created do
    if (← getEnv).contains name then
      throwError "invalid DCP evidence callback retained an auxiliary declaration"
  let chargeCalls ← IO.mkRef 0
  let denied : MetaM Bool := do
    chargeCalls.modify (· + 1)
    return false
  if (← Evidence.prove? goal #[] (fun _ => pure none) 0 (some denied)).isSome then
    throwError "zero evidence budget was ignored"
  unless (← chargeCalls.get) == 0 do
    throwError "exhausted local evidence budget consulted the external spender"
  let before ← getMCtx
  let providerCalls ← IO.mkRef 0
  let provider (_ : Expr) : MetaM (Option Expr) := do
    providerCalls.modify (· + 1)
    return none
  if (← Evidence.prove? goal #[] provider 4096 (some denied)).isSome then
    throwError "external evidence budget was ignored"
  unless (← chargeCalls.get) == 1 && (← providerCalls.get) == 0 do
    throwError "external evidence refusal did not stop the search"
  MorewTest.assertExprMVarStateUnchanged before "external DCP evidence budget"

-- An impossible coordinate enumeration preserves enough budget for a supplied rule.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (_ : PLift (∀ i : Fin 100, i.val ≤ 98)) => ∀ i : Fin 100, i.val ≤ 98))
  lambdaTelescope statement fun parameters goal => do
    let supplied ← mkProjection parameters[0]! `down
    let rules : Evidence.RuleProvider := fun target _ use => do
      if target == goal then use supplied else pure none
    let before ← getMCtx
    let some proof ← Evidence.prove? goal (maxSteps := 64) (rules := rules)
      | throwError "impossible enumeration exhausted the supplied rule's allowance"
    MorewTest.checkCompleteWithKernel proof "invalid finite evidence fallback"
    MorewTest.assertExprMVarStateUnchanged before "finite evidence preflight"

-- The shared-budget entry distinguishes failed proof search from resource limits.
run_cmd Lean.Elab.Command.liftTermElabM do
  let goal ← MorewTest.Affine.elaborate (← `((0 : ℝ) < 0))
  let structural ← MorewTest.Affine.elaborate (← `(fun x : ℝ => 2 < x ^ 2 + x))
  let before ← getMCtx
  let .error .steps ← Evidence.proveWithBudget goal (pure false)
    | throwError "shared evidence step refusal was not reported"
  let .error .unavailable ← Evidence.proveWithBudget goal (pure true)
    | throwError "unsupported evidence was reported as a resource failure"
  lambdaTelescope structural fun _ goal => do
    let remaining ← IO.mkRef (1 : Nat)
    let charge : MetaM Bool := do
      if (← remaining.get) == 0 then return false
      remaining.set 0
      return true
    let .error .steps ← Evidence.proveWithBudget goal charge
      | throwError "a speculative pass lost the caller's step refusal"
  let mut deep := Lean.mkConst ``True
  for _ in [:65] do
    deep ← mkArrow (mkConst ``Real) deep
  let .error .depth ← Evidence.proveWithBudget deep (pure true)
    | throwError "evidence obligation depth limit was not reported"
  let timeout (_ : Expr) : MetaM (Option Expr) := do
    Core.throwMaxHeartbeat `evidenceTest `maxHeartbeats (← readThe Core.Context).maxHeartbeats
    return none
  let .error .heartbeats ← Evidence.proveWithBudget goal (pure true) (extra := timeout)
    | throwError "local evidence heartbeat limit was not reported"
  MorewTest.assertExprMVarStateUnchanged before "detailed evidence failure"

end MorewTest.DCP.Evidence
