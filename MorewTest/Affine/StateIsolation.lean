/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Elab.Cone.Constraint
import Morew.Elab.Conic.Objective
meta import Morew.Elab.Expr
import MorewTest.ElabSupport
import Lean.Meta.Tactic.AuxLemma

/-!
# Affine recognition state and callback-generated proofs

Evidence callbacks can use Lean's auxiliary-theorem API. Their declarations
must remain available in successful certificates, including through nested row
and objective adapters, while failed recognition rolls them back.
-/

namespace MorewTest.Affine.StateIsolation

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab

private noncomputable def quotientHelper (c x : ℝ) : ℝ := x / c

private meta inductive EntryPoint where
  | affine
  | affineWith
  | memoized
  | row
  | objective
  deriving Repr

private meta def recognize (entry : EntryPoint) (source : Expr) (provider : Affine.EvidenceProvider) :
    MetaM (Except Morew.Elab.Expr.Error (Array Expr)) := do
  match entry with
  | .affine =>
    return (← Affine.reifyAffine source provider).map fun result =>
      #[result.map, result.pointwiseEquality]
  | .affineWith =>
    return (← Affine.reifyAffineWith source {} provider).map fun result =>
      #[result.map, result.pointwiseEquality]
  | .memoized =>
    return (← Affine.reifyAffineWith source { memoize := true } provider).map fun result =>
      #[result.map, result.pointwiseEquality]
  | .row =>
    return (← Cone.normalizeRow source provider).map fun result =>
      #[result.constraint, result.pointwiseIff]
  | .objective =>
    let real := Lean.mkConst ``Real
    let presentation : Reformulation.PresentationState := {
      sense := .maximize
      domainType := real
      valueType := mkApp (Lean.mkConst ``OrderDual [Level.zero]) real
      binders := #[{ name := `x, type := real }]
      objective := source
    }
    return (← Conic.reifyObjective presentation provider).map fun result =>
      #[result.map, result.pointwiseEquality]

private meta def withAuxEvidence (term : TSyntax `term) (cache : Bool)
    (action : Expr → Affine.EvidenceProvider → IO.Ref (Array Name) → TermElabM Unit) :
    TermElabM Unit := do
  let expression ← MorewTest.Affine.elaborate term
  lambdaBoundedTelescope expression 2 fun parameters source => do
    let generated ← IO.mkRef (#[] : Array Name)
    let provider : Morew.Elab.Affine.EvidenceProvider := {
      nonzeroEvidence? := some fun obligation => do
        let proof ← mkAppM ``And.left #[parameters[1]!]
        unless ← isDefEq (← inferType proof) obligation do return none
        -- Auxiliary declarations must be closed over the external parameters.
        let closedProof ← mkLambdaFVars parameters proof
        let name ← mkAuxLemma [] (← inferType closedProof) closedProof
          (cache := cache)
        generated.modify (·.push name)
        -- Exercise scratch metavariables inside the callback as well.
        let scratch ← mkFreshExprMVar obligation
        scratch.mvarId!.assign (mkAppN (Lean.mkConst name) parameters)
        return some (← instantiateMVars scratch)
    }
    action source provider generated

private meta def expectStateChange (before : MetavarContext) (change : MetaM Unit) : MetaM Unit :=
  withoutModifyingMCtx do
    change
    let rejected ← try
      assertExprMVarStateUnchanged before "state assertion control"
      pure false
    catch _ => pure true
    unless rejected do throwError "state assertion accepted changed caller state"

run_cmd Lean.Elab.Command.liftTermElabM do
  let missing ← mkFreshExprMVar (Lean.mkConst ``Nat)
  let assigned ← mkFreshExprMVar (Lean.mkConst ``Nat)
  assigned.mvarId!.assign (mkNatLit 7)
  let before ← getMCtx
  assertExprMVarStateUnchanged before "unchanged state control"
  expectStateChange before do discard <| mkFreshExprMVar (Lean.mkConst ``Nat)
  expectStateChange before do discard <| mkFreshLevelMVar
  expectStateChange before do assigned.mvarId!.assign (mkNatLit 8)
  expectStateChange before do missing.mvarId!.assign (mkNatLit 8)
  let rejected ← withNewMCtxDepth do
    try
      assertExprMVarStateUnchanged before "depth control"
      pure false
    catch _ => pure true
  unless rejected do throwError "state assertion accepted a changed metavariable depth"
  assertExprMVarStateUnchanged before "restored state control"

private meta def checkSuccess (entry : EntryPoint) (term : TSyntax `term)
    (cache : Bool := true) : TermElabM Unit :=
  withAuxEvidence term cache fun source provider generated => do
    let unresolved ← mkFreshExprMVar (Lean.mkConst ``Nat)
    let assigned ← mkFreshExprMVar (Lean.mkConst ``Nat)
    assigned.mvarId!.assign (mkNatLit 7)
    for _ in [:3] do
      let before ← getMCtx
      let expressions ← match ← recognize entry source provider with
        | .ok expressions => pure expressions
        | .error error => throwError
            "callback-generated evidence was rejected by {repr entry}: {error.reason}"
      assertExprMVarStateUnchanged before "affine recognition"
      for expression in expressions do
        checkCompleteWithKernel expression "recognition returned an incomplete certificate"
      let names ← generated.get
      for name in names do
        unless (← getEnv).contains name do
          throwError "successful recognition discarded auxiliary theorem {name}"
    if ← unresolved.mvarId!.isAssigned then
      throwError "recognition assigned a caller metavariable"
    unless (← instantiateMVars assigned) == mkNatLit 7 do
      throwError "recognition discarded a caller metavariable assignment"
    let names ← generated.get
    unless names.size == 3 do
      throwError "test did not invoke evidence callback on every recognition"
    if !cache && names.toList.eraseDups.length != 3 then
      throwError "uncached auxiliary declarations reused a generated name"

private meta def checkFailure (entry : EntryPoint) (term : TSyntax `term)
    (cache : Bool := true) : TermElabM Unit :=
  withAuxEvidence term cache fun source provider generated => do
    let unresolved ← mkFreshExprMVar (Lean.mkConst ``Nat)
    let assigned ← mkFreshExprMVar (Lean.mkConst ``Nat)
    assigned.mvarId!.assign (mkNatLit 7)
    -- A second attempt also checks that the auxiliary-lemma cache rolled back.
    for _ in [:2] do
      let before ← getMCtx
      let .error error ← recognize entry source provider
        | throwError "nonlinear expression was accepted"
      assertExprMVarStateUnchanged before "affine recognition"
      unless (← error.reason.toString).contains "both factors of multiplication" do
        throwError "recognition failed before reaching the nonlinear operand: {error.reason}"
      for name in (← generated.get) do
        if (← getEnv).contains name then
          throwError "failed recognition retained auxiliary theorem {name}"
    if ← unresolved.mvarId!.isAssigned then
      throwError "failed recognition assigned a caller metavariable"
    unless (← instantiateMVars assigned) == mkNatLit 7 do
      throwError "failed recognition discarded a caller assignment"
    unless (← generated.get).size == 2 do
      throwError "failure did not occur after auxiliary theorem creation"

run_cmd Lean.Elab.Command.liftTermElabM do
  let nonlinear ← `(fun c : ℝ => fun (_ : c ≠ 0 ∧ True) =>
    fun x : ℝ => x / c + x * x)
  let nonlinearRow ← `(fun c : ℝ => fun (_ : c ≠ 0 ∧ True) =>
    fun x : ℝ => x / c ≤ x * x)
  -- Start with failures so no cached successful proof predates these calls.
  checkFailure .affine nonlinear
  checkFailure .affineWith nonlinear
  checkFailure .row nonlinearRow
  checkFailure .objective nonlinear
  let affine ← `(fun c : ℝ => fun (_ : c ≠ 0 ∧ True) => fun x : ℝ => x / c)
  let row ← `(fun c : ℝ => fun (_ : c ≠ 0 ∧ True) => fun x : ℝ => x / c ≤ 1)
  checkSuccess .affine affine
  checkSuccess .affineWith affine false
  -- Fresh declarations exercise each outer adapter's retention of nested
  -- recognizer environment changes.
  checkSuccess .row row false
  checkSuccess .objective affine false
  checkSuccess .affine affine false

-- A repeated quotient uses the callback once per recognition. A local proof
-- inside a let must stay in that scope even when the operand is repeated.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkFailure .memoized (← `(fun c : ℝ => fun (_ : c ≠ 0 ∧ True) =>
    fun x : ℝ => x / c + x / c + x * x)) false
  checkSuccess .memoized (← `(fun c : ℝ => fun (_ : c ≠ 0 ∧ True) =>
    fun x : ℝ => x / c + x / c)) false
  checkSuccess .memoized (← `(fun c : ℝ => fun h : c ≠ 0 ∧ True =>
    fun x : ℝ => (let _proof : c ≠ 0 := h.1; x / c) + x / c)) false

/-! Helper fallback preserves the same transaction boundary as direct recognition. -/

run_cmd Lean.Elab.Command.liftTermElabM do
  let affine ← `(fun c : ℝ => fun (_ : c ≠ 0 ∧ True) =>
    fun x : ℝ => quotientHelper c x)
  let row ← `(fun c : ℝ => fun (_ : c ≠ 0 ∧ True) =>
    fun x : ℝ => quotientHelper c x ≤ 1)
  let nonlinear ← `(fun c : ℝ => fun (_ : c ≠ 0 ∧ True) =>
    fun x : ℝ => quotientHelper c x + x * x)
  checkFailure .affine nonlinear false
  checkFailure .objective nonlinear false
  checkSuccess .affine affine false
  checkSuccess .row row false
  checkSuccess .objective affine false

end MorewTest.Affine.StateIsolation
