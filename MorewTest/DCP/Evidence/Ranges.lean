/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import MorewTest.DCP.Evidence.Support
import Morew.Core

/-! Offered range evidence retains relevant indices, reduction settings, and scope. -/

namespace MorewTest.DCP.Evidence

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open Matrix

private structure Nonnegative (x : ℝ) where
  proof : 0 ≤ x

private opaque closedSignal : ℕ → ℝ := fun _ => 1

private meta def checkRangeEvidence (goal : Expr) (ranges : Evidence.RangeProvider)
    (rules : Evidence.RuleProvider := fun _ _ _ => pure none) (maxSteps : Nat := 4096) :
    MetaM Unit := do
  let before ← getMCtx
  let some proof ← Evidence.proveWithRanges? goal (ranges := ranges) (rules := rules)
      (maxSteps := maxSteps) | throwError "missing range evidence for {goal}"
  MorewTest.assertExprMVarStateUnchanged before "DCP range search"
  MorewTest.checkCompleteWithKernel proof "incomplete DCP range proof"
  unless ← isDefEq (← inferType proof) goal do throwError "range evidence proves the wrong goal"

private def comparisonRangeProblem (u : ℕ → ℝ) : Morew.Problem ℕ ℝ :=
  ⟨u, fun _ => True⟩

-- A retained comparison uses the caller's reduction settings when finding related facts.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (u : ℕ → ℝ) (i : ℕ) (t : ℝ) (_ : (comparisonRangeProblem u).objective i < t)
      (_ : PLift (0 < 2 * (comparisonRangeProblem u).objective i)) => 0 < t))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[4]! `down
    withReducible <| checkRangeEvidence goal fun _ _ use =>
      withTransparency .default (use range)

-- A quantified range uses an index from a comparison connected to the goal.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : ℕ → ℝ) (t : ℝ) (_ : ∀ i, Nonnegative (x i))
      (_i0 _i1 _i2 _i3 _i4 _i5 _i6 _i7 _i8 _i9 _i10 _i11 _i12 _i13 _i14 _i15 : ℕ)
      (j : ℕ) (_ : x j < t) => 0 < t))
  lambdaTelescope statement fun parameters goal => do
    let range ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      let proof ← mkProjection (mkApp parameters[2]! i) `proof
      mkLambdaFVars #[i] proof
    checkRangeEvidence goal (fun _ _ use => use range) (maxSteps := 512)

-- A quantified range can specialize at an index in an affine operand.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : Fin 2 → ℝ) (i : Fin 2) (_ : PLift (∀ j, 1 ≤ x j)) => 0 < x i + 1))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[2]! `down
    checkRangeEvidence goal (fun _ _ use => use range)

-- One quantified range can supply bounds at both indices in an affine goal.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : Fin 2 → ℝ) (i j : Fin 2) (_ : PLift (∀ k, 1 ≤ x k)) => 0 < x i + x j))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[3]! `down
    let calls ← IO.mkRef (0 : Nat)
    checkRangeEvidence goal fun _ _ use => do
      calls.modify (· + 1)
      use range
    unless (← calls.get) == 1 do
      throwError "the quantified range provider was not called exactly once"

-- A closed indexed function application can also anchor an offered range.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (y : ℝ) (_ : 0 ≤ y) (_ : PLift (∀ k, 1 ≤ closedSignal k)) =>
      0 < closedSignal 0 + y))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[2]! `down
    checkRangeEvidence goal (fun _ _ use => use range)

-- One anchor can ground different comparisons at the two endpoints of a range.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : ℕ → ℕ → ℝ) (i j : ℕ) (_ : 1 ≤ x j i)
      (_ : PLift (∀ k l, x k l ≤ x l k)) => 0 < x i j))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[4]! `down
    checkRangeEvidence goal (fun _ _ use => use range)

-- A range can discharge the goal without another comparison, but cannot export
-- a proof depending on a hypothesis introduced only inside its callback.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : ℝ) (_ : Nonnegative x) => 0 ≤ x))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[1]! `proof
    checkRangeEvidence goal (fun _ _ use => use range)
    let before ← getMCtx
    let leaking : Evidence.RangeProvider := fun _ _ use =>
      withLocalDeclD `unsupported goal fun hypothesis => use hypothesis
    if (← Evidence.proveWithRanges? goal (ranges := leaking)).isSome then
      throwError "range evidence escaped its local assumption"
    MorewTest.assertExprMVarStateUnchanged before "range callback scope"
    checkRangeEvidence goal fun sources prove use => do
      if let some proof ← leaking sources prove use then return some proof
      use range

-- A range can provide a checked sign for an endpoint of a grounded comparison.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (u v : ℕ → ℝ) (i : ℕ) (_ : ∀ j, Real.sqrt (v j) ≤ u j)
      (_ : PLift (1 ≤ v i)) => 0 < u i))
  let sqrtPositive ← MorewTest.Affine.elaborate (← `(
    fun (v : ℕ → ℝ) (i : ℕ) (h : 1 ≤ v i) => Real.sqrt_pos.2 (zero_lt_one.trans_le h)))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[4]! `down
    let before ← getMCtx
    if (← Evidence.proveWithRanges? goal (ranges := fun _ _ use => use range)).isSome then
      throwError "a new range triggered sign discovery for the square-root endpoint"
    MorewTest.assertExprMVarStateUnchanged before "DCP range sign search"
    let positive := sqrtPositive.beta #[parameters[1]!, parameters[2]!, range]
    checkRangeEvidence goal (fun _ _ use => use positive)

-- Supply a complete lower bound when the bridge contains an index absent from the local comparisons.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (u v : ℕ → ℝ) (j : ℕ → ℕ) (t : ℝ)
      (_ : u 0 < t) (_ : ∀ i, 0 ≤ v i) (_ : PLift (v (j 0) ≤ u 0)) => 0 < t))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[6]! `down
    let indexedBound := mkApp parameters[5]! (mkApp parameters[2]! (mkNatLit 0))
    let lowerBound ← mkAppM ``le_trans #[indexedBound, range]
    let condition ← inferType lowerBound
    let extra (target : Expr) : MetaM (Option Expr) := do
      return if ← isDefEq target condition then some lowerBound else none
    let before ← getMCtx
    if (← Evidence.proveWithRanges? goal (extra := extra)
        (ranges := fun _ _ use => use range)).isSome then
      throwError "range search used an ungrounded bound or requested a residual comparison"
    MorewTest.assertExprMVarStateUnchanged before "DCP grounded range search"
    checkEvidenceExpr goal (facts := #[lowerBound])

-- Scoped comparisons do not enumerate new indices through repeated reindexing.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x y : Fin 2 → ℝ) (f : ℝ → ℝ) (j : Fin 2 → Fin 2)
      (_ : ∀ i, f (x i) ≤ y i) (_ : ∀ i, y (j i) ≤ y i)
      (_ : PLift (0 < f (x 0))) => 0 < y 0))
  lambdaTelescope statement fun parameters goal => do
    let before ← getMCtx
    let .error .unavailable ← Evidence.proveWithBudget goal (pure true)
      | throwError "reindexing did not stop at the available indices"
    MorewTest.assertExprMVarStateUnchanged before "DCP scoped index search"
    let range ← mkProjection parameters[6]! `down
    checkRangeEvidence goal (fun _ _ use => use range)

-- A failed range search visits its provider once.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (u : ℕ → ℝ) (t : ℝ) (_ : u 0 < t) => 0 < t))
  lambdaTelescope statement fun _ goal => do
    let calls ← IO.mkRef (0 : Nat)
    let ranges : Evidence.RangeProvider := fun _ _ _ => do
      calls.modify (· + 1)
      return none
    let before ← getMCtx
    if (← Evidence.proveWithRanges? goal (ranges := ranges)).isSome then
      throwError "unsupported comparison was proved"
    unless (← calls.get) == 1 do
      throwError "range search did not visit its provider exactly once"
    MorewTest.assertExprMVarStateUnchanged before "DCP range traversal"

end MorewTest.DCP.Evidence
