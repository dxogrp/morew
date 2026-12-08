/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import MorewTest.Affine.Support
import MorewTest.Affine.HelperFixtures
meta import Morew.Elab.Expr

/-!
# Deterministic helper expansion limits

Expansion budgets constrain helper unfolding, while native affine expressions
remain certifiable even when unfolding is disabled.
-/

namespace MorewTest.Affine.HelperLimits

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.Affine MorewTest.Affine HelperFixtures

private noncomputable def duplicate (x : ℝ) : ℝ := x + x + x + x

private noncomputable def duplicateLet (x : ℝ) : ℝ :=
  let y := x + x + x + x + x + x + x + x
  y + y + y + y

private def applyHelper (f : ℝ → ℝ) (x : ℝ) : ℝ := f x
private def emptyCoordinate (i : Empty) (x : ℕ → ℝ) : ℝ :=
  letI : Finite ℕ := Empty.elim i
  x 0

private noncomputable def projectedDuplicate : (ℝ → ℝ) × ℝ :=
  ((fun y => y + y + y + y), 0)

private noncomputable def projectedLetDuplicate : (ℝ → ℝ) × ℝ :=
  let f := fun y => y + y + y + y
  (f, 0)

private noncomputable def projectedApply : ((ℝ → ℝ) → ℝ → ℝ) × ℝ :=
  ((fun f y => f y), 0)

private noncomputable def projectedPartialAdd (x : ℝ) : (ℝ → ℝ) × ℝ :=
  (HAdd.hAdd (shift x), 0)

private noncomputable def ignoredThroughHelper (x : ℝ) : ℝ := ignored x

private noncomputable def problemDuplicate (f : Fin 2 → ℝ) :
    Morew.Problem (Fin 2) ℝ :=
  ⟨f + f + f + f, fun _ => True⟩

private noncomputable def projectedProblemDuplicate (f : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (problemDuplicate f).objective

private noncomputable def pairedProblemDuplicate (f : Fin 2 → ℝ) :
    Morew.Problem (Fin 2) ℝ × Unit :=
  (problemDuplicate f, ())

private noncomputable def projectedPairedProblemDuplicate (f : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (pairedProblemDuplicate f).1.objective

private noncomputable def problemWithOtherHelpers (f : Fin 2 → ℝ) :
    Morew.Problem (Fin 2) ℝ :=
  ⟨f, fun i => nestedCost 2 1 (f i) ≤ 0⟩

private noncomputable def projectedProblemObjective (f : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (problemWithOtherHelpers f).objective

private noncomputable def problemWithSelectedHelper (f : Fin 2 → ℝ) :
    Morew.Problem (Fin 2) ℝ :=
  ⟨fun i => cost 2 1 (f i), fun _ => True⟩

private noncomputable def projectedProblemHelper (f : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (problemWithSelectedHelper f).objective

private noncomputable def letProjectedProblemHelper (f : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let problem := problemWithSelectedHelper f
  problem.objective

private noncomputable def problemReturningProblem (f : Fin 2 → ℝ) :
    Morew.Problem Unit (Morew.Problem (Fin 2) ℝ) :=
  ⟨fun _ => problemDuplicate f, fun _ => True⟩

private noncomputable def projectedNestedProblemDuplicate (f : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ((problemReturningProblem f).objective ()).objective

private meta def assertLimit (term : TSyntax `term) (kind : String)
    (parameterCount : Nat := 0) : TermElabM Unit := do
  let expression ← elaborate term
  lambdaBoundedTelescope expression parameterCount fun _ source => do
    match ← reifyAffine source with
    | .ok _ => throwError "helper expansion exceeded its {kind} budget"
    | .error error =>
      let message := (← error.reason.toString).toLower
      unless message.contains "limit" && message.contains kind do
        throwError "expected an expansion-{kind} limit diagnostic, got: {message}"

/-! Direct recognition uses the caller's reduction and finite-instance policies. -/

run_cmd Lean.Elab.Command.liftTermElabM do
  let policy : ReductionPolicy := {
    reduce := fun _ expression preserveLets => do
      if expression.getAppFn.isLambda then throwError "source beta reduction disabled"
      Morew.Elab.Expr.reduceStructure expression preserveLets
  }
  let identity ← elaborate (← `(fun x : ℝ => x))
  match ← reifyAffineWith identity policy with
  | .ok result => checkResult identity result
  | .error error => throwError "opening the decision binder used source reduction: {error.reason}"
  let inner ← elaborate (← `(fun y : ℝ => y + y))
  let source ← withLocalDeclD `x (mkConst ``Real) fun x =>
    mkLambdaFVars #[x] (mkApp inner x)
  if (← reifyAffineWith source policy).isOk then
    throwError "opening the decision binder also reduced an inner source application"

run_cmd Lean.Elab.Command.liftTermElabM do
  let source ← elaborate (← `(fun x : ℝ => x + cost 2 1 x))
  if (← reifyAffineWith source {}).isOk then
    throwError "direct recognition expanded a helper without a caller reduction"
  let visited ← IO.mkRef false
  let policy : ReductionPolicy := {
    reduce := fun point expression preserveLets => do
      let expression ← Morew.Elab.Expr.reduceStructure expression preserveLets
      if expression.isAppOfArity ``cost 3 then
        unless ← Morew.Elab.Expr.depends point expression do
          throwError "the reduction policy received the wrong decision point"
        visited.set true
        let some expanded ← unfoldDefinition? expression
          | throwError "the helper did not unfold"
        return ← Morew.Elab.Expr.reduceStructure expanded preserveLets
      return expression
  }
  match ← reifyAffineWith source policy with
  | .ok result => checkResult source result
  | .error error => throwError "caller-controlled reduction failed: {error.reason}"
  unless ← visited.get do
    throwError "recognition bypassed the caller's nested source reduction"
  let blocked : ReductionPolicy := { policy with
    reduce := fun point expression preserveLets => do
      let expression ← Morew.Elab.Expr.reduceStructure expression preserveLets
      if expression.isAppOfArity ``cost 3 then
        throwError "caller reduction stopped"
      policy.reduce point expression preserveLets
  }
  if (← reifyAffineWith source blocked).isOk then
    throwError "recognition recovered from the caller's reduction failure"

run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← elaborate (← `(fun c : ℝ => fun (hc : 0 < c) => fun x : ℝ =>
    let y := x + 1
    let _h : c ≠ 0 := ne_of_gt hc
    y / c))
  lambdaBoundedTelescope expression 2 fun _ source => do
    let substituted ← IO.mkRef false
    let policy : ReductionPolicy := {
      substituteLet := fun point _ value body => do
        unless ← Morew.Elab.Expr.depends point value do
          throwError "recognition substituted an independent let through the dependent-let policy"
        substituted.set true
        pure (body.instantiate1 value)
    }
    match ← reifyAffineWith source policy with
    | .ok result => checkResult source result
    | .error error => throwError "caller-controlled let substitution failed: {error.reason}"
    unless ← substituted.get do
      throwError "recognition bypassed the caller's dependent-let substitution"
    let blocked : ReductionPolicy := { policy with
      substituteLet := fun _ _ _ _ => throwError "caller substitution stopped"
    }
    if (← reifyAffineWith source blocked).isOk then
      throwError "recognition bypassed the caller's dependent-let rejection"

run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← elaborate (← `(fun (ι : Type) (h : Finite ι ∧ True) (i : ι) =>
    fun x : ι → ℝ =>
      let _finiteEvidence : Finite ι := h.1
      x i + 1))
  lambdaBoundedTelescope expression 3 fun parameters source => do
    let empty : ReductionPolicy := { finiteInstances := fun _ => pure #[] }
    if (← reifyAffineWith source empty).isOk then
      throwError "recognition discovered finite instances outside the supplied policy"
    let supplied : ReductionPolicy := {
      finiteInstances := fun _ => return #[← mkAppM ``And.left #[parameters[1]!]]
    }
    match ← reifyAffineWith source supplied with
    | .ok result => checkResult source result
    | .error error => throwError "supplied finite instance was rejected: {error.reason}"

run_cmd Lean.Elab.Command.liftTermElabM do
  let source ← elaborate (← `(fun x : ℝ => x + 1))
  let changedSource : ReductionPolicy := {
    reduce := fun point _ _ => pure point
  }
  if (← reifyAffineWith source changedSource).isOk then
    throwError "recognition certified a reduction that changed the original function"
  let helper ← elaborate (← `(fun x : ℝ => cost 2 1 x))
  let changedHelper : ReductionPolicy := {
    unfold? := some (fun point _ _ => pure (some point)) }
  if (← reifyAffineWith helper changedHelper).isOk then
    throwError "recognition certified helper expansion that changed the original function"

run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← elaborate (← `(fun (ι : Type) (h : Finite ι ∧ True) (i : ι) =>
    fun x : ι → ℝ => dotProduct ![(1 : ℝ), 2] ![finiteCoordinate h i x, 0]))
  lambdaBoundedTelescope expression 3 fun _ source => do
    let policy : ReductionPolicy := {
      finiteInstances := Morew.Elab.Expr.sourceFiniteInstancesSyntax
      unfold? := some (fun _ expression _ => unfoldDefinition? expression)
      prepare? := some (fun _ expression _ => Expansion.expand expression
        (fun expression preserve => Morew.Elab.Expr.reduceStructure expression preserve)) }
    match ← reifyAffineWith source policy with
    | .ok result => checkResult source result
    | .error error => throwError "helper-local finite evidence was rejected: {error.reason}"
    if (← reifyAffineWith source { policy with finiteInstances := fun _ => pure #[] }).isOk then
      throwError "helper expansion bypassed the supplied finite-instance policy"
  let source ← elaborate (← `(fun x : ℕ → ℝ => fun i : Empty => emptyCoordinate i x))
  let policy : ReductionPolicy := {
    finiteInstances := Morew.Elab.Expr.sourceFiniteInstancesSyntax
    unfold? := some (fun _ expression _ => unfoldDefinition? expression)
    prepare? := some (fun _ expression _ => Expansion.expand expression
      (fun expression preserve => Morew.Elab.Expr.reduceStructure expression preserve)) }
  if (← reifyAffineWith source policy).isOk then
    throwError "helper-local finite evidence escaped its coordinate binder"

-- A preparation request does not stop the probe's remaining diagnostic work.
run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← elaborate (← `(fun (ι : Type) (i : ι) (x : ι → ℝ) => shift (x i)))
  lambdaBoundedTelescope expression 2 fun parameters source => do
    let events ← IO.mkRef (#[] : Array Name)
    let scratch ← IO.mkRef (none : Option MVarId)
    let restored ← IO.mkRef false
    let unfolds ← IO.mkRef 0
    let policy : ReductionPolicy := {
      finiteInstances := Morew.Elab.Expr.sourceFiniteInstancesSyntax
      reduce := fun point expression preserve => do
        if expression.isAppOfArity ``shift 1 then
          events.modify (·.push `helper)
          scratch.set (some (← mkFreshExprMVar (mkConst ``Nat)).mvarId!)
        if expression == mkApp point parameters[1]! then
          events.modify (·.push `operand)
        Morew.Elab.Expr.reduceStructure expression preserve
      unfold? := some fun _ _ _ => do
        unfolds.modify (· + 1)
        return none
      prepare? := some fun _ expression _ => do
        events.modify (·.push `prepare)
        if let some id ← scratch.get then
          restored.set (!(← getMCtx).decls.contains id)
        return expression }
    let before ← getMCtx
    if (← reifyAffineWith source policy).isOk then
      throwError "preparation without finite evidence accepted an unsupported domain"
    MorewTest.assertExprMVarStateUnchanged before "affine preparation probe"
    unless (← events.get) == #[`helper, `operand, `prepare] do
      throwError "preparation skipped or reordered the probe's diagnostic operand"
    unless (← restored.get) && (← unfolds.get) == 0 do
      throwError "preparation retained probe metavariables or unfolded during probing"

-- Diagnostic-only traversal cannot request preparation or replace its original error.
run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← elaborate (←
    `(fun (ι : Type) (i : ι) (x : ι → ℝ) => Real.exp (shift (x i))))
  lambdaBoundedTelescope expression 2 fun parameters source => do
    let operand ← IO.mkRef (none : Option Expr)
    let preparations ← IO.mkRef 0
    let unfolds ← IO.mkRef 0
    let policy : ReductionPolicy := {
      finiteInstances := Morew.Elab.Expr.sourceFiniteInstancesSyntax
      reduce := fun point expression preserve => do
        if expression == mkApp point parameters[1]! then operand.set (some expression)
        Morew.Elab.Expr.reduceStructure expression preserve
      unfold? := some fun _ _ _ => do
        unfolds.modify (· + 1)
        return none
      prepare? := some fun _ expression _ => do
        preparations.modify (· + 1)
        return expression }
    let .error error ← reifyAffineWith source policy
      | throwError "diagnostic-only traversal accepted a nonlinear expression"
    let some operand ← operand.get | throwError "diagnostic operand was not visited"
    unless error.expression == operand do
      throwError "preparation replaced the diagnostic operand's error"
    unless (← preparations.get) == 0 && (← unfolds.get) == 0 do
      throwError "diagnostic-only traversal requested preparation or unfolding"

-- A successful probe still prepares an unsupported input domain without a request.
run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← elaborate (←
    `(fun (ι : Type) (_h : Finite ι ∧ True) (_x : ι → ℝ) => (0 : ℝ)))
  lambdaBoundedTelescope expression 2 fun parameters source => do
    let preparations ← IO.mkRef 0
    let unfolds ← IO.mkRef 0
    let policy : ReductionPolicy := {
      finiteInstances := Morew.Elab.Expr.sourceFiniteInstancesSyntax
      unfold? := some fun _ _ _ => do
        unfolds.modify (· + 1)
        return none
      prepare? := some fun _ expression _ => do
        preparations.modify (· + 1)
        let evidence ← mkAppM ``And.left #[parameters[1]!]
        return .letE `_finiteEvidence (← inferType evidence) evidence expression true }
    match ← reifyAffineWith source policy with
    | .ok result => checkResult source result
    | .error error => throwError "successful probe did not prepare its domain: {error.reason}"
    unless (← preparations.get) == 1 && (← unfolds.get) == 0 do
      throwError "successful probe skipped preparation or unfolded a helper"

set_option morew.affine.maxExpansionDepth 0 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => 2 * x + 1))
  assertUnsupported (← `(fun x : ℝ => cost 2 1 x))
  assertUnsupported (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignored x))) 1

set_option morew.affine.maxExpansionDepth 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => cost 2 1 x))
  assertLimit (← `(fun x : ℝ => nestedCost 2 1 x)) "depth"
  assertLimit (← `(fun x : ℝ => shift (shift x))) "depth"

set_option morew.affine.maxExpansionDepth 3 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => nestedCost 2 1 x))
  assertAffine (← `(fun x : ℝ => shift (shift x)))

set_option morew.affine.maxExpansionSteps 0 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => 2 * x + 1))
  assertUnsupported (← `(fun x : ℝ => cost 2 1 x))
  assertUnsupported (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignored x))) 1

set_option morew.affine.maxExpansionSteps 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => cost 2 1 x))
  assertLimit (← `(fun x : ℝ => cost 2 1 x + cost 3 1 x)) "step"

set_option morew.affine.maxExpansionSteps 2 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => cost 2 1 x + cost 3 1 x))

set_option morew.affine.maxExpansionNodes 0 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => 2 * x + 1))
  assertUnsupported (← `(fun x : ℝ => cost 2 1 x))
  assertUnsupported (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignored x))) 1

set_option morew.affine.maxExpansionNodes 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertLimit (← `(fun x : ℝ => cost 2 1 x)) "node"

set_option morew.affine.maxExpansionNodes 1000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => nestedCost 2 1 x))

/-! The input fits the limit, but substituting its argument four times does not.
The smaller budget must reject before constructing that larger expression. -/

set_option morew.affine.maxExpansionNodes 200 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let term ← `(fun x : ℝ => duplicate (x + x + x + x + x + x + x + x))
  unless (← elaborate term).sizeWithoutSharing < 200 do
    throwError "duplication regression no longer starts below the node limit"
  assertLimit term "node"

set_option morew.affine.maxExpansionNodes 1000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let term ← `(fun x : ℝ => duplicate (x + x + x + x + x + x + x + x))
  let source ← elaborate term
  let prepared ← Expansion.prepare source fun expression preserve =>
    Morew.Elab.Expr.reduceStructure expression preserve
  unless prepared.expression.sizeWithoutSharing > 200 do
    throwError "duplication regression no longer expands beyond the smaller limit"
  assertAffine term

/-! Reusing a helper-local let must charge each substituted occurrence too. -/

set_option morew.affine.maxExpansionNodes 200 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertLimit (← `(fun x : ℝ => duplicateLet x)) "node"

set_option morew.affine.maxExpansionNodes 1000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => duplicateLet x))

/-! A helper may expose a second beta reduction that duplicates the argument. -/

set_option morew.affine.maxExpansionNodes 200 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let term ← `(fun x : ℝ =>
    applyHelper (fun y => y + y + y + y) (x + x + x + x + x + x + x + x))
  unless (← elaborate term).sizeWithoutSharing < 200 do
    throwError "higher-order duplication regression no longer starts below the node limit"
  assertLimit term "node"

set_option morew.affine.maxExpansionNodes 1000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ =>
    applyHelper (fun y => y + y + y + y) (x + x + x + x + x + x + x + x)))

-- Unfolding one operand leaves native substitutions in the other operand uncharged.
set_option morew.affine.maxExpansionNodes 100 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => shift x +
    (fun y : ℝ => y + y + y + y + y + y + y + y) (x + x + x + x)))
  assertAffine (← `(fun x : ℝ =>
    (fun y : ℝ => y + y + y + y + y + y + y + y) (x + x + x + x) + shift x))

/-! Expanding a projected function must charge the beta reduction exposed when
the projection and application are rebuilt, including successive applications. -/

set_option morew.affine.maxExpansionNodes 200 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let term ← `(fun x : ℝ =>
    projectedDuplicate.1 (x + x + x + x + x + x + x + x))
  unless (← elaborate term).sizeWithoutSharing < 200 do
    throwError "projected duplication regression no longer starts below the node limit"
  assertLimit term "node"
  assertLimit (← `(fun x : ℝ =>
    projectedLetDuplicate.1 (x + x + x + x + x + x + x + x))) "node"
  assertLimit (← `(fun x : ℝ =>
    projectedApply.1 duplicate (x + x + x + x + x + x + x + x))) "node"

set_option morew.affine.maxExpansionNodes 1000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ =>
    projectedDuplicate.1 (x + x + x + x + x + x + x + x)))
  assertAffine (← `(fun x : ℝ =>
    projectedLetDuplicate.1 (x + x + x + x + x + x + x + x)))
  assertAffine (← `(fun x : ℝ =>
    projectedApply.1 duplicate (x + x + x + x + x + x + x + x)))

-- The equivalent helper-free expression still succeeds through direct recognition.
set_option morew.affine.maxExpansionNodes 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ =>
    ((fun y : ℝ => y + y + y + y), (0 : ℝ)).1
      (x + x + x + x + x + x + x + x)))

/-! A projected partial native operation retains the depth and shared step
budget of the helper nested in its already supplied operand. -/

run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => (projectedPartialAdd x).1 x))

set_option morew.affine.maxExpansionDepth 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertLimit (← `(fun x : ℝ => (projectedPartialAdd x).1 x)) "depth"

set_option morew.affine.maxExpansionDepth 2 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => (projectedPartialAdd x).1 x))

set_option morew.affine.maxExpansionSteps 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertLimit (← `(fun x : ℝ => (projectedPartialAdd x).1 x)) "step"

set_option morew.affine.maxExpansionSteps 2 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => (projectedPartialAdd x).1 x))

set_option morew.affine.maxExpansionNodes 40 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertLimit (← `(fun x : ℝ => (projectedPartialAdd x).1 x)) "node"

set_option morew.affine.maxExpansionNodes 128 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : ℝ => (projectedPartialAdd x).1 x))

/-! Blocked problem containers still visit their trailing value arguments.
Only those arguments consume helper budgets; the local container stays closed. -/

set_option morew.affine.maxExpansionDepth 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignored x))) 1
  assertLimit (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignoredThroughHelper x))) "depth" 1

set_option morew.affine.maxExpansionDepth 2 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignoredThroughHelper x))) 1

set_option morew.affine.maxExpansionSteps 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignored x))) 1
  assertLimit (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignoredThroughHelper x))) "step" 1

set_option morew.affine.maxExpansionSteps 2 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignoredThroughHelper x))) 1

set_option morew.affine.maxExpansionNodes 16 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignored x))) 1
  assertLimit (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignoredThroughHelper x))) "node" 1

set_option morew.affine.maxExpansionNodes 32 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun p : Morew.Problem ℝ ℝ => fun x : ℝ =>
    p.objective (ignoredThroughHelper x))) 1

/-! A helper can expose a problem projection whose container expands into a
large native objective. Opening that container must consume the same budget. -/

set_option morew.affine.maxExpansionNodes 100 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let term ← `(fun x : Fin 2 → ℝ => projectedProblemDuplicate x)
  unless (← elaborate term).sizeWithoutSharing < 100 do
    throwError "problem projection regression no longer starts below the node limit"
  assertLimit term "node"
  assertLimit (← `(fun x : Fin 2 → ℝ => projectedNestedProblemDuplicate x)) "node"

set_option morew.affine.maxExpansionNodes 1000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let term ← `(fun x : Fin 2 → ℝ => projectedProblemDuplicate x)
  let source ← elaborate term
  let prepared ← Expansion.prepare source fun expression preserve =>
    Morew.Elab.Expr.reduceStructure expression preserve
  unless prepared.expression.sizeWithoutSharing > 100 do
    throwError "problem projection regression no longer expands beyond the smaller limit"
  assertAffine term
  assertAffine (← `(fun x : Fin 2 → ℝ => projectedPairedProblemDuplicate x))
  assertAffine (← `(fun x : Fin 2 → ℝ => projectedNestedProblemDuplicate x))

set_option morew.affine.maxExpansionDepth 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertLimit (← `(fun x : Fin 2 → ℝ => projectedProblemDuplicate x)) "depth"

set_option morew.affine.maxExpansionDepth 2 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : Fin 2 → ℝ => projectedProblemDuplicate x))
  assertLimit (← `(fun x : Fin 2 → ℝ => projectedProblemHelper x)) "depth"
  assertLimit (← `(fun x : Fin 2 → ℝ => letProjectedProblemHelper x)) "depth"

set_option morew.affine.maxExpansionDepth 3 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : Fin 2 → ℝ => projectedProblemHelper x))
  assertAffine (← `(fun x : Fin 2 → ℝ => letProjectedProblemHelper x))

set_option morew.affine.maxExpansionSteps 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertLimit (← `(fun x : Fin 2 → ℝ => projectedProblemDuplicate x)) "step"

set_option morew.affine.maxExpansionSteps 2 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : Fin 2 → ℝ => projectedProblemDuplicate x))
  -- Helpers in the unselected feasible field do not consume expansion steps.
  assertAffine (← `(fun x : Fin 2 → ℝ => projectedProblemObjective x))

-- Existing direct problem projections still certify without helper expansion.
set_option morew.affine.maxExpansionNodes 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertAffine (← `(fun x : Fin 2 → ℝ => (problemDuplicate x).objective))

/-! A failed attempt must not consume the budget of a later independent call. -/

set_option morew.affine.maxExpansionSteps 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertLimit (← `(fun x : ℝ => nestedCost 2 1 x)) "step"
  assertAffine (← `(fun x : ℝ => cost 2 1 x))

end MorewTest.Affine.HelperLimits
