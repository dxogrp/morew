/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Elab.QuadConic.Objective
import MorewTest.ElabSupport
import Mathlib.Analysis.SpecialFunctions.Exp

assert_not_imported Morew.Elab.Reformulation.State
assert_not_imported Morew.Syntax

/-! Exact objective recognition, independent curvature evidence, and failures. -/

namespace MorewTest.QuadConic.Objective

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.QuadConic MorewTest.Affine Matrix
open scoped BigOperators

private meta def assertQuadratic (term : TSyntax `term) (parameterCount : Nat := 0)
    (sense : Morew.ObjectiveSense := .minimize) : TermElabM Unit := do
  let expression ← elaborate term
  lambdaBoundedTelescope expression parameterCount fun _ source => do
    let before ← getMCtx
    let result ← match ← reifyQuadratic source sense with
      | .ok result => pure result
      | .error error => throwError "quadratic recognition failed for {source}: {error.reason}"
    MorewTest.assertMVarAllocationStateUnchanged before "quadratic recognition changed caller state"
    for proof in #[result.quadratic, result.affine, result.pointwiseEquality, result.curvature] do
      checkCompleteWithKernel proof "incomplete quadratic certificate"
    let sense := Lean.mkConst <| match sense with
      | .minimize => ``Morew.ObjectiveSense.minimize
      | .maximize => ``Morew.ObjectiveSense.maximize
    let .forallE _ domain _ _ ← whnf (← inferType source)
      | throwError "quadratic test objective is not a function"
    let expectedEquality ← withLocalDeclD `x domain fun x => do
      let quadratic ← mkAppM ``DFunLike.coe #[result.quadratic, x]
      let affine ← mkAppM ``DFunLike.coe #[result.affine, x]
      mkForallFVars #[x] (← mkEq (← mkAppM ``HAdd.hAdd #[quadratic, affine])
        (source.beta #[x]))
    unless ← isDefEq (← inferType result.pointwiseEquality) expectedEquality do
      throwError "quadratic certificate proves the wrong objective equality"
    let expected ← Morew.Elab.Affine.Space.withCanonicalSpaces #[domain] do
      mkAppM ``Morew.QuadConic.Curvature #[sense, result.quadratic]
    unless ← isDefEq (← inferType result.curvature) expected do
      throwError "quadratic certificate has the wrong curvature"

private meta def assertRejected (term : TSyntax `term) (parameterCount : Nat := 0)
    (sense : Morew.ObjectiveSense := .minimize) : TermElabM Unit := do
  let expression ← elaborate term
  lambdaBoundedTelescope expression parameterCount fun _ source => do
    let before ← getMCtx
    match ← reifyQuadratic source sense with
    | .ok _ => throwError "unexpected quadratic recognition of {source}"
    | .error error =>
      if (← error.reason.toString).isEmpty then throwError "missing quadratic failure diagnostic"
    MorewTest.assertMVarAllocationStateUnchanged before "failed quadratic recognition changed caller state"

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun x : ℝ => (x + 3) ^ 2))
  assertQuadratic (← `(fun x : ℝ => 2 * (x + 3) ^ 2 + 7 * x + 11))
  assertQuadratic (← `(fun x : ℝ => (x + 3) ^ 2 * 2 + 7 * x + 11))
  assertQuadratic (← `(fun x : ℝ => (2 : ℝ) • (x + 3) ^ 2))
  assertQuadratic (← `(fun x : ℝ => (x + 3) ^ 2 / 2))
  assertQuadratic (← `(fun x : ℝ => (x + 3) ^ 2 / (-2))) 0 .maximize
  assertQuadratic (← `(fun c : ℝ => fun x : ℝ => c * x + 7)) 1
  assertQuadratic (← `(fun c : ℝ => fun x : ℝ => c * x + 7)) 1 .maximize
  assertQuadratic (← `(fun c : ℝ => fun x : ℝ => c * (0 * x ^ 2))) 1
  assertQuadratic (← `(fun c : ℝ => fun x : ℝ => c * (0 * x ^ 2))) 1 .maximize
  assertQuadratic (← `(fun x : ℝ × ℝ => 0 * (x.1^2 - x.2^2)))
  assertQuadratic (← `(fun x : ℝ × ℝ => 0 * (x.1^2 - x.2^2))) 0 .maximize
  assertQuadratic (← `(fun c : ℝ => fun (_ : 0 ≤ c) => fun x : ℝ => c * (x + 1)^2)) 2
  assertQuadratic (← `(fun c : ℝ => fun (_ : c ≤ 0) => fun x : ℝ => c * (x + 1)^2)) 2 .maximize
  assertQuadratic (← `(fun c : ℝ => fun (_ : 0 ≤ c) => fun x : ℝ => -c * (x + 1)^2)) 2 .maximize
  assertQuadratic (← `(fun x : ℝ => 3 * x - (x + 1)^2 - (2*x)^2)) 0 .maximize
  assertQuadratic (← `(fun x : ℝ => -(-(x + 1)^2)))
  assertQuadratic (← `(fun c : ℝ => fun (_ : 0 < c) => fun x : ℝ => (x / c)^2)) 2
  assertQuadratic (← `(fun c : ℝ => fun (_ : 0 < c) => fun x : ℝ => x^2 / c)) 2
  assertQuadratic (← `(fun c : ℝ => fun (_ : c < 0) => fun x : ℝ => x^2 / c)) 2 .maximize

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun x : Fin 2 → ℝ => Morew.Fn.norm2 (x - ![1, 2]) ^ 2))
  assertQuadratic (← `(fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖ ^ 2))
  assertQuadratic (← `(fun x : Fin 0 → ℝ => Morew.Fn.norm2 x ^ 2))
  assertQuadratic (← `(fun x : Fin 0 → ℝ => Morew.Fn.norm2 x ^ 2)) 0 .maximize
  assertQuadratic (← `(fun c : ℝ => fun x : Fin 0 → ℝ => c * Morew.Fn.norm2 x ^ 2)) 1 .maximize
  assertQuadratic (← `(fun x : EuclideanSpace ℝ (Fin 0) => ‖x‖ ^ 2)) 0 .maximize
  assertQuadratic (← `(fun (m n : Nat) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) =>
    fun x : Fin n → ℝ => Morew.Fn.norm2 (A *ᵥ x - b) ^ 2)) 4
  assertQuadratic (← `(fun (n : Nat) => fun x : Fin n → ℝ => ∑ i, (x i + 1)^2)) 1
  assertQuadratic (← `(fun (ι : Type) [Fintype ι] (w : ι → ℝ) (_ : ∀ i, 0 ≤ w i) =>
    fun x : ι → ℝ => ∑ i, w i * (x i + 1)^2)) 4
  assertQuadratic (← `(fun (s : Finset ℕ) (w : ℕ → ℝ) (_ : ∀ i, w i ≤ 0) =>
    fun x : ℝ => ∑ i ∈ s, w i * (x + i)^2)) 3 .maximize
  assertQuadratic (← `(fun (w : Fin 2 → Fin 3 → ℝ) (_ : ∀ i j, 0 ≤ w i j) =>
    fun x : Fin 2 → Fin 3 → ℝ => ∑ i, ∑ j, w i j * (x i j)^2)) 2
  assertQuadratic (← `(fun (w : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (_ : ∀ i j k l m, 0 ≤ w i j k l m) =>
    fun x : ℝ => ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, w m l k j i * x^2)) 2
  assertQuadratic (← `(fun (w : ℕ → ℝ) =>
    fun x : ℝ => ∑ i ∈ (∅ : Finset ℕ), w i * x^2)) 1
  assertQuadratic (← `(fun (w : Fin 0 → ℝ) =>
    fun x : ℝ => ∑ i, w i * x^2)) 1 .maximize

-- A parent operation consumes the curvature of the complete sum.
run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun x : ℝ =>
    x - (∑ i ∈ Finset.range (250 + 250), (x - i)^2) / 2)) 0 .maximize

/-! Bounded parameter evidence is retained within the exact finite support. -/

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun (s : Finset ℕ) (w : ℕ → ℝ) (_ : ∀ i ∈ s, 0 ≤ w i) =>
    fun x : ℝ => ∑ i ∈ s, w i * (x + i)^2)) 3

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun (s : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (_ : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j) =>
    fun x : ℝ => ∑ i ∈ s, w i i * (x + i)^2)) 3
  assertRejected (← `(fun (s t : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (_ : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ w i j) =>
    fun x : ℝ => ∑ i ∈ s, w i i * (x + i)^2)) 4

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun (s : Finset ℕ) (t : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (_ : ∀ i ∈ s, ∀ j ∈ t i, 0 ≤ w i j) =>
    fun x : ℝ => ∑ i ∈ s, ∑ j ∈ t i, w i j * (x + i + j)^2)) 4

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun (s : Finset ℕ) (t : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (_ : ∀ i ∈ s, w i ≤ 0) (_ : ∀ i j, v i j ≤ 0) =>
    fun x : ℝ => ∑ i ∈ s, (w i*x^2 + (∑ j ∈ t i, v i j*(x + j)^2)))) 6 .maximize

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun (s : Finset ℕ) (d : ℕ → ℝ) (_ : ∀ i ∈ s, 0 < d i) =>
    fun x : ℝ => ∑ i ∈ s, x^2 / d i)) 3

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun (s : Finset ℕ) (d : ℕ → ℝ) (_ : ∀ i ∈ s, 0 < d i) =>
    fun x : ℝ => ∑ i ∈ s, (x / d i)^2)) 3

run_cmd Lean.Elab.Command.liftTermElabM do
  assertRejected (← `(fun (s t : Finset ℕ) (w : ℕ → ℝ) (_ : ∀ i ∈ t, 0 ≤ w i) =>
    fun x : ℝ => ∑ i ∈ s, w i*x^2)) 4
  assertRejected (← `(fun (s : Finset ℕ) (t u : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (_ : ∀ i ∈ s, ∀ j ∈ u i, 0 ≤ w i j) =>
    fun x : ℝ => ∑ i ∈ s, ∑ j ∈ t i, w i j*x^2)) 5
  assertRejected (← `(fun (s t : Finset ℕ) (d : ℕ → ℝ) (_ : ∀ i ∈ t, 0 < d i) =>
    fun x : ℝ => ∑ i ∈ s, x^2 / d i)) 4

private def loss (x : ℝ) : ℝ := (x + 1)^2 + 3*x + 7
private noncomputable def vectorLoss (x : Fin 2 → ℝ) : ℝ := Morew.Fn.norm2 (x - ![1,2])^2
private opaque hiddenLoss (x : ℝ) : ℝ := x^2
private def nestedLoss (x : ℝ) : ℝ := loss x

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun x : ℝ => loss x))
  assertQuadratic (← `(fun x : Fin 2 → ℝ => vectorLoss x))
  assertQuadratic (← `(fun x : ℝ => let y := x + 1; y^2 + 2*y + 3))
  assertRejected (← `(fun x : ℝ => hiddenLoss x))

set_option morew.quadConic.maxExpansionDepth 0 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertRejected (← `(fun x : ℝ => loss x))
  assertQuadratic (← `(fun x : ℝ => (x + 1)^2))

set_option morew.quadConic.maxExpansionDepth 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertRejected (← `(fun x : ℝ => nestedLoss x))

set_option morew.quadConic.maxExpansionSteps 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertRejected (← `(fun x : ℝ => loss x + loss (x + 1)))

set_option morew.quadConic.maxExpansionNodes 1 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertRejected (← `(fun x : ℝ => loss x))

/-! Source instances are checked independently of their mathematical operands. -/

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun [AddCommGroup ℝ] [Module ℝ ℝ] => fun x : ℝ => x^2 + 1)) 2
  assertRejected (← `(fun x : ℝ =>
    @HPow.hPow ℝ ℕ ℝ ⟨fun _ _ => 0⟩ x 2))
  assertRejected (← `(fun x : ℝ =>
    @HMul.hMul ℝ ℝ ℝ ⟨fun _ _ => 0⟩ 2 (x^2)))
  assertRejected (← `(fun x : EuclideanSpace ℝ (Fin 2) =>
    (@Norm.norm _ ⟨fun _ => 0⟩ x)^2))

/-! Unresolved inputs never assign caller metavariables. -/

run_cmd Lean.Elab.Command.liftTermElabM do
  let real := Lean.mkConst ``Real
  let hole ← mkFreshExprMVar real
  let source ← withLocalDeclD `x real fun x => mkLambdaFVars #[x] hole
  let before ← getMCtx
  let .error _ ← reifyQuadratic source .minimize
    | throwError "quadratic recognizer accepted an unresolved objective"
  let after ← getMCtx
  unless before.mvarCounter == after.mvarCounter && before.depth == after.depth do
    throwError "quadratic recognizer leaked metavariable state"
  if ← hole.mvarId!.isAssigned then throwError "quadratic recognizer assigned an input metavariable"

run_cmd Lean.Elab.Command.liftTermElabM do
  assertRejected (← `(fun c : ℝ => fun x : ℝ => c * x^2)) 1
  assertRejected (← `(fun c : ℝ => fun (_ : c < 0) => fun x : ℝ => c*x^2)) 2
  assertRejected (← `(fun x : ℝ => x^2)) 0 .maximize
  assertRejected (← `(fun c : ℝ => fun x : ℝ => (x/c)^2)) 1
  assertRejected (← `(fun x : ℝ => x^2 / 0))
  assertRejected (← `(fun x : ℝ => x^2 / x))
  assertRejected (← `(fun x : ℝ × ℝ => x.1 * x.2))
  assertRejected (← `(fun x : ℝ => x^3))
  assertRejected (← `(fun x : ℝ => Real.exp x))
  assertRejected (← `(fun x : Fin 2 → ℝ => ‖x‖^2))
  assertRejected (← `(fun x : ℝ => x ^ (2 : ℝ)))

/-! Explicit and automatically constructed certificates share the final checks. -/

private meta def presentationForObjective (objective : Expr)
    (sense : Morew.ObjectiveSense := .minimize) :
    MetaM Morew.Elab.Reformulation.PresentationState := do
  let .forallE _ domain valueType _ ← whnf (← inferType objective)
    | throwError "expected a scalar objective"
  return {
    sense
    domainType := domain
    valueType
    objective
    binders := #[{ name := `x, type := domain }] }

run_cmd Lean.Elab.Command.liftTermElabM do
  let source ← elaborate (← `(fun x : ℝ => x^2 + 3*x + 7))
  let presentation ← presentationForObjective source
  let .ok objective ← reifyQuadratic source .minimize
    | throwError "failed to construct quadratic fixture"
  let .ok checked ← validateObjectiveResult presentation objective
    | throwError "valid quadratic objective fields were rejected"
  checkWithKernel checked.pointwiseEquality
  checkWithKernel checked.curvature
  let .error _ ← validateObjectiveResult { presentation with sense := .maximize } objective
    | throwError "minimization curvature was accepted for maximization"
  let changed ← elaborate (← `(fun x : ℝ => x^2 + 3*x + 8))
  let .error _ ← validateObjectiveResult { presentation with objective := changed } objective
    | throwError "quadratic fields certified a stale objective"
  let hole ← mkFreshExprMVar (← inferType objective.curvature)
  let .error _ ← validateObjectiveResult presentation { objective with curvature := hole }
    | throwError "unresolved quadratic curvature was accepted"
  if ← hole.mvarId!.isAssigned then
    throwError "quadratic field validation assigned caller evidence"
  let placeholder ← mkSorry (← inferType objective.curvature) true
  let .error _ ← validateObjectiveResult presentation { objective with curvature := placeholder }
    | throwError "placeholder quadratic curvature was accepted"

run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← elaborate (← `(fun (f : ℝ → ℝ)
    (certificate : Morew.QuadConic.CertifiedMin f) => certificate))
  lambdaBoundedTelescope expression 2 fun parameters certificate => do
    let presentation ← presentationForObjective parameters[0]!
    let .ok objective ← validateObjectiveCertificate presentation certificate
      | throwError "an abstract minimization certificate was rejected"
    checkWithKernel objective.pointwiseEquality
    checkWithKernel objective.curvature
    let .error _ ← validateObjectiveCertificate
        { presentation with sense := .maximize } certificate
      | throwError "a minimization certificate was accepted for maximization"

run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← elaborate (← `(fun (group : AddCommGroup ℝ)
    (scalar : @Module ℝ ℝ _ group.toAddCommMonoid) =>
      @Morew.QuadConic.CertifiedMin.ofAffine ℝ group scalar (fun _ => 0)
        (@Morew.Affine.Certified.const ℝ Real.instAddCommGroup (inferInstance : Module ℝ ℝ)
          ℝ group scalar 0)))
  lambdaBoundedTelescope expression 2 fun _ certificate => do
    let source ← elaborate (← `(fun _ : ℝ => 0))
    let presentation ← presentationForObjective source
    let .error _ ← validateObjectiveCertificate presentation certificate
      | throwError "a certificate using unrelated vector-space instances was accepted"
    let decomposition ← mkProjection certificate `toCertifiedExpr
    let objective : ObjectiveResult := {
      quadratic := ← mkProjection decomposition `quadratic
      affine := ← mkProjection decomposition `affine
      pointwiseEquality := ← mkProjection decomposition `correct
      curvature := ← mkProjection certificate `curvature }
    let .error _ ← validateObjectiveResult presentation objective
      | throwError "quadratic fields using unrelated vector-space instances were accepted"

/-! Matrix forms share recognition for named and native expressions. -/

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun (m n : Nat) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (c : Fin n → ℝ) (d : ℝ)
    (_hQ : Q.PosSemidef) => fun x : Fin n → ℝ =>
      Morew.Fn.quadForm (A *ᵥ x + b) Q + c ⬝ᵥ x + d)) 8
  assertQuadratic (← `(fun (m n : Nat) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (c : Fin n → ℝ) (d : ℝ)
    (_hQ : Q.PosSemidef) => fun x : Fin n → ℝ =>
      (A *ᵥ x + b) ⬝ᵥ (Q *ᵥ (A *ᵥ x + b)) + c ⬝ᵥ x + d)) 8
  assertQuadratic (← `(fun (n : Nat) (Q : Matrix (Fin n) (Fin n) ℝ)
    (_hQ : Q.PosSemidef) (w : ℝ) (_hw : 0 ≤ w) => fun x : Fin n → ℝ =>
      -w * Morew.Fn.quadForm x Q + 7)) 5 .maximize
  assertQuadratic (← `(fun (n : Nat) (Q : Matrix (Fin n) (Fin n) ℝ)
    (_hQ : Q.PosSemidef) => fun x : Fin n → ℝ => -(x ⬝ᵥ (Q *ᵥ x)))) 3 .maximize
  assertQuadratic (← `(fun (n : Nat) (s : Finset ℕ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (_hQ : ∀ i ∈ s, (Q i).PosSemidef) =>
      fun x : Fin n → ℝ => ∑ i ∈ s, Morew.Fn.quadForm (x + fun _ => (i : ℝ)) (Q i))) 4
  assertQuadratic (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (_hQ : Q.PosSemidef)
    [AddCommGroup ℝ] [Module ℝ ℝ] => fun x : Fin 2 → ℝ => Morew.Fn.quadForm x Q)) 4
  for sense in #[Morew.ObjectiveSense.minimize, .maximize] do
    assertQuadratic (← `(fun (n : Nat) (Q : Matrix (Fin n) (Fin n) ℝ) =>
      fun x : Fin n → ℝ => 0 * Morew.Fn.quadForm x Q + 1)) 2 sense
    assertQuadratic (← `(fun (n : Nat) => fun x : Fin n → ℝ =>
      Morew.Fn.quadForm x (0 : Matrix (Fin n) (Fin n) ℝ))) 1 sense
    assertQuadratic (← `(fun (Q : Matrix (Fin 0) (Fin 0) ℝ) =>
      fun x : Fin 0 → ℝ => Morew.Fn.quadForm x Q)) 1 sense
    assertQuadratic (← `(fun (Q : Matrix (Fin 0) (Fin 0) ℝ) =>
      fun x : Fin 0 → ℝ => x ⬝ᵥ (Q *ᵥ x))) 1 sense

private def shiftedVector (x : Fin 2 → ℝ) : Fin 2 → ℝ := x + ![1, 2]
private noncomputable def matrixLoss (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) : ℝ := Morew.Fn.quadForm (shiftedVector x) Q + 3

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (_hQ : Q.PosSemidef) =>
    fun x : Fin 2 → ℝ => matrixLoss Q x)) 2
  assertQuadratic (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (_hQ : Q.PosSemidef) =>
    fun x : Fin 2 → ℝ => let residual := shiftedVector x; Morew.Fn.quadForm residual Q)) 2

set_option morew.quadConic.maxExpansionDepth 0 in
run_cmd Lean.Elab.Command.liftTermElabM do
  assertRejected (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (_hQ : Q.PosSemidef) =>
    fun x : Fin 2 → ℝ => matrixLoss Q x)) 2
  assertQuadratic (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (_hQ : Q.PosSemidef) =>
    fun x : Fin 2 → ℝ => Morew.Fn.quadForm x Q)) 2

/-! Native matrix forms retain each independent enumeration and check both operations. -/

run_cmd Lean.Elab.Command.liftTermElabM do
  assertQuadratic (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (_hQ : Q.PosSemidef) =>
    fun x : Fin 2 → ℝ =>
      @dotProduct (Fin 2) ℝ (Fintype.ofFinite (Fin 2)) _ _ x (Q *ᵥ x))) 2
  assertQuadratic (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (_hQ : Q.PosSemidef) =>
    fun x : Fin 2 → ℝ => x ⬝ᵥ
      (@Matrix.mulVec (Fin 2) (Fin 2) ℝ _ (Fintype.ofFinite (Fin 2)) Q x))) 2
  assertRejected (← `(fun x : Fin 2 → ℝ =>
    @dotProduct (Fin 2) ℝ _ ⟨fun _ _ => 0⟩ _ x
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x)))
  assertRejected (← `(fun (ring : NonUnitalNonAssocSemiring ℝ) =>
    fun x : Fin 2 → ℝ => x ⬝ᵥ
      (@Matrix.mulVec (Fin 2) (Fin 2) ℝ ring _ 0 x))) 1
  assertRejected (← `(fun (ring : NonUnitalNonAssocSemiring ℝ) =>
    fun x : Fin 0 → ℝ => x ⬝ᵥ
      (@Matrix.mulVec (Fin 0) (Fin 0) ℝ ring _ 0 x))) 1
  assertRejected (← `(fun x : Fin 2 → ℝ =>
    @dotProduct (Fin 2) ℝ
      (if x 0 ≤ 0 then Fintype.ofFinite (Fin 2) else Fin.fintype 2) _ _ x
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x)))
  assertRejected (← `(fun x : Fin 2 → ℝ => x ⬝ᵥ
    (@Matrix.mulVec (Fin 2) (Fin 2) ℝ _
      (if x 0 ≤ 0 then Fintype.ofFinite (Fin 2) else Fin.fintype 2) 0 x)))

run_cmd Lean.Elab.Command.liftTermElabM do
  assertRejected (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) =>
    fun x : Fin 2 → ℝ => Morew.Fn.quadForm x Q)) 1
  assertRejected (← `(fun (Q P : Matrix (Fin 2) (Fin 2) ℝ) (_hP : P.PosSemidef) =>
    fun x : Fin 2 → ℝ => Morew.Fn.quadForm x Q)) 3
  assertRejected (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (_hQ : Q.PosSemidef) =>
    fun x : Fin 2 → ℝ => Morew.Fn.quadForm x Q)) 2 .maximize
  assertRejected (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (_hQ : Q.PosSemidef) =>
    fun x : Fin 2 → ℝ => Morew.Fn.quadForm (fun i => x i ^ 2) Q)) 2
  assertRejected (← `(fun x : Fin 2 → ℝ => Morew.Fn.quadForm x (Matrix.diagonal x)))
  assertRejected (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (_hQ : Q.PosSemidef) =>
    fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 ⬝ᵥ (Q *ᵥ p.2))) 2
  assertRejected (← `(fun (n : Nat) (s t : Finset ℕ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (_hQ : ∀ i ∈ t, (Q i).PosSemidef) =>
      fun x : Fin n → ℝ => ∑ i ∈ s, Morew.Fn.quadForm x (Q i))) 5

end MorewTest.QuadConic.Objective
