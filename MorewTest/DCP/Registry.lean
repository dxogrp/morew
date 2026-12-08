/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import MorewTest.ElabSupport
import MorewTest.DCP.Registry.Source
import Morew.Elab.DCP.Match
import Morew.DCP.Atoms

/-! Typed atom discovery, parameter inference, and exact operand matching. -/

namespace MorewTest.DCP.Registry

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP Source

private meta def selectedFor (source : TSyntax `term) (expected : Array Name) :
    TermElabM Unit := do
  let source ← elaborateUnchecked source
  let actual ← Registry.candidates source
  unless actual == expected do throwError "unexpected atom candidates {actual}"
  let listed := (← Registry.entries).filterMap fun entry =>
    if source.getAppFn.constName? == some entry.head then some entry.declaration else none
  unless listed == expected do throwError "atom entries disagree with candidate discovery"

private meta def selected (expected : Array Name) : TermElabM Unit := do
  selectedFor (← `(shiftedExp 1 2)) expected

private meta def selectedAdd (expected : Array Name) : TermElabM Unit := do
  selectedFor (← `((1 : ℝ) + 2)) expected

run_elab do
  selected #[``shifted]

section
attribute [local morew_dcp] alternate
attribute [local morew_dcp] alternate
run_elab do
  selected #[``alternate, ``shifted]
end

section
open scoped MorewTest.DCP.Registry.Source.Scoped
run_elab do
  selected #[``Scoped.shifted, ``shifted]
end

section
attribute [-morew_dcp] shifted
run_elab do
  selected #[]
end

run_elab do
  selected #[``shifted]

-- Updating one operation head preserves other heads and declaration-name ordering.
section
attribute [local morew_dcp] repeated pairSum
run_elab do
  selectedAdd #[``pairSum, ``repeated]
  selected #[``shifted]

section
attribute [-morew_dcp] repeated
run_elab do
  selectedAdd #[``pairSum]
  selected #[``shifted]

attribute [-morew_dcp] pairSum
run_elab do
  selectedAdd #[]
  selected #[``shifted]

attribute [local morew_dcp] repeated
attribute [local morew_dcp] repeated
run_elab do
  selectedAdd #[``repeated]
  selected #[``shifted]
end

run_elab do
  selectedAdd #[``pairSum, ``repeated]
  selected #[``shifted]
end

run_elab do
  selectedAdd #[]
  selected #[``shifted]

private meta def checkMatch (source expectedArgument : TSyntax `term) (name : Name)
    (success : Bool := true) : TermElabM Unit := do
  let source ← elaborateUnchecked source
  let expectedArgument ← elaborateUnchecked expectedArgument
  let .forallE _ inputType _ _ ← whnf (← inferType source)
    | throwError "expected a source function"
  withLocalDeclD `point inputType fun point => do
    let before ← getMCtx
    let result ← Match.declaration name point (mkApp source point) (fun _ => pure none)
    match result with
    | .error error =>
      if success then throwError "atom matching failed: {error.reason}"
    | .ok application =>
      unless success do throwError "atom matching unexpectedly succeeded"
      checkWithKernel application.atom
      checkWithKernel application.argument
      unless ← isDefEq application.argument (mkApp expectedArgument point) do
        throwError "unexpected extracted atom argument {application.argument}"
      unless ← isDefEq (mkApp application.function application.argument) (mkApp source point) do
        throwError "atom matching changed the source function"
    assertMVarCountersUnchanged before "atom matching changed caller metavariables"

private def squareExponent : Nat := 2

run_elab do
  checkMatch (← `(fun x : ℝ => shiftedExp 2 (x + 1)))
    (← `(fun x : ℝ => x + 1)) ``shifted
  -- Explicit selection also accepts unregistered definitions.
  checkMatch (← `(fun x : ℝ => shiftedExp 2 x)) (← `(fun x : ℝ => x)) ``alternate
  checkMatch (← `(fun x : ℝ => shiftedExp x x)) (← `(fun x : ℝ => x)) ``shifted false
  checkMatch (← `(fun x : ℝ => Real.exp x + 2)) (← `(fun x : ℝ => x)) ``shifted false
  checkMatch (← `(fun x : ℝ => x + x)) (← `(fun x : ℝ => x)) ``repeated
  checkMatch (← `(fun x : ℝ => x + 1)) (← `(fun x : ℝ => x)) ``repeated false
  checkMatch (← `(fun x : ℝ => x ^ 2 + Real.exp x))
    (← `(fun x : ℝ => ![x ^ 2, Real.exp x])) ``pairSum
  checkMatch (← `(fun x : ℝ => x + x))
    (← `(fun x : ℝ => ![x, x])) ``incompletePair false
  checkMatch (← `(fun x : ℝ => shiftedExp 2 x))
    (← `(fun x : ℝ => x)) ``withPremise false
  checkMatch (← `(fun x : ℝ => (x + 1) ^ 2))
    (← `(fun x : ℝ => x + 1)) ``Morew.DCP.Atoms.square
  checkMatch (← `(fun x : ℝ => (x + 1) ^ squareExponent))
    (← `(fun x : ℝ => x + 1)) ``Morew.DCP.Atoms.square
  checkMatch (← `(fun x : ℝ => (x + 1) ^ (1 + 1 : Nat)))
    (← `(fun x : ℝ => x + 1)) ``Morew.DCP.Atoms.square
  checkMatch (← `(fun x : ℝ => (x + 1) ^ (1 + 2 : Nat)))
    (← `(fun x : ℝ => x + 1)) ``Morew.DCP.Atoms.square false
  checkMatch (← `(fun x : ℝ => max (x ^ 2) (Real.exp x)))
    (← `(fun x : ℝ => ![x ^ 2, Real.exp x])) ``Morew.DCP.Atoms.maximum
  checkMatch (← `(fun x : ℝ =>
    letI : HPow ℝ ℕ ℝ := ⟨fun _ _ => 0⟩
    x ^ (2 : ℕ))) (← `(fun x : ℝ => x)) ``Morew.DCP.Atoms.square false
  checkMatch (← `(fun x : ℝ =>
    letI : HPow ℝ ℕ ℝ := ⟨fun _ _ => 0⟩
    x ^ squareExponent)) (← `(fun x : ℝ => x)) ``Morew.DCP.Atoms.square false
  checkMatch (← `(fun x : ℝ => ‖x‖)) (← `(fun x : ℝ => x)) ``normAtom
  checkMatch (← `(fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖))
    (← `(fun x : EuclideanSpace ℝ (Fin 2) => x)) ``normAtom
  checkMatch (← `(fun x : ℝ =>
    letI : Norm ℝ := ⟨fun _ => 0⟩
    ‖x‖)) (← `(fun x : ℝ => x)) ``normAtom false

run_elab do
  withLocalDeclD `point (mkConst ``Real) fun point => do
    let body ← mkAppM ``shiftedExp #[← elaborateUnchecked (← `((2 : ℝ))), point]
    let proof ← elaborateUnchecked (← `(show (0 : ℝ) ≤ 2 by norm_num))
    let .ok result ← Match.declaration ``withPremise point body (fun _ => pure (some proof))
      | throwError "independent atom premise was not accepted"
    checkWithKernel result.atom
    let certificate ← elaborateUnchecked (← `(alternate 2))
    let .ok explicit ← Match.certificate certificate point body (fun _ => pure none)
      | throwError "complete atom certificate was not accepted"
    checkWithKernel explicit.atom
    let .error _ ← Match.certificate (Lean.mkConst ``alternate) point body (fun _ => pure none)
      | throwError "a parameterized declaration was accepted as a complete atom certificate"

-- Captured operands stay available for the caller's reduction policy.
run_elab do
  let duplicated ← elaborateUnchecked (← `(fun y : ℝ => y + y))
  let coefficient ← elaborateUnchecked (← `((2 : ℝ)))
  let certificate ← elaborateUnchecked (← `(alternate 2))
  withLocalDeclD `point (mkConst ``Real) fun point => do
    let operand := mkApp duplicated point
    let body ← mkAppM ``shiftedExp #[coefficient, operand]
    let visited ← IO.mkRef false
    let reduceSource := fun actual => do
      visited.set true
      if actual == operand then throwError "the captured operand was reduced during matching"
      Morew.Elab.Rewrite.Registry.structural actual
    let .ok result ← Match.declaration ``shifted point body (fun _ => pure none) 4096 reduceSource
      | throwError "matching did not preserve the source operand"
    unless (← visited.get) && result.argument == operand do
      throwError "matching did not use the source reduction policy or retain its operand"
    checkWithKernel result.atom
    checkWithKernel result.argument
    let failReduction : Expr → MetaM Expr := fun _ => throwError "source reduction stopped"
    let .error _ ← Match.declaration ``shifted point body (fun _ => pure none) 4096 failReduction
      | throwError "declaration matching ignored source reduction failure"
    let .error _ ← Match.certificate certificate point body (fun _ => pure none) 4096 failReduction
      | throwError "certificate matching ignored source reduction failure"

run_elab do
  let source ← elaborateUnchecked (← `(fun x : ℝ => x ^ 2 + Real.exp x))
  withLocalDeclD `point (Lean.mkConst ``Real) fun point => do
    let before ← getMCtx
    let .error _ ← Match.declaration ``pairSum point (mkApp source point) (fun _ => pure none) 1
      | throwError "coordinate extraction ignored its allocation bound"
    assertMVarCountersUnchanged before "bounded coordinate matching changed caller metavariables"

-- Failed matching must not fill a source metavariable, even through a local value.
run_elab do
  let real := Lean.mkConst ``Real
  let unknown ← mkFreshExprMVar real
  withLocalDeclD `point real fun point => do
    let body ← mkAppM ``shiftedExp #[unknown, point]
    let before ← getMCtx
    let .error _ ← Match.declaration ``shifted point body (fun _ => pure none)
      | throwError "an unresolved source parameter was accepted"
    unless !(← unknown.mvarId!.isAssigned) do
      throwError "matching assigned a caller metavariable"
    assertMVarCountersUnchanged before "failed matching changed caller metavariables"

end MorewTest.DCP.Registry
