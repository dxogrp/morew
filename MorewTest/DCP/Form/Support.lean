/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Atoms.Basic
public import Morew.Elab.DCP.Form
public import MorewTest.ElabSupport

/-! Shared problems, presentations and certificate checks for DCP form tests. -/

public section

namespace MorewTest.DCP.Form

open Morew Morew.DCP
open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open MorewTest

@[expose] noncomputable def boundedProblem : Problem ℝ ℝ where
  objective x := x ^ 2
  feasible x := 0 ≤ x ∧ x ≤ 3

@[expose] noncomputable def logProblem : Problem ℝ (OrderDual ℝ) where
  objective := Real.log
  feasible x := 1 ≤ x

@[expose] noncomputable def sqrtProblem : Problem ℝ (OrderDual ℝ) where
  objective := Real.sqrt
  feasible x := 0 ≤ x

meta section

def presentationFor (source : Expr) (sense : ObjectiveSense := .minimize)
    (rows? : Option (Array Expr) := none) : MetaM Elab.Reformulation.PresentationState := do
  let type ← whnf (← inferType source)
  unless type.isAppOfArity ``Problem 2 do throwError "expected a problem"
  let decision := type.getAppArgs[0]!
  let rows ← match rows? with
    | some rows => pure rows
    | none => pure #[← mkAppM ``Problem.feasible #[source]]
  return {
    sense, domainType := decision, valueType := type.getAppArgs[1]!
    binders := #[{ name := `x, type := decision }]
    objective := ← mkAppM ``Problem.objective #[source]
    constraints := rows.mapIdx fun i predicate =>
      { name := Name.mkSimple s!"row{i}", predicate } }

def requireForm (presentation : Elab.Reformulation.PresentationState)
    (manual : ManualCertificates := {}) : MetaM Expr := do
  let before ← getMCtx
  let result ← buildForm presentation manual
  assertExprMVarStateUnchanged before "DCP form assembly"
  let .ok form := result | do
    let .error error := result | unreachable!
    throwError "expected DCP form: {error.reason}"
  checkCompleteWithKernel form "incomplete DCP form"
  let canonical ← presentation.canonicalProblem
  let type ← whnf (← inferType form)
  unless type.isAppOfArity ``Morew.DCP.Form 5 && (← isDefEq type.getAppArgs.back! canonical) do
    throwError "form assembly changed the complete current problem"
  return form

def rejectForm (presentation : Elab.Reformulation.PresentationState)
    (manual : ManualCertificates := {}) : MetaM Unit := do
  let before ← getMCtx
  let .error error ← buildForm presentation manual
    | throwError "unsupported DCP problem was certified"
  assertExprMVarStateUnchanged before "failed DCP form assembly"
  if (← error.reason.toString).isEmpty then throwError "form rejection has no explanation"

def assertFailure (term : TSyntax `term) (sense : ObjectiveSense := .maximize)
    (parameters : Nat := 0) : TermElabM Unit := do
  let expression ← Affine.elaborate term
  lambdaBoundedTelescope expression parameters fun _ source => do
    rejectForm (← presentationFor source sense)

scoped syntax "dcp_form_for% " term : term
scoped syntax "max_dcp_form_for% " term : term
scoped syntax "dcp_form_rows% " term " using " "[" term,* "]" (" (" &"domain" " := " term ")")? : term

scoped elab_rules : term
| `(dcp_form_for% $source:term) => do
  requireForm (← presentationFor (← Affine.elaborate source))
| `(max_dcp_form_for% $source:term) => do
  requireForm (← presentationFor (← Affine.elaborate source) .maximize)
| `(dcp_form_rows% $source:term using [$rows:term,*] $[(domain := $cert:term)]?) => do
  let rows ← rows.getElems.mapM Affine.elaborate
  requireForm (← presentationFor (← Affine.elaborate source) .minimize (some rows))
    { domain? := ← cert.mapM Affine.elaborate }

end

end MorewTest.DCP.Form
