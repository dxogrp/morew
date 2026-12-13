/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import MorewTest.DCP.Form.Support
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Complete DCP forms retain named rows, total objectives, and exact feasibility. -/

namespace MorewTest.DCP.Form

open Morew Morew.DCP
open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open MorewTest

noncomputable section

def boundedForm : DCP.Form boundedProblem := dcp_form_rows% boundedProblem using
  [fun x : ℝ => 0 ≤ x, fun x : ℝ => x ≤ 3]

example : boundedForm.data.rowCount = 2 := rfl
example : boundedForm.data.sense = .minimize := rfl
example : boundedForm.data.toProblem = boundedProblem := boundedForm.represents
example (x : ℝ) : (boundedForm.data.rows (0 : Fin 2)).predicate x ↔ 0 ≤ x := Iff.rfl
example (x : ℝ) : (boundedForm.data.rows (1 : Fin 2)).predicate x ↔ x ≤ 3 := Iff.rfl
example (x : ℝ) : (∀ i, (boundedForm.data.rows i).Holds x) ↔ boundedProblem.feasible x := by
  change boundedForm.data.toProblem.feasible x ↔ boundedProblem.feasible x
  rw [boundedForm.represents]

run_elab do
  let presentation ← presentationFor (← Affine.elaborate (← `(boundedProblem)))
  let real := Lean.mkConst ``Real
  for type in #[← mkAppM ``PartialOrder #[real], ← mkAppM ``AddCommMonoid #[real],
      ← mkAppM ``SMul #[real, real]] do
    withLocalDecl `foreign .instImplicit type fun _ => do
      discard <| requireForm presentation

def logForm : DCP.Form logProblem := max_dcp_form_for% logProblem

example : logForm.data.sense = .maximize := rfl
example : logForm.data.rowCount = 1 := rfl
example : logForm.data.toProblem = logProblem := logForm.represents
example : logForm.data.objective (-1) = Real.log (-1) :=
  congrArg (fun p : Problem ℝ ℝ => p.objective (-1)) logForm.represents

def minLogForm := dcp_form_for%
  (show Problem ℝ ℝ from ⟨fun x => -Real.log x, fun x => 1 ≤ x⟩)

def strictLogForm := max_dcp_form_for%
  (show Problem ℝ (OrderDual ℝ) from ⟨Real.log, fun x => 0 < x⟩)

def sqrtForm : DCP.Form sqrtProblem := max_dcp_form_for% sqrtProblem

example : (0 : ℝ) ∈ sqrtForm.data.domain := by
  apply sqrtForm.data.feasible_mem_domain 0
  change sqrtForm.data.toProblem.feasible 0
  rw [sqrtForm.represents]
  exact le_rfl

example : sqrtForm.data.objective 0 = 0 := by
  have h := congrArg (fun p : Problem ℝ ℝ => p.objective 0) sqrtForm.represents
  simpa [sqrtProblem] using h

private def entropy (x : ℝ) : ℝ := Real.negMulLog x

@[morew_dcp] private def entropyAtom : Atom (Set.Ici 0) .concave entropy where
  sound := Real.concaveOn_negMulLog

def entropyProblem : Problem ℝ (OrderDual ℝ) where
  objective := entropy
  feasible x := 0 ≤ x

def entropyForm : DCP.Form entropyProblem := max_dcp_form_for% entropyProblem

example : entropyForm.data.toProblem.feasible 0 := by
  rw [entropyForm.represents]
  exact le_rfl

example : entropyForm.data.objective 0 = 0 := by
  have h := congrArg (fun p : Problem ℝ ℝ => p.objective 0) entropyForm.represents
  simpa [entropyProblem, entropy] using h

def unrestrictedProblem : Problem ℝ ℝ where
  objective x := x ^ 2
  feasible _ := True

def emptyForm := dcp_form_rows% unrestrictedProblem using []
def trueRowForm := dcp_form_for% unrestrictedProblem
example : emptyForm.data.rowCount = 0 := rfl
example : trueRowForm.data.rowCount = 1 := rfl
example : emptyForm.data.toProblem = unrestrictedProblem := emptyForm.represents

def abstractSpaceForm (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] :=
  dcp_form_rows% (show Problem X ℝ from ⟨fun _ => 0, fun _ => True⟩) using []

def DecisionAlias (n : ℕ) := Fin n → ℝ

def aliasForm (n : ℕ) :=
  dcp_form_rows% (show Problem (DecisionAlias n) ℝ from ⟨fun _ => 0, fun _ => True⟩) using []

example (n : ℕ) : (aliasForm n).data.rowCount = 0 := rfl

run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ ℝ from ⟨id, fun x => x ≠ 0⟩))
  let presentation ← presentationFor source
  let .error error ← buildForm presentation
    | throwError "unsupported row was certified"
  unless ← isDefEq error.expression presentation.constraints[0]!.predicate do
    throwError "constraint failure did not identify its source predicate"

end

end MorewTest.DCP.Form
