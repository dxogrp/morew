/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Evidence
public import MorewTest.ElabSupport

/-! Shared assertions for DCP evidence tests. -/

public meta section

namespace MorewTest.DCP.Evidence

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP

/-- Check exact evidence and preserve the caller's expression metavariables. -/
def checkEvidenceExpr (goal : Expr) (success : Bool := true)
    (facts : Array Expr := #[]) (maxSteps : Nat := 4096) : MetaM Unit := do
  let before ← getMCtx
  let proof? ← Evidence.prove? goal facts (maxSteps := maxSteps)
  MorewTest.assertExprMVarStateUnchanged before "DCP evidence"
  match proof?, success with
  | some proof, true =>
    MorewTest.checkCompleteWithKernel proof "incomplete DCP evidence"
    unless ← isDefEq (← inferType proof) goal do
      throwError "DCP evidence proves the wrong proposition"
  | none, false => pure ()
  | some _, false => throwError "unexpected evidence for {goal}"
  | none, true => throwError "missing evidence for {goal}"

/-- Elaborate an evidence goal under its binders and check the result. -/
def checkEvidence (term : TSyntax `term) (success : Bool := true)
    (facts : Array Expr := #[]) (maxSteps : Nat := 4096) : TermElabM Unit := do
  let expression ← MorewTest.Affine.elaborate term
  lambdaTelescope expression fun _ goal => checkEvidenceExpr goal success facts maxSteps

end MorewTest.DCP.Evidence
