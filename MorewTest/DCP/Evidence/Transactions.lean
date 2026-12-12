/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import MorewTest.DCP.Evidence.Support

/-! Evidence and resource failures preserve caller state. -/

namespace MorewTest.DCP.Evidence

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP

-- Membership evidence also works when an exported pass follows an internal pass.
run_cmd Lean.Elab.Command.liftTermElabM <| withDeclNameForAuxNaming `MorewMembershipVisibility do
  let goal ← MorewTest.Affine.elaborate (← `((0 : ℕ) ∈ (Set.univ : Set ℕ)))
  withoutExporting (checkEvidenceExpr goal)
  withExporting (checkEvidenceExpr goal)

run_cmd Lean.Elab.Command.liftTermElabM do
  let hole ← mkFreshExprMVar (mkConst ``Real)
  let goal ← mkAppM ``LE.le #[← elabTerm (← `((0 : ℝ))) none, hole]
  let before ← getMCtx
  if (← Evidence.prove? goal).isSome then throwError "incomplete goal was accepted"
  MorewTest.assertExprMVarStateUnchanged before "incomplete DCP evidence"

-- A resource refusal and a missing premise have different meanings.
run_cmd Lean.Elab.Command.liftTermElabM do
  let goal ← elabTerm (← `((0 : ℝ) ≤ 1)) none
  let before ← getMCtx
  let .error .steps ← Evidence.Search.prove goal { charge := pure false }
    | throwError "expected evidence exhaustion"
  let .error .unavailable ← Evidence.Search.prove (mkConst ``False) {}
    | throwError "expected a missing fact"
  MorewTest.assertExprMVarStateUnchanged before "domain evidence limits"
  checkEvidenceExpr goal

end MorewTest.DCP.Evidence
