/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Evidence.Rules
public meta import Morew.Elab.DCP.Evidence.Context

/-! Prepare matrix-domain evidence from scoped guards and positive identity margins. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Search

open Lean Lean.Meta Qq

/-- Preserve matrix predicates as whole obligations, including their operation instances. -/
def isMatrixPredicate (type : Expr) : Bool :=
  type.isAppOf ``Matrix.IsSymm || type.isAppOf ``Matrix.PosSemidef || type.isAppOf ``Matrix.PosDef

/-- Match a PSD lower bound and return the scalar to check after specialization.
The sign remains a premise of the same scoped proof. -/
private def positiveMargin? (matrix premise : Expr) (fact : ScopedFact) :
    SearchM (Option (ScopedFact × Option Expr)) := do
  let bound ← withReducible <| whnfHeadPred (← Expr.reduceStructure premise.appArg!) fun e =>
    pure (!e.isAppOf ``HSub.hSub)
  unless bound.isAppOfArity ``HSub.hSub 6 do return none
  unless ← isDefEq bound.getAppArgs[4]! matrix do return none
  let some dimension ← Expr.squareRealMatrixDimension? (← inferType matrix) | return none
  let lower ← withReducible <| whnfHeadPred (← Expr.reduceStructure bound.appArg!) fun e =>
    pure (!e.isAppOf ``OfNat.ofNat && !e.isAppOf ``HSMul.hSMul)
  let unitMargin := q(fun (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) => P - 1)
  let expectedBound := unitMargin.beta #[dimension, matrix]
  unless ← canonical bound expectedBound 2 do return none
  if lower.isAppOf ``OfNat.ofNat then
    unless ← isDefEq lower expectedBound.appArg! do return none
    let proof ← mkAppM ``posDefOfUnitMargin #[matrix, fact.proof]
    return some ({ fact with proof }, none)
  unless lower.isAppOfArity ``HSMul.hSMul 6 do return none
  let epsilon : Q(ℝ) ← instantiateMVars lower.getAppArgs[4]!
  unless ← isDefEq (← inferType epsilon) q(ℝ) do return none
  let scale := q(fun (n : ℕ) (ε : ℝ) => ε • (1 : Matrix (Fin n) (Fin n) ℝ))
  let expected := scale.beta #[dimension, epsilon]
  unless (← canonical lower expected 2) && (← isDefEq lower expected) do return none
  let positive ← mkFreshExprMVar q(0 < $epsilon)
  let proof ← mkAppM ``Morew.Elab.Evidence.MatrixRules.posDefOfMargin
    #[matrix, epsilon, positive, fact.proof]
  return some ({ proof, pending := fact.pending.push positive }, some epsilon)

/-- Use a guard on the entire matrix before looking for symmetry of its parts.
The guard can be a membership proof whose predicate was exposed by reduction. -/
def matrixImplication? (goal premise : Expr) (fact : ScopedFact) :
    SearchM (Option (ScopedFact × Option Expr)) := do
  let matrix := goal.appArg!
  if goal.isAppOf ``Matrix.PosDef && premise.isAppOf ``Matrix.PosSemidef then
    return ← positiveMargin? matrix premise fact
  unless goal.isAppOf ``Matrix.IsSymm do return none
  let (bound, margin?) ← if premise.isAppOf ``Matrix.PosDef then
      unless ← isDefEq premise.appArg! matrix do return none
      pure (fact, none)
    else
      unless premise.isAppOf ``Matrix.PosSemidef do return none
      if ← isDefEq premise.appArg! matrix then
        let proof ← mkAppM ``isSymmOfPosSemidef #[matrix, fact.proof]
        return some ({ fact with proof }, none)
      let some bound ← positiveMargin? matrix premise fact | return none
      pure bound
  let psd ← mkAppM ``Matrix.PosDef.posSemidef #[bound.proof]
  let proof ← mkAppM ``isSymmOfPosSemidef #[matrix, psd]
  return some ({ bound with proof }, margin?)

end Morew.Elab.DCP.Evidence.Search
