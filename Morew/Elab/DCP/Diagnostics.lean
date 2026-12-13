/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Rules
public meta import Morew.Elab.DCP.Expression
public meta import Morew.Elab.DCP.Match

/-! Rank failures by the source obligation and retain finite binder information. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

namespace Check

/-- Identify the specific missing atom domain obligation. -/
def domainEvidenceTag : Name := `morew.dcp.domainEvidence
/-- Identify matrix affine input errors. -/
def matrixAffineTag : Name := `morew.dcp.matrixAffine
private def constantInputPremiseTag : Name := `morew.dcp.constantInputPremise
private def scalarSignTag : Name := `morew.dcp.scalarSign
private def curvatureTag : Name := `morew.dcp.curvature
private def operandTag : Name := `morew.dcp.operand
private def argumentTag : Name := `morew.dcp.argument

private def curvatureName : Curvature → String
  | .constant => "constant"
  | .affine => "affine"
  | .convex => "convex"
  | .concave => "concave"

/-- Report curvature only after matching the complete typed application. -/
meta def rejectCurvature (body : Expr) (required actual : Curvature) : CheckM α :=
  reject body (.tagged curvatureTag m!"expected {curvatureName required} curvature, \
    but the matched rule proves {curvatureName actual} curvature")

/-- The final affine probe can fail on a sibling already certified by a nonlinear rule. -/
meta def markOperandFailure (body : Expr) (error : Expr.Error) : Expr.Error :=
  if error.expression == body then error else
    { error with reason := .tagged operandTag error.reason }

/-- Record how many arguments this composition checked before failing. -/
meta def argumentFailure (checked : Nat) (error : Expr.Error) : Expr.Error :=
  if checked == 0 then error else
    { error with reason := .tagged (.num argumentTag checked) error.reason }

private def checkedArguments (error : Expr.Error) : Nat :=
  match error.reason with
  | .tagged (.num tag n) _ => if tag == argumentTag then n else 0
  | _ => 0

/-- Argument positions only compare alternatives for the same application. -/
meta def clearArgumentFailure (error : Expr.Error) : Expr.Error :=
  match error.reason with
  | .tagged (.num tag _) reason => if tag == argumentTag then { error with reason } else error
  | _ => error

/-- Record a sign obligation from a scaling rule after its unsigned fallback fails. -/
meta def scalarSignFailure (expression : Expr) (reason : MessageData) : MetaM Expr.Error :=
  return { expression, reason := .tagged scalarSignTag (← addMessageContext reason) }

/-- Record that a missing premise arose before an incompatible atom's input was
shown to be constant. -/
meta def markConstantInputPremise (error : Expr.Error) : Expr.Error :=
  if Match.isMissingPremise error.reason then
    { error with reason := .tagged constantInputPremiseTag error.reason }
  else error

private def evidencePriority (error : Expr.Error) : Nat :=
  if error.reason.hasTag (· == matrixAffineTag) then 6
  else if error.reason.hasTag (· == domainEvidenceTag) then 5
  else if error.reason.hasTag (· == constantInputPremiseTag) then 1
  else if Match.isMissingPremise error.reason then 4
  else if error.reason.hasTag (· == scalarSignTag) then 3
  else if error.reason.hasTag (· == curvatureTag) then 2
  else if error.reason.hasTag (· == operandTag) then 1
  else 0

/-- Prefer concrete evidence obligations across recognition alternatives. -/
meta def preferEvidenceFailure (preferred other : Expr.Error) : Expr.Error :=
  let a := evidencePriority preferred
  let b := evidencePriority other
  -- Among structural failures, prefer the rule that certified more inputs.
  -- Concrete evidence obligations still take precedence.
  if a ≤ 2 && b ≤ 2 && checkedArguments preferred != checkedArguments other then
    if checkedArguments other > checkedArguments preferred then other else preferred
  else if b > a then other else preferred

/-- Retain a symbolic premise for the same operand. Domain obligations can have
different targets even for the same operand, so keep the concrete obligation. -/
meta def preferUniformEvidenceFailure (uniform specialized : Expr.Error) : Expr.Error :=
  let sameTag (tag : Name) :=
    uniform.reason.hasTag (· == tag) && specialized.reason.hasTag (· == tag)
  if sameTag scalarSignTag || sameTag matrixAffineTag ||
      (Match.isMissingPremise uniform.reason && Match.isMissingPremise specialized.reason) then
    uniform
  else specialized

/-- Retain the indices and support assumptions in scope at the failing occurrence. -/
meta def describeCondition (condition : Expr) : MetaM MessageData := do
  let mut context := m!""
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if condition.containsFVar decl.fvarId then
      context := context ++ m!"\n  {decl.toExpr} : {decl.type}"
    else
      let premise ← exposeMembership decl.type
      unless ← isFinsetMembership premise do continue
      let i := premise.appArg!
      if i.isFVar && condition.containsFVar i.fvarId! then
        context := context ++ m!"\n  {decl.type}"
  return m!"{condition}{context}"

/-- Tell the user which condition needs an independent domain certificate. -/
def missingDomainEvidence (obligation : MessageData) (supplied : Bool) : MessageData :=
  let message := m!"missing domain evidence: {obligation}\n\n"
  if supplied then
    message ++ m!"DCP could not establish this condition from the supplied evaluation domain and guards."
  else
    message ++ m!"Automatic domain inference could not establish this condition.\n\n\
      Supply a certified evaluation domain with\n  dcp (domain := ...)"

end Check

end Morew.Elab.DCP
