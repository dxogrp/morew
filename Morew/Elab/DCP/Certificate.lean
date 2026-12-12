/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Rules
public meta import Morew.Elab.DCP.Expression

/-! Reconstruct only the chosen DCP derivation, in its original binder scope. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

namespace Check

/-- Read a concrete curvature from its checked expression. -/
meta def readCurvature (value : Expr) : MetaM (Option Curvature) := do
  let value ← whnf value
  if value.isConstOf ``Curvature.constant then return some .constant
  if value.isConstOf ``Curvature.affine then return some .affine
  if value.isConstOf ``Curvature.convex then return some .convex
  if value.isConstOf ``Curvature.concave then return some .concave
  return none

/-- Construct an available weakening between two curvatures. -/
meta def weakening? (source target : Curvature) : MetaM (Option Expr) := do
  if source == target then return some (← mkAppM ``Morew.DCP.Curvature.WeakensTo.refl
    #[curvatureExpr source])
  match source, target with
  | .constant, .affine => return some (mkConst ``Morew.DCP.Curvature.WeakensTo.constantAffine)
  | .affine, .convex => return some (mkConst ``Morew.DCP.Curvature.WeakensTo.affineConvex)
  | .affine, .concave => return some (mkConst ``Morew.DCP.Curvature.WeakensTo.affineConcave)
  | .constant, .convex | .constant, .concave =>
    let tail := if target == .convex then ``Morew.DCP.Curvature.WeakensTo.affineConvex
      else ``Morew.DCP.Curvature.WeakensTo.affineConcave
    return some (← mkAppM ``Morew.DCP.Curvature.WeakensTo.trans
      #[mkConst ``Morew.DCP.Curvature.WeakensTo.constantAffine, mkConst tail])
  | _, _ => return none

/-- Validate a complete certificate against its exact typed source and domain. -/
private meta def validate (ctx : Context) (point body certificate : Expr)
    (required : Curvature) (operandCount? : Option Nat := none) : CheckM Expr := do
  let certificate ← instantiateMVars certificate
  let type ← whnf (← inferType certificate)
  unless type.isAppOf ``Morew.DCP.Derivation do reject body "invalid derivation type"
  let args := type.getAppArgs
  let source := args.back!
  if let some count := operandCount? then
    let expected ← Expr.reduceStructure (mkApp source point)
    unless (← Expr.operationPrefixMismatch? body expected count).isNone do
      reject body "unsupported operation instance"
  let some actual ← readCurvature args[args.size - 2]!
    | reject body "unresolved curvature"
  let some weakening ← weakening? actual required
    | reject body m!"the rule does not establish the requested curvature"
  let result ← if actual == required then pure certificate
    else mkAppM ``Morew.DCP.Derivation.weaken #[certificate, weakening]
  let source ← mkLambdaFVars #[point] body
  let expected ← mkAppM ``Morew.DCP.Derivation
    #[ctx.domain.domain, curvatureExpr required, source]
  unless ← isDefEq (← inferType result) expected do
    reject body "the derivation does not describe the original typed function on the supplied domain"
  let result ← instantiateMVars result
  unless ← Morew.Elab.Evidence.complete result do
    reject body "the derivation contains unresolved evidence"
  return result

/-- Suspend a construction in its exact local context. Shared children
are materialized once, even when a parent uses the same argument twice. -/
meta def deferProof (build : CheckM Expr) : MetaM Certificate := do
  let lctx ← getLCtx
  let instances ← getLocalInstances
  let value ← IO.mkRef (none : Option Expr)
  return { build := do
    if let some proof ← value.get then return proof
    let proof ← withLCtx lctx instances build
    value.set (some proof)
    return proof }

/-- Apply the selected theorem to checked data and child certificates. -/
meta def application (name : Name) (args : Array (Expr ⊕ Certificate)) : Certificate :=
  { build := do
    let values ← args.mapM fun arg => match arg with
      | .inl value => pure value
      | .inr child => child.build
    mkAppM name values }

/-- Close a child proof over a sum index or support hypothesis. -/
meta def abstractProof (binder : Expr) (child : Certificate) : MetaM Certificate :=
  deferProof do mkLambdaFVars #[binder] (← child.build)

/-- Validate the selected application on the exact input and evaluation domain.
A failed reconstruction is final and never triggers another analysis pass. -/
meta def finish (ctx : Context) (point body : Expr) (proof : Certificate)
    (required : Curvature) (operandCount? : Option Nat := none) : MetaM Certificate :=
  deferProof do validate ctx point body (← proof.build) required operandCount?

end Check

end Morew.Elab.DCP
