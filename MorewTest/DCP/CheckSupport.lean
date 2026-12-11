/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import MorewTest.ElabSupport
public import Morew.Elab.DCP.Check

/-! Shared assertions for DCP expression certificates and rejected inputs. -/

public meta section

namespace MorewTest.DCP.Check

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open Morew.DCP (Curvature)

private def curvatureExpr : Curvature → Expr
  | .constant => Lean.mkConst ``Curvature.constant
  | .affine => Lean.mkConst ``Curvature.affine
  | .convex => Lean.mkConst ``Curvature.convex
  | .concave => Lean.mkConst ``Curvature.concave

/-- Construct the full evaluation domain using the source's actual input type. -/
def univDomain (source : Expr) : MetaM DomainContext := do
  let .forallE _ input _ _ ← whnf (← inferType source)
    | throwError "expected a source function"
  return {
    domain := ← mkAppOptM ``Set.univ #[some input]
    convexity := ← mkAppOptM ``convex_univ
      #[some (Lean.mkConst ``Real), some input, none, none, none, none] }

/-- Check a complete derivation of the exact source, domain, and requested curvature. -/
def checkCertificate (source : Expr) (domain : DomainContext) (required : Curvature)
    (certificate : Expr) : MetaM Unit := do
  checkCompleteWithKernel certificate "DCP analysis returned an incomplete certificate"
  let expected ← mkAppM ``Morew.DCP.Derivation
    #[domain.domain, curvatureExpr required, source]
  unless ← isDefEq (← inferType certificate) expected do
    throwError "DCP certificate changed the original source, evaluation domain, or curvature"

/-- Check success or failure and preserve all caller expression metavariables. -/
def check (source : Expr) (domain : DomainContext) (required : Curvature)
    (success : Bool := true) (config? : Option Morew.Elab.DCP.Config := none)
    (evidence : EvidenceProvider := {}) (selection? : Option AtomSelection := none) :
    MetaM Unit := do
  let before ← getMCtx
  let result ← derive source domain required config? evidence selection?
  assertExprMVarStateUnchanged before "DCP expression analysis"
  match result with
  | .ok certificate =>
    unless success do throwError "unsupported DCP expression was certified: {source}"
    checkCertificate source domain required certificate
  | .error error =>
    if success then throwError "expected DCP certificate for {source}\n{error.reason}"
    if (← error.reason.toString).isEmpty then
      throwError "DCP rejection has no explanation"

/-- Check an expression after opening its independent leading parameters. -/
def assertDCP (term : TSyntax `term) (required : Curvature)
    (parameterCount : Nat := 0) : TermElabM Unit := do
  let expression ← MorewTest.Affine.elaborate term
  lambdaBoundedTelescope expression parameterCount fun _ source => do
    check source (← univDomain source) required

/-- Reject an unsupported expression after opening independent leading parameters. -/
def assertRejected (term : TSyntax `term) (required : Curvature)
    (parameterCount : Nat := 0) : TermElabM Unit := do
  let expression ← MorewTest.Affine.elaborate term
  lambdaBoundedTelescope expression parameterCount fun _ source => do
    check source (← univDomain source) required false

/-- Check an explicitly supplied convex evaluation domain. -/
def assertDCPOn (term domain convexity : TSyntax `term) (required : Curvature) :
    TermElabM Unit := do
  let source ← MorewTest.Affine.elaborate term
  let domain ← MorewTest.Affine.elaborate domain
  let convexity ← MorewTest.Affine.elaborate convexity
  check source { domain, convexity } required

/-- Check a source on its full domain with helper expansion disabled. -/
def withoutExpansion (term : TSyntax `term) (required : Curvature)
    (success : Bool := true)
    (selection? : Option Morew.Elab.DCP.AtomSelection := none) : TermElabM Unit := do
  let source ← MorewTest.Affine.elaborate term
  check source (← univDomain source) required success
    (some { maxExpansionDepth := 0 }) (selection? := selection?)

/-- Check a source on a supplied domain with helper expansion disabled. -/
def onWithoutExpansion (term domain convexity : TSyntax `term)
    (required : Curvature) (success : Bool := true)
    (selection? : Option Morew.Elab.DCP.AtomSelection := none) : TermElabM Unit := do
  let source ← MorewTest.Affine.elaborate term
  let domain ← MorewTest.Affine.elaborate domain
  let convexity ← MorewTest.Affine.elaborate convexity
  check source { domain, convexity } required success
    (some { maxExpansionDepth := 0 }) (selection? := selection?)

end MorewTest.DCP.Check
