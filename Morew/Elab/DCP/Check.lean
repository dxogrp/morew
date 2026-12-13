/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Rules
public meta import Morew.Elab.DCP.Analysis

/-! Validate DCP input, analyze its typed expression, and check the reconstructed proof. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Check
open Morew.DCP (Curvature)

/-- Prove a domain obligation using the same evidence and resource limits as derivation. -/
meta def AnalysisContext.proveWithReason (session : AnalysisContext) (domain : DomainContext)
    (goal : Expr) (facts : Array Expr := #[]) (point? : Option Expr := none) :
    MetaM (Except Evidence.Failure Expr) := do
  proveEvidence (← Check.Context.create session domain) goal facts (point? := point?)

/-- Prove a domain obligation, leaving proof failures unreported. -/
meta def AnalysisContext.prove (session : AnalysisContext) (domain : DomainContext)
    (goal : Expr) (facts : Array Expr := #[]) : MetaM (Option Expr) :=
  return (← session.proveWithReason domain goal facts).toOption

private meta def AnalysisContext.deriveCore (session : AnalysisContext) (source : Expr)
    (prepared : PreparedDomain) (required : Curvature) (selection? : Option AtomSelection) :
    CheckM Expr := do
  let type ← whnf (← inferType source)
  let .forallE _ input output _ := type | throwError "expected a real-valued function"
  unless (← isDefEq input prepared.input) && (← isDefEq output (mkConst ``Real)) do
    throwError "expected a real-valued function on the prepared decision space"
  let ctx ← Check.Context.create session prepared.domain
  let instances := ((← Expr.sourceFiniteInstancesSyntax source) ++
    (← session.finiteInstances prepared.domain.domain)).toList.eraseDups
  let result ← prepared.withAlgebra do
    withInstances `_dcpFinite instances do
      withLocalDeclD `point prepared.input fun point => do
        let summary ← analyze ctx point (mkApp source point) required selection?
        summary.derivation.build
  -- Let the kernel compare the derivation with its exact source. The meta
  -- unifier may otherwise enumerate a projected finite sum during reduction.
  let expected ← prepared.derivationType source required
  let result ← mkExpectedTypeHint (← instantiateMVars result) expected
  unless ← Morew.Elab.Evidence.complete result do
    throwError "DCP analysis returned incomplete evidence"
  checkWithKernel result
  return result

/-- Check another source on an already validated domain and algebra. -/
meta def AnalysisContext.derivePrepared (session : AnalysisContext) (source : Expr)
    (prepared : PreparedDomain) (required : Curvature) : MetaM (Except Expr.Error Expr) :=
  runDerivation session source do
    unless ← Morew.Elab.Evidence.complete source do
      reject source "the source contains unresolved terms or proof placeholders"
    session.deriveCore source prepared required none

/-- Derive the exact source while retaining this analysis's accounting across attempts. -/
meta def AnalysisContext.derive (session : AnalysisContext) (source : Expr)
    (domain : DomainContext) (required : Curvature)
    (selection? : Option AtomSelection := none) : MetaM (Except Expr.Error Expr) :=
  runDerivation session source do
    let prepared ← ExceptT.mk (prepareDomain source domain)
    session.deriveCore source prepared required selection?

/-- Produce a kernel-checked derivation for the exact original function. No domain
inference or constraint insertion occurs. Explicit atom selection never falls back. -/
meta def derive (source : Expr) (domain : DomainContext) (required : Curvature)
    (config? : Option Config := none)
    (selection? : Option AtomSelection := none) : MetaM (Except Expr.Error Expr) := do
  let session ← AnalysisContext.create config?
  try session.derive source domain required selection?
  finally session.traceWork

end Morew.Elab.DCP
