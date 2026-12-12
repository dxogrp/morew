/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Elab.DCP.Form

/-! DCP form analysis works independently of reformulation commands and other backends. -/

assert_not_imported Morew.Elab.Reformulation.Command
assert_not_imported Morew.Elab.Reformulation.Registry
assert_not_imported Morew.Reformulation.Basic
assert_not_imported Morew.Reformulation.Conic
assert_not_imported Morew.Reformulation.NLP
assert_not_imported Morew.Elab.Cone.Space
assert_not_imported Morew.Elab.Cone.Symmetry
assert_not_imported Morew.Elab.Cone.MatrixDomain
assert_not_imported Morew.Elab.Cone.Plan
assert_not_imported Morew.Elab.Cone.Rules
assert_not_imported Morew.Elab.Cone.Terminal
assert_not_imported Morew.Elab.Conic.Objective
assert_not_imported Morew.Elab.Conic.Form
assert_not_imported Morew.Elab.Conic.Terminal
assert_not_imported Morew.Elab.QuadConic.Objective
assert_not_imported Morew.Elab.QuadConic.Form
assert_not_imported Morew.Elab.QuadConic.Terminal
assert_not_imported Morew.Elab.NLP.Rules
assert_not_imported Morew.Elab.NLP.Smooth
assert_not_imported Morew.Elab.NLP.Form
assert_not_imported Morew.Elab.NLP.Terminal
assert_not_imported Morew.Elab.Reformulation.Cone.Rewrite
assert_not_imported Morew.Elab.Reformulation.Cone.View
assert_not_imported Morew.Elab.Reformulation.Cone.Terminal
assert_not_imported Morew.Elab.Reformulation.Conic.Terminal
assert_not_imported Morew.Elab.Reformulation.QuadConic.Terminal
assert_not_imported Morew.Elab.Reformulation.NLP.Rewrite
assert_not_imported Morew.Elab.Reformulation.NLP.Terminal
assert_not_imported Morew.Conic.PSD.NuclearNorm
assert_not_imported Morew.Conic.PSD.LogDet

namespace MorewTest.Imports.DCPBackend

open Lean Lean.Meta Lean.Elab Lean.Elab.Term
open Morew Morew.Elab

run_cmd do
  for backend in #[Rewrite.Registry.Target.conic, .nlp] do
    unless (← Command.liftCoreM <| Rewrite.Registry.entries backend).isEmpty do
      throwError "DCP analysis installed another backend's rewrite rules"

run_elab do
  let objective ← elabTerm (← `(fun x : ℝ => Real.exp x)) none
  let bound ← elabTerm (← `(fun x : ℝ => 0 ≤ x)) none
  synthesizeSyntheticMVarsNoPostponing
  let real := Lean.mkConst ``Real
  let presentation : Reformulation.PresentationState := {
    sense := .minimize, domainType := real, valueType := real
    binders := #[{ name := `x, type := real }]
    objective := ← instantiateMVars objective
    constraints := #[{ name := `bound, predicate := ← instantiateMVars bound }] }
  let .ok form ← DCP.buildForm presentation
    | throwError "DCP form analysis failed with its standalone import"
  if form.hasMVar || form.hasSorry then throwError "DCP form contains incomplete evidence"
  let expected ← mkAppM ``Morew.DCP.Form #[← presentation.canonicalProblem]
  unless ← isDefEq (← inferType form) expected do
    throwError "DCP form changed its source problem"
  checkWithKernel form

end MorewTest.Imports.DCPBackend
