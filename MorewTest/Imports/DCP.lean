/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Reformulation.DCP

/-! The dedicated DCP command installs its atoms independently of other backends. -/

assert_not_imported Morew.Reformulation.Conic
assert_not_imported Morew.Reformulation.NLP
assert_not_imported Morew.Elab.Cone.Space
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

namespace MorewTest.Imports.DCP

open Morew
noncomputable section

def source := problem (x : ℝ) minimize Real.exp x subject to lower : 0 ≤ x

reformulation certified : source := by dcp

example : GlobalEquiv source certified := certified.equiv
example : IsDCP certified := certified.isDCP
example : certified.dcpForm.data.toProblem = certified := certified.dcpForm.represents

run_cmd do
  for backend in #[Elab.Rewrite.Registry.Target.conic, .nlp] do
    unless (← Lean.Elab.Command.liftCoreM <| Elab.Rewrite.Registry.entries backend).isEmpty do
      Lean.throwError "the DCP entry point installed another backend's rewrite rules"

end
end MorewTest.Imports.DCP
