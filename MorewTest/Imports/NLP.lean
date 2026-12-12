/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Reformulation.NLP

assert_not_imported Morew.Reformulation.DCP
assert_not_imported Morew.Elab.DCP.Registry
assert_not_imported Morew.Elab.Reformulation.DCP.Terminal
assert_not_imported Morew.Elab.Cone.Plan
assert_not_imported Morew.Elab.Cone.Terminal
assert_not_imported Morew.Elab.Conic.Objective
assert_not_imported Morew.Elab.Conic.Form
assert_not_imported Morew.Elab.Conic.Terminal
assert_not_imported Morew.Elab.QuadConic.Objective
assert_not_imported Morew.Elab.QuadConic.Form
assert_not_imported Morew.Elab.QuadConic.Terminal
assert_not_imported Morew.Elab.Cone.Rules
assert_not_imported Morew.Elab.Reformulation.Cone.Rewrite
assert_not_imported Morew.Elab.Reformulation.Cone.Terminal
assert_not_imported Morew.Elab.Reformulation.Conic.Terminal
assert_not_imported Morew.Elab.Reformulation.QuadConic.Terminal
assert_not_imported Morew.Elab.Reformulation.Cone.View
assert_not_imported Morew.QuadConic.Basic
assert_not_imported Morew.Conic.PSD.NuclearNorm
assert_not_imported Morew.Conic.PSD.LogDet

run_cmd do
  unless (Morew.Elab.Reformulation.viewAttribute.getValues (← Lean.getEnv)
      `presentation).length == 0 do
    Lean.throwError "unexpected selective-import presentation providers"

namespace MorewTest.Imports.NLP
open Morew
noncomputable section

def source := problem (x : ℝ) minimize x subject to bound : |x| ≤ 1
reformulation targeted : source := by nlp at bound
reformulation terminal : targeted := by nlp
example : GlobalEquiv source terminal := targeted.equiv.trans terminal.equiv
example : IsSmoothNLP terminal := terminal.isSmoothNLP
example : terminal.nlpForm.data.toProblem = terminal := terminal.nlpForm.represents

run_cmd do
  let rules ← Lean.Elab.Command.liftCoreM <| Elab.Rewrite.Registry.entries .nlp
  unless rules.any (·.declaration == ``Rewrite.absEpigraph) do
    Lean.throwError "the selective entry point did not install its default exact rules"
  unless (← Lean.Elab.Command.liftCoreM <| Elab.Rewrite.Registry.entries .conic).isEmpty do
    Lean.throwError "the selective entry point installed the other backend's rules"

/-- error: reformulation step is unavailable; import Morew.Reformulation.Conic -/
#guard_msgs in
reformulation missingTerminal : source := by conic
/-- error: reformulation step is unavailable; import Morew.Reformulation.Conic -/
#guard_msgs in
reformulation missingTargeted : source := by conic at bound
/-- error: reformulation step is unavailable; import Morew.Reformulation.Conic -/
#guard_msgs in
reformulation missingQuadratic : source := by qconic
/-- error: reformulation step is unavailable; import Morew.Reformulation.DCP -/
#guard_msgs in
reformulation missingDCP : source := by dcp
assert_not_exists missingTerminal missingTargeted missingQuadratic missingDCP
end
end MorewTest.Imports.NLP
