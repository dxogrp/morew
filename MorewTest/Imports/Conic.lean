/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Reformulation.Conic

assert_not_imported Morew.Reformulation.DCP
assert_not_imported Morew.Elab.DCP.Registry
assert_not_imported Morew.Elab.Reformulation.DCP.Terminal
assert_not_imported Morew.Elab.NLP.Rewrite
assert_not_imported Morew.Elab.NLP.Terminal
assert_not_imported Morew.Elab.NLP.Rules
assert_not_imported Morew.Elab.Reformulation.NLP.Rewrite
assert_not_imported Morew.Elab.Reformulation.NLP.Terminal

run_cmd do
  unless (Morew.Elab.Reformulation.viewAttribute.getValues (← Lean.getEnv)
      `presentation).length == 1 do
    Lean.throwError "unexpected selective-import presentation providers"

namespace MorewTest.Imports.Conic
open Morew
noncomputable section

-- The cone namespace still exposes the decision space eliminators and injectivity lemma.
open Elab.Cone.Space in
example {X : Type*} (d e : Domain X) (h : d = e) : d.algebra = e.algebra := by
  cases d using Domain.casesOn
  induction e using Domain.rec
  exact Domain.mk.inj h

def source := problem (x : ℝ) minimize x subject to bound : |x| ≤ 1
reformulation targeted : source := by conic at bound
reformulation terminal : targeted := by conic
example : GlobalEquiv source terminal := targeted.equiv.trans terminal.equiv
example : IsConic terminal := terminal.isConic
example : terminal.conicForm.data.toProblem = terminal := terminal.conicForm.represents

run_cmd do
  let rules ← Lean.Elab.Command.liftCoreM <| Elab.Rewrite.Registry.entries .conic
  unless (rules.filter (·.declaration == ``Rewrite.absEpigraph)).size == 1 do
    Lean.throwError "the selective entry point did not install its default exact rules"
  unless (← Lean.Elab.Command.liftCoreM <| Elab.Rewrite.Registry.entries .nlp).isEmpty do
    Lean.throwError "the selective entry point installed the other backend's rules"

/-- error: reformulation step is unavailable; import Morew.Reformulation.NLP -/
#guard_msgs in
reformulation missingTerminal : source := by nlp
/-- error: reformulation step is unavailable; import Morew.Reformulation.NLP -/
#guard_msgs in
reformulation missingTargeted : source := by nlp at bound
/-- error: reformulation step is unavailable; import Morew.Reformulation.DCP -/
#guard_msgs in
reformulation missingDCP : source := by dcp
assert_not_exists missingTerminal missingTargeted missingDCP

def quadraticSource := problem (x : ℝ) minimize (x - 1) ^ 2 subject to bound : |x| ≤ 2
reformulation quadraticTargeted : quadraticSource := by conic at bound
reformulation quadratic : quadraticTargeted := by qconic
example : IsQuadConic quadratic := quadratic.isQuadConic
example : GlobalEquiv quadraticSource quadratic := quadraticTargeted.equiv.trans quadratic.equiv
example : quadratic.quadConicForm.data.toProblem = quadratic := quadratic.quadConicForm.represents
example : quadratic.quadConicForm.data.sense = .minimize := rfl
end
end MorewTest.Imports.Conic
