/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Reformulation.Conic
import MorewTest.Reformulation.TerminalDCP

/-! Continue from imported DCP models and retain evidence used only by their forms. -/

namespace MorewTest.Reformulation.TerminalDCPImported

open Morew MorewTest.Reformulation.TerminalDCP
noncomputable section

reformulation solver : manualMin := by
  epigraph t
  conic

example : IsConic solver := solver.isConic
example : GlobalEquiv minimum solver := manualMin.equiv.trans solver.equiv
example (point : FeasiblePoint solver) :
    ((manualMin.equiv.trans solver.equiv).backward.map point).val = point.val.1 := rfl

reformulation recertifiedMaximum : manualMax := by dcp

example : recertifiedMaximum.dcpForm.data.sense = .maximize := rfl
example : recertifiedMaximum.dcpForm.data.toProblem = recertifiedMaximum :=
  recertifiedMaximum.dcpForm.represents

run_cmd do
  for name in #[``manualMax, ``recertifiedMaximum] do
    let type := (← Lean.getConstInfo name).type
    unless type.isAppOfArity ``Problem 2 && type.getAppArgs[1]!.isAppOfArity ``OrderDual 1 do
      Lean.throwError "maximization lost its OrderDual objective-value type in {name}"

section
variable (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f)

example : GlobalEquiv (functionObjective f) (certifiedObjective f) := certifiedObjective.equiv f
example : DCP.Form (certifiedObjective f) := certifiedObjective.dcpForm f hf
example : IsDCP (certifiedObjective f) := certifiedObjective.isDCP f hf

end

variable (predicate : ℝ → Prop) (offset : ℝ) (h : Convex ℝ {x | predicate x})

example : GlobalEquiv (parameterized predicate offset) (certifiedParameterized predicate offset) :=
  certifiedParameterized.equiv predicate offset
example : DCP.Form (certifiedParameterized predicate offset) :=
  certifiedParameterized.dcpForm predicate offset h
example : IsDCP (certifiedParameterized predicate offset) :=
  certifiedParameterized.isDCP predicate offset h

end
end MorewTest.Reformulation.TerminalDCPImported
