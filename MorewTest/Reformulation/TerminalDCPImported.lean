/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Reformulation.Conic
import MorewTest.DCP.Registry.Source
import MorewTest.DiagnosticsSupport
import MorewTest.Reformulation.TerminalDCP.Basic
import MorewTest.Reformulation.TerminalDCP.Matrix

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

reformulation fractionSolver : certifiedMatrixFraction := by
  epigraph t
  conic

example : IsConic fractionSolver := fractionSolver.isConic
example : GlobalEquiv matrixFraction fractionSolver :=
  certifiedMatrixFraction.equiv.trans fractionSolver.equiv

reformulation recertifiedMaximum : manualMax := by dcp

reformulation renamedMaximum : manualMax := by
  rename upper to cap
  dcp using logCert at cap using upperCert 3

example : recertifiedMaximum.dcpForm.data.sense = .maximize := rfl
example : recertifiedMaximum.dcpForm.data.toProblem = recertifiedMaximum :=
  recertifiedMaximum.dcpForm.represents
example : renamedMaximum.dcpForm.data.toProblem = manualMax := renamedMaximum.dcpForm.represents

run_cmd do
  for name in #[``manualMax, ``recertifiedMaximum] do
    let type := (← Lean.getConstInfo name).type
    unless type.isAppOfArity ``Problem 2 && type.getAppArgs[1]!.isAppOfArity ``OrderDual 1 do
      Lean.throwError "maximization lost its OrderDual objective-value type in {name}"

section
open MorewTest.DCP.Registry.Source
variable (ε : ℝ) (hε : 0 < ε)

-- Require the scoped atom even though the penalty has an elementary definition.
attribute [local irreducible] shiftedExp
attribute [-morew_dcp] shifted

#guard_error_fragments ["objective", "shiftedExp"] in
include hε in
reformulation penalized : (regularizedFraction (shiftedExp 1) ε) certificate penalizedEquiv := by
  dcp

assert_not_exists penalized penalized.equiv penalizedEquiv penalized.dcpForm penalized.isDCP

open scoped MorewTest.DCP.Registry.Source.Scoped in
include hε in
reformulation penalized : (regularizedFraction (shiftedExp 1) ε) certificate penalizedEquiv := by
  dcp

example : GlobalEquiv (regularizedFraction (shiftedExp 1) ε) (penalized ε) := penalizedEquiv ε
example : IsDCP (penalized ε) := penalized.isDCP ε hε
example : (penalized.dcpForm ε hε).data.toProblem = regularizedFraction (shiftedExp 1) ε :=
  (penalized.dcpForm ε hε).represents
example (x : Fin 2 → ℝ) (P : SymmMatrix 2) (t : ℝ) :
    ((penalized.dcpForm ε hε).data.rows (1 : Fin 2)).predicate ((x, P), t) ↔
      (P.toMatrix + 1 - ε • 1).PosSemidef := Iff.rfl

end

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
