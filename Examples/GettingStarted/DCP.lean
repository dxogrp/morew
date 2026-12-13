/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.DCP
public import Morew.Reformulation.Conic

/-!
# Disciplined convex programming

Minimize the convex function `|x - 2|` over `x ≥ 0`.
The `dcp` step certifies the objective and constraint of this problem and
preserves its formulation.

Use `dcp using cert` to supply an objective certificate. An indented
`at label using cert` clause certifies the entire named constraint.
-/

@[expose] public section

namespace Examples.GettingStarted.DCP

open Morew
noncomputable section

def original :=
  problem (x : ℝ)
    minimize |x - 2|
    subject to
      nonnegative : 0 ≤ x

reformulation convexModel : original := by
  dcp

example : convexModel.dcpForm.data.toProblem = convexModel := convexModel.dcpForm.represents
example : IsDCP convexModel := convexModel.isDCP

/-!
Start a new reformulation from the certified model. Introduce `t` with the
bound `|x - 2| ≤ t`, then convert the constraints to conic form.
-/

reformulation solverModel : convexModel := by
  epigraph t
  conic

#printp solverModel

example : IsConic solverModel := solverModel.isConic
example : GlobalEquiv original solverModel := convexModel.equiv.trans solverModel.equiv

end
end Examples.GettingStarted.DCP
