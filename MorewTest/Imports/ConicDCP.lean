/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Reformulation.Conic
import Morew.Reformulation.DCP

assert_not_imported Morew.Reformulation.NLP

namespace MorewTest.Imports.ConicDCP
open Morew
noncomputable section

def source := problem (x : ℝ) minimize (x - 1) ^ 2
reformulation quadratic : source := by qconic
reformulation certified : quadratic := by dcp

example : IsQuadConic quadratic := quadratic.isQuadConic
example : IsDCP certified := certified.isDCP

end
end MorewTest.Imports.ConicDCP
