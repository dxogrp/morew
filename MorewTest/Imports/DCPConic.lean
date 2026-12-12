/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Reformulation.DCP
import Morew.Reformulation.Conic

assert_not_imported Morew.Reformulation.NLP

namespace MorewTest.Imports.DCPConic
open Morew
noncomputable section

def source := problem (x : ℝ) minimize |x|
reformulation certified : source := by dcp
reformulation solver : certified := by
  epigraph t
  conic

example : IsDCP certified := certified.isDCP
example : IsConic solver := solver.isConic

end
end MorewTest.Imports.DCPConic
