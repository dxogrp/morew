/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Reformulation.NLP
import Morew.Reformulation.DCP

assert_not_imported Morew.Reformulation.Conic

namespace MorewTest.Imports.NLPDCP
open Morew
noncomputable section

def source := problem (x : ℝ) minimize Real.exp x
reformulation smooth : source := by nlp
reformulation certified : smooth := by dcp

example : IsSmoothNLP smooth := smooth.isSmoothNLP
example : IsDCP certified := certified.isDCP

end
end MorewTest.Imports.NLPDCP
