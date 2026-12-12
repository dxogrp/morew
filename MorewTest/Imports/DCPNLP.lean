/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Reformulation.DCP
import Morew.Reformulation.NLP

assert_not_imported Morew.Reformulation.Conic

namespace MorewTest.Imports.DCPNLP
open Morew
noncomputable section

def source := problem (x : ℝ) minimize x subject to bound : |x| ≤ 1
reformulation certified : source := by dcp
reformulation smooth : certified := by nlp

example : IsDCP certified := certified.isDCP
example : IsSmoothNLP smooth := smooth.isSmoothNLP

end
end MorewTest.Imports.DCPNLP
