/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.DCP

/-! Mathematical DCP certificates are available without automatic analysis or commands. -/

assert_not_imported Morew.Elab.DCP.Check
assert_not_imported Morew.Elab.DCP.Registry
assert_not_imported Morew.Elab.Rewrite.Registry
assert_not_imported Morew.Elab.Reformulation.Command
assert_not_imported Morew.Elab.Reformulation.Registry
assert_not_imported Morew.Reformulation.Basic
assert_not_imported Morew.Reformulation.Conic
assert_not_imported Morew.Reformulation.NLP
assert_not_imported Morew.Elab.Cone.Rules
assert_not_imported Morew.Elab.Cone.Terminal
assert_not_imported Morew.Elab.Conic.Form
assert_not_imported Morew.Elab.Conic.Terminal
assert_not_imported Morew.Elab.QuadConic.Form
assert_not_imported Morew.Elab.QuadConic.Terminal
assert_not_imported Morew.Elab.NLP.Rules
assert_not_imported Morew.Elab.NLP.Terminal
assert_not_imported Morew.Conic.PSD.NuclearNorm
assert_not_imported Morew.Conic.PSD.LogDet

namespace MorewTest.Imports.DCPSemantic

noncomputable example : Morew.DCP.Derivation (Set.univ : Set ℝ) .convex Real.exp :=
  .atom Morew.DCP.Atoms.exp

example {n : ℕ} (hn : 0 < n) :
    ConcaveOn ℝ {P : Matrix (Fin n) (Fin n) ℝ | P.PosDef} Morew.Fn.logDet :=
  (Morew.DCP.Atoms.logDet hn).sound

example {m n : ℕ} : ConvexOn ℝ Set.univ (Morew.Fn.normNuc (m := m) (n := n)) :=
  Morew.DCP.Atoms.normNuc.sound

end MorewTest.Imports.DCPSemantic
