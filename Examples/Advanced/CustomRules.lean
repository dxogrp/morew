/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.Conic
public import Morew.Reformulation.DCP
public import Morew.Reformulation.NLP

/-!
# Registering custom rules

`@[morew_conic]` and `@[morew_nlp]` register representations for automatic
selection. A representation is a `def` and may carry both attributes.
`@[morew_dcp]` registers an atom for convexity verification.
-/

@[expose] public section

namespace Examples.Advanced.CustomRules

open Morew
noncomputable section

def absoluteDeviation (center x : ℝ) : ℝ := |x - center|

@[morew_conic, morew_nlp]
def absoluteDeviationEpigraph (center : ℝ) :
    EpigraphRepr (absoluteDeviation center) where
  Auxiliary := Unit -- No auxiliary optimization variable.
  target x t _ := x - center ≤ t ∧ -(x - center) ≤ t
  source_iff_exists x t := Rewrite.absEpigraph.source_iff_exists (x - center) t

def fitting (center : ℝ) :=
  problem (x t : ℝ)
    minimize t
    subject to
      deviation : absoluteDeviation center x ≤ t

section

variable (center : ℝ)

-- `conic at` selects the registered rule and infers `center`.
reformulation conicRows : (fitting center) := by
  conic at deviation

/-! The bound is replaced by `x - center ≤ t` and `-(x - center) ≤ t`. -/
#printp conicRows
example : GlobalEquiv (fitting center) (conicRows center) :=
  conicRows.equiv center

-- `nlp` applies the registered rule and certifies smoothness.
reformulation smooth : (fitting center) := by
  nlp

#printp smooth
example : GlobalEquiv (fitting center) (smooth center) := smooth.equiv center
example : (smooth.nlpForm center).data.toProblem = smooth center :=
  (smooth.nlpForm center).represents
example : IsSmoothNLP (smooth center) := smooth.isSmoothNLP center

-- `using` selects a rule explicitly and infers its parameters.
reformulation selected : (fitting center) := by
  conic at deviation using absoluteDeviationEpigraph
  conic

example : GlobalEquiv (fitting center) (selected center) :=
  selected.equiv center
example : IsConic (selected center) := selected.isConic center

#printp selected

end

-- The equation `y = |x|` is equivalent to `0 ≤ y` and `y² = x²`.
-- Register this graph formula for smooth NLP reformulations.
@[morew_nlp]
def absoluteGraph : GraphRepr (fun x : ℝ => |x|) where
  Auxiliary := Unit
  target x y _ := 0 ≤ y ∧ y ^ 2 = x ^ 2
  source_iff_exists x y := by
    simp only [exists_const]
    constructor
    · rintro rfl
      exact ⟨abs_nonneg x, sq_abs x⟩
    · rintro ⟨hy, hsq⟩
      simpa only [abs_of_nonneg hy] using (sq_eq_sq_iff_abs_eq_abs y x).mp hsq

def signedGraph :=
  problem (x y : ℝ)
    minimize y
    subject to graph : y = -|x ^ 2 - 1|

-- Negation changes the graph equation to `-y = |x² - 1|`. The registered
-- formula expresses this equation using smooth polynomial constraints.
reformulation signedGraphNLP : signedGraph := by nlp

#printp signedGraphNLP

example : GlobalEquiv signedGraph signedGraphNLP := signedGraphNLP.equiv
example : IsSmoothNLP signedGraphNLP := signedGraphNLP.isSmoothNLP

-- A subtype states the representation's domain, proved from existing constraints.
def positiveLogEpigraph :
    EpigraphRepr (fun x : {x : ℝ // 0 < x} => Real.log x.1) where
  Auxiliary := ℝ
  target x t u := x.1 = Real.exp u ∧ u ≤ t
  source_iff_exists x t := by
    constructor
    · intro h
      exact ⟨Real.log x.1, (Real.exp_log x.2).symm, h⟩
    · rintro ⟨u, hx, hu⟩
      simpa only [hx, Real.log_exp] using hu

def logarithmicBound :=
  problem (x t : ℝ)
    minimize t
    subject to
      positive : 1 ≤ x
      bound : Real.log x ≤ t

-- `positive` supplies `0 < x`; the rewrite adds `x = exp u` and `u ≤ t`.
reformulation logarithmicNLP : logarithmicBound := by
  nlp at bound using positiveLogEpigraph
  nlp

#printp logarithmicNLP

example : GlobalEquiv logarithmicBound logarithmicNLP := logarithmicNLP.equiv
example : IsSmoothNLP logarithmicNLP := logarithmicNLP.isSmoothNLP

/-!
## A custom DCP atom

To certify the convexity of `exp (x²)`, register the exponential as a convex,
nondecreasing function on `ℝ` with positive values.
-/

def exponential (x : ℝ) : ℝ := Real.exp x

@[morew_dcp]
def exponentialAtom : DCP.Atom Set.univ .convex exponential where
  sound := convexOn_exp
  monotonicity := .increasing (Real.exp_monotone.monotoneOn Set.univ)
  ranges := [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]

/-!
`dcp` proves that `x²` is convex and lies in the atom's domain, then applies
the composition rule. `DCP.Derivation.sound` gives the convexity theorem.
-/

def expSquare :=
  problem (x : ℝ)
    minimize exponential (x ^ 2)

reformulation certifiedExpSquare : expSquare := by dcp

example : ConvexOn ℝ Set.univ (fun x : ℝ => exponential (x ^ 2)) :=
  DCP.Derivation.sound certifiedExpSquare.dcpForm.data.objective_dcp

end
end Examples.Advanced.CustomRules
