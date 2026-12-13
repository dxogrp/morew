/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.DCP
import MorewTest.DiagnosticsSupport

/-! Terminal DCP certificates, complete named constraints, and explicit evidence. -/

@[expose] public section

namespace MorewTest.Reformulation.TerminalDCP

open Morew Morew.DCP
noncomputable section

def minimum :=
  problem (x : ℝ)
    let loss := |x|
    minimize loss
    subject to
      interval : 0 ≤ x ∧ x ≤ 3
      allowance : x ≤ 4

reformulation automaticMin : minimum := by dcp

example : automaticMin = minimum := rfl
example : GlobalEquiv minimum automaticMin := automaticMin.equiv
example : DCP.Form automaticMin := automaticMin.dcpForm
example : IsDCP automaticMin := automaticMin.isDCP
example : automaticMin.dcpForm.data.sense = .minimize := rfl
example (point : FeasiblePoint minimum) :
    (automaticMin.equiv.forward.map point).val = point.val := rfl
example (point : FeasiblePoint automaticMin) :
    (automaticMin.equiv.backward.map point).val = point.val := rfl

/-- Certify the complete interval predicate in one row. -/
def intervalCert : CertifiedConstraint (fun x : ℝ => 0 ≤ x ∧ x ≤ 3) where
  domain := Set.univ
  domain_convex := convex_univ
  derivation := .convexSet (by
    change Convex ℝ (Set.univ ∩ Set.Icc (0 : ℝ) 3)
    exact convex_univ.inter (convex_Icc 0 3))

/-- Certify a scalar upper bound. -/
def upperCert (b : ℝ) : CertifiedConstraint (fun x : ℝ => x ≤ b) where
  domain := Set.univ
  domain_convex := convex_univ
  derivation := .convexSet (by
    change Convex ℝ (Set.univ ∩ Set.Iic b)
    exact convex_univ.inter (convex_Iic b))

reformulation manualMin : minimum := by
  rename interval to bounds
  dcp using by
      exact ⟨Set.univ, convex_univ, .atom Atoms.abs⟩
    at allowance using (by exact upperCert 4)
    at bounds using intervalCert

example : manualMin = minimum := rfl
example : manualMin.dcpForm.data.toProblem = manualMin := manualMin.dcpForm.represents
example : manualMin.dcpForm.data.rowCount = 2 := rfl
example (x : ℝ) :
    (manualMin.dcpForm.data.rows (0 : Fin 2)).predicate x ↔ 0 ≤ x ∧ x ≤ 3 := Iff.rfl
example (x : ℝ) : (manualMin.dcpForm.data.rows (1 : Fin 2)).predicate x ↔ x ≤ 4 := Iff.rfl

run_cmd do
  let env ← Lean.getEnv
  let some view := Syntax.getProblemView? env ``manualMin
    | Lean.throwError "terminal DCP lost its problem presentation"
  unless view.binders.map (·.name) == #[`x] &&
      view.definitions.map (·.name) == #[`loss] &&
      view.constraints.map (·.name) == #[`bounds, `allowance] do
    Lean.throwError "terminal DCP changed the decision binders, definitions, or constraint labels"

reformulation epigraphAndDCP : minimum := by
  epigraph t
  dcp

example (point : FeasiblePoint minimum) :
    (epigraphAndDCP.equiv.forward.map point).val = (point.val, |point.val|) := rfl
example (point : FeasiblePoint epigraphAndDCP) :
    (epigraphAndDCP.equiv.backward.map point).val = point.val.1 := rfl

def maximum :=
  problem (x : ℝ)
    maximize Real.log x
    subject to
      margin : 1 ≤ x
      upper : x ≤ 3

/-- Certify logarithmic concavity on the positive half-line. -/
def logCert : CertifiedMax Real.log := ⟨Set.Ioi 0, convex_Ioi 0, .atom Atoms.log⟩

reformulation automaticMax : maximum := by dcp
reformulation manualMax : maximum := by dcp using logCert at upper using upperCert 3

example : automaticMax.dcpForm.data.sense = .maximize := rfl
example : manualMax.dcpForm.data.sense = .maximize := rfl
example : manualMax = maximum := rfl
example : IsDCP manualMax := manualMax.isDCP
example : manualMax.dcpForm.data.objective (-1) = Real.log (-1) := rfl

def logAboveExp :=
  problem (x y : ℝ)
    maximize Real.log y
    subject to
      bound : Real.exp x ≤ y

def positiveY : CertifiedDomain logAboveExp.feasible :=
  CertifiedDomain.positive AffineMap.snd (fun p h => (Real.exp_pos p.1).trans_le h)

-- A nonlinear row does not automatically supply a domain for the objective.
#guard_error_fragments ["objective", "domain :="] in
reformulation missingPositiveY : logAboveExp := by dcp

#guard_error_fragments ["objective", "0 <", "supplied evaluation domain"] in
reformulation insufficientDomain : logAboveExp := by dcp (domain := CertifiedDomain.univ)

reformulation certifiedLogAboveExp : logAboveExp := by dcp (domain := positiveY)

example : certifiedLogAboveExp.dcpForm.data.toProblem = logAboveExp :=
  certifiedLogAboveExp.dcpForm.represents
example : certifiedLogAboveExp.dcpForm.data.rowCount = 1 := rfl
example (p : ℝ × ℝ) :
    (certifiedLogAboveExp.dcpForm.data.rows (0 : Fin 1)).predicate p ↔ Real.exp p.1 ≤ p.2 :=
  Iff.rfl

-- The same decision type after a reformulation does not suffice.
#guard_error_fragments ["evaluation domain"] in
reformulation wrongFeasible : minimum := by
  epigraph t
  dcp (domain := positiveY)

assert_not_exists missingPositiveY insufficientDomain wrongFeasible

def logPair :=
  problem (x y z : ℝ)
    maximize Real.log y + Real.log z
    subject to
      bound : Real.exp x ≤ y
      margin : 1 ≤ z

-- The second logarithm uses the inferred bound alongside the supplied one.
reformulation certifiedLogPair : logPair := by
  dcp (domain := by
    refine CertifiedDomain.positive (AffineMap.snd.comp AffineMap.fst) ?_
    intro p h
    exact (Real.exp_pos p.1.1).trans_le h.1)

example : certifiedLogPair.dcpForm.data.toProblem = logPair := certifiedLogPair.dcpForm.represents

def functionObjective (f : ℝ → ℝ) := problem (x : ℝ) minimize f x

section
variable (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f)

reformulation certifiedObjective : (functionObjective f) := by
  dcp using ⟨Set.univ, convex_univ, .atom { sound := hf }⟩

end

def finite (n : ℕ) :=
  problem (x : Fin n → ℝ)
    minimize (0 : ℝ)
    subject to
      limits : ∀ i, 0 ≤ x i ∧ x i ≤ 1

/-- Certify all coordinate intervals as one constraint. -/
def finiteCert (n : ℕ) :
    CertifiedConstraint (fun x : Fin n → ℝ => ∀ i, 0 ≤ x i ∧ x i ≤ 1) where
  domain := Set.univ
  domain_convex := convex_univ
  derivation := .convexSet (by
    have sets : (Set.univ : Set (Fin n)).pi (fun _ => Set.Icc (0 : ℝ) 1) =
        {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := Set.ext fun _ => Set.mem_univ_pi
    rw [Set.univ_inter, ← sets]
    exact convex_pi fun _ _ => convex_Icc 0 1)

section
variable (n : ℕ)

reformulation certifiedFinite : (finite n) := by
  dcp at limits using finiteCert n

end

example (n : ℕ) : (certifiedFinite.dcpForm n).data.toProblem = certifiedFinite n :=
  (certifiedFinite.dcpForm n).represents
example (n : ℕ) : (certifiedFinite.dcpForm n).data.rowCount = 1 := rfl
example (n : ℕ) (x : Fin n → ℝ) :
    ((certifiedFinite.dcpForm n).data.rows (0 : Fin 1)).predicate x ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
  Iff.rfl

def Decision (n : ℕ) := Fin n → ℝ

def aliasedDecision (n : ℕ) :=
  problem (_x : Decision n)
    minimize (0 : ℝ)
    subject to
      bound : True

section
variable (n : ℕ)

reformulation certifiedAlias : (aliasedDecision n) := by
  dcp at bound using ⟨Set.univ, convex_univ, .truth convex_univ⟩

end

example (n : ℕ) : (certifiedAlias.dcpForm n).data.toProblem = certifiedAlias n :=
  (certifiedAlias.dcpForm n).represents

def productObjective :=
  problem (x : ℝ × ℝ)
    minimize |x.1|
    subject to
      bound : True

section
variable [scalarModule : Module ℝ ℝ] [decisionModule : Module ℝ (ℝ × ℝ)]

-- Inline certificates use the selected algebra even when local instances differ.
reformulation canonicalManual : productObjective := by
  dcp (domain := CertifiedDomain.univ) using ⟨Set.univ, convex_univ,
      .compAffine Atoms.abs (AffineMap.fst (k := ℝ) (P1 := ℝ) (P2 := ℝ))
        convex_univ (fun _ _ => Set.mem_univ _)⟩
    at bound using ⟨Set.univ, convex_univ, .truth convex_univ⟩

end

example : canonicalManual.dcpForm.data.toProblem = canonicalManual :=
  canonicalManual.dcpForm.represents
example : IsDCP canonicalManual := canonicalManual.isDCP

def parameterized (predicate : ℝ → Prop) (offset : ℝ) :=
  problem (x : ℝ)
    minimize x + offset
    subject to
      allowed : predicate x

section
variable (predicate : ℝ → Prop) (offset : ℝ) (h : Convex ℝ {x | predicate x})

#guard_error_fragments ["constraint `allowed`", "dcp at allowed using"] in
reformulation automaticParameterized : (parameterized predicate offset) := by dcp

reformulation certifiedParameterized : (parameterized predicate offset) := by
  dcp at allowed using ⟨Set.univ, convex_univ,
    .convexSet (by simpa only [Set.univ_inter] using h)⟩

example : (certifiedParameterized.dcpForm predicate offset h).data.toProblem =
    parameterized predicate offset :=
  (certifiedParameterized.dcpForm predicate offset h).represents

end

end
end MorewTest.Reformulation.TerminalDCP
