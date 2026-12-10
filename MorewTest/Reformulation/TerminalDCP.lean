/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Reformulation.DCP

/-! Terminal DCP evidence for the unchanged problem and its complete named constraints. -/

assert_not_imported Morew.Reformulation.Conic
assert_not_imported Morew.Reformulation.NLP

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
  dcp using ⟨Set.univ, convex_univ,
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

reformulation certifiedParameterized : (parameterized predicate offset) := by
  dcp at allowed using ⟨Set.univ, convex_univ,
    .convexSet (by simpa only [Set.univ_inter] using h)⟩

end

def lossMinimum :=
  problem (x y : ℝ)
    minimize Fn.huber 1 x + (Fn.klDiv x y) ^ 2
    subject to
      nonnegative : 0 ≤ x
      positive : 0 < y
      budget : Fn.softplus x ≤ y

reformulation certifiedLoss : lossMinimum := by dcp

example : certifiedLoss.dcpForm.data.toProblem = lossMinimum :=
  certifiedLoss.dcpForm.represents

abbrev margin (x : ℝ) : ℝ := x + 1

def directLogMargin :=
  problem (x : ℝ)
    maximize Real.log (x + 1)
    subject to
      lower : 1 ≤ x + 1

def aliasedLogMargin :=
  problem (x : ℝ)
    maximize Real.log (x + 1)
    subject to
      lower : 1 ≤ margin x

reformulation certifiedDirectLogMargin : directLogMargin := by dcp

reformulation certifiedAliasedLogMargin : aliasedLogMargin := by dcp

example : certifiedDirectLogMargin.dcpForm.data.toProblem = directLogMargin :=
  certifiedDirectLogMargin.dcpForm.represents

example : certifiedAliasedLogMargin.dcpForm.data.toProblem = aliasedLogMargin :=
  certifiedAliasedLogMargin.dcpForm.represents

def nativeRelativeEntropyGuard :=
  problem (x y t : ℝ)
    maximize Real.log (Real.sqrt y)
    subject to
      nonnegative : 0 ≤ x
      positive : 0 < y
      upper : t ≥ x * Real.log (x / y)

reformulation certifiedNativeRelativeEntropyGuard : nativeRelativeEntropyGuard := by dcp

example : ConcaveOn (β := ℝ) ℝ {p | nativeRelativeEntropyGuard.feasible p}
    nativeRelativeEntropyGuard.objective :=
  certifiedNativeRelativeEntropyGuard.dcpForm.obj_concaveOn_feasible rfl

def nativeRelativeEntropyTransitiveGuard :=
  problem (x y z t : ℝ)
    maximize Real.log (Real.sqrt y)
    subject to
      nonnegative : 0 ≤ x
      margin : 1 ≤ z
      bridge : z ≤ 2 * y - 1
      upper : t ≥ x * Real.log (x / y)

reformulation certifiedNativeRelativeEntropyTransitiveGuard : nativeRelativeEntropyTransitiveGuard := by
  dcp

example : ConcaveOn (β := ℝ) ℝ {p | nativeRelativeEntropyTransitiveGuard.feasible p}
    nativeRelativeEntropyTransitiveGuard.objective :=
  certifiedNativeRelativeEntropyTransitiveGuard.dcpForm.obj_concaveOn_feasible rfl

def nativeRelativeEntropyCoordinateGuard :=
  problem (x z t : ℝ) (y : Fin 2 → ℝ)
    maximize Real.log (Real.sqrt (y 1))
    subject to
      nonnegative : 0 ≤ x
      margin : 1 ≤ z
      bridge : z ≤ Matrix.vecCons 0 y (2 : Fin 3)
      upper : t ≥ x * Real.log (x / y ⟨1, by decide⟩)

reformulation certifiedNativeRelativeEntropyCoordinateGuard : nativeRelativeEntropyCoordinateGuard := by
  dcp

example : ConcaveOn (β := ℝ) ℝ {p | nativeRelativeEntropyCoordinateGuard.feasible p}
    nativeRelativeEntropyCoordinateGuard.objective :=
  certifiedNativeRelativeEntropyCoordinateGuard.dcpForm.obj_concaveOn_feasible rfl

def nativeRelativeEntropyIndexedGuard (i : Fin 2) :=
  problem (x z t : ℝ) (y : Fin 2 → ℝ)
    maximize Real.log (Real.sqrt (y i))
    subject to
      nonnegative : 0 ≤ x
      margin : 1 ≤ z
      bridge : z ≤ y ⟨i.val, i.isLt⟩
      upper : t ≥ x * Real.log (x / y i)

section
variable (i : Fin 2)

reformulation certifiedNativeRelativeEntropyIndexedGuard : (nativeRelativeEntropyIndexedGuard i) := by
  dcp

example : ConcaveOn (β := ℝ) ℝ {p | (nativeRelativeEntropyIndexedGuard i).feasible p}
    (nativeRelativeEntropyIndexedGuard i).objective :=
  (certifiedNativeRelativeEntropyIndexedGuard.dcpForm i).obj_concaveOn_feasible rfl

end

abbrev SuccessorIndex (n : ℕ) := Fin (n + 1)

def successorIndex {n : ℕ} (i : Fin n) : SuccessorIndex n := i.succ

def nativeRelativeEntropyEmbeddedGuard (n : ℕ) (i : Fin n) :=
  problem (x z t : ℝ) (y : Fin (n + 1) → ℝ)
    maximize Real.log (Real.sqrt (y (successorIndex i)))
    subject to
      nonnegative : 0 ≤ x
      margin : 1 ≤ z
      bridge : z ≤ y ⟨Nat.succ i.val, Nat.succ_lt_succ i.isLt⟩
      upper : t ≥ x * Real.log (x / y (successorIndex i))

section
variable (n : ℕ) (i : Fin n)

reformulation certifiedNativeRelativeEntropyEmbeddedGuard : (nativeRelativeEntropyEmbeddedGuard n i) := by
  dcp

example : (certifiedNativeRelativeEntropyEmbeddedGuard.dcpForm n i).data.toProblem =
    nativeRelativeEntropyEmbeddedGuard n i :=
  (certifiedNativeRelativeEntropyEmbeddedGuard.dcpForm n i).represents

end

def nativeEntropyLosses :=
  problem (x y t : ℝ)
    minimize x * Real.log (x / Real.sqrt (y + 1))
    subject to
      nonnegative : 0 ≤ x
      lower : 0 ≤ y
      upper : t ≥ (x * Real.log (x / (y + 1)) - x + (y + 1)) ^ 2

reformulation certifiedNativeEntropyLosses : nativeEntropyLosses := by dcp

example : certifiedNativeEntropyLosses.dcpForm.data.toProblem = nativeEntropyLosses :=
  certifiedNativeEntropyLosses.dcpForm.represents

def entropyLossBounds (n : ℕ) :=
  problem (x y : Fin n → ℝ) (t : ℝ)
    minimize t
    subject to
      nonnegative : 0 ≤ x
      positive : 0 ≤ (2 : ℕ) • y - 1
      klBound : t ≥ ∑ i, (Fn.klDiv (x i) (y i)) ^ 2
      relativeBound : t ≥ ∑ i, Fn.relEntr (x i) (Real.sqrt (y i))

section
variable (n : ℕ)

reformulation certifiedEntropyLossBounds : (entropyLossBounds n) := by
  dcp

example : (certifiedEntropyLossBounds.dcpForm n).data.toProblem = entropyLossBounds n :=
  (certifiedEntropyLossBounds.dcpForm n).represents

end

def chainedEntropyLossBounds (n : ℕ) :=
  problem (x y z : Fin n → ℝ) (t : ℝ)
    minimize t
    subject to
      nonnegative : 0 ≤ x
      lower : 0 ≤ z - 1
      link : z ≤ 2 * y - 1
      klBound : t ≥ ∑ i, (Fn.klDiv (x i) (y i)) ^ 2
      relativeBound : t ≥ ∑ i, Fn.relEntr (x i) (Real.sqrt (y i))

section
variable (n : ℕ)

reformulation certifiedChainedEntropyLossBounds : (chainedEntropyLossBounds n) := by
  dcp

example : (certifiedChainedEntropyLossBounds.dcpForm n).data.toProblem = chainedEntropyLossBounds n :=
  (certifiedChainedEntropyLossBounds.dcpForm n).represents

end

def indexedEntropyLossBound (n : ℕ) (i : Fin n) :=
  problem (x y v z : Fin n → ℝ) (t : ℝ)
    minimize t
    subject to
      nonnegative : 0 ≤ x
      lower : 1 ≤ z
      bridge : z i ≤ 2 * v i - 1
      link : v ≤ y
      upper : t ≥ x i * Real.log (x i / y i)

section
variable (n : ℕ) (i : Fin n)

reformulation certifiedIndexedEntropyLossBound : (indexedEntropyLossBound n i) := by dcp

example : (certifiedIndexedEntropyLossBound.dcpForm n i).data.toProblem = indexedEntropyLossBound n i :=
  (certifiedIndexedEntropyLossBound.dcpForm n i).represents

end

def shiftedLogUtility (n : ℕ) :=
  problem (x : Fin n → ℝ) (t : ℝ)
    maximize ∑ i, Real.log (Real.sqrt (x i + 1))
    subject to
      nonnegative : 0 ≤ x
      upper : t ≥ ∑ i, Real.log (1 + Real.exp (x i))

section
variable (n : ℕ)

reformulation certifiedShiftedLogUtility : (shiftedLogUtility n) := by dcp

example : (certifiedShiftedLogUtility.dcpForm n).data.toProblem = shiftedLogUtility n :=
  (certifiedShiftedLogUtility.dcpForm n).represents

end

def shiftedCoshSquare :=
  problem (x : Fin 2 → ℝ) (w t : ℝ)
    minimize (Real.cosh (x 0) + w - 2)^2
    subject to
      lower : 1 ≤ w
      upper : t ≥ ∑ i, x i

reformulation certifiedShiftedCoshSquare : shiftedCoshSquare := by dcp

example : ConvexOn ℝ {p | shiftedCoshSquare.feasible p} shiftedCoshSquare.objective :=
  certifiedShiftedCoshSquare.dcpForm.obj_convexOn_feasible rfl

def shiftedRootUtility (n : ℕ) (i : Fin n) :=
  problem (x : Fin n → ℝ) (w t : ℝ)
    maximize Real.log (Real.sqrt (x i.rev + ((1 / 2 : ℚ) : ℝ)) + w - 1)
    subject to
      nonnegative : 0 ≤ (2 : ℝ) • x
      lower : 1 ≤ w
      upper : t ≥ ∑ i, x i

section
variable (n : ℕ) (i : Fin n)

reformulation certifiedShiftedRootUtility : (shiftedRootUtility n i) := by dcp

example : ConcaveOn (β := ℝ) ℝ {p | (shiftedRootUtility n i).feasible p}
    (shiftedRootUtility n i).objective :=
  (certifiedShiftedRootUtility.dcpForm n i).obj_concaveOn_feasible rfl

end

def shiftedRootWithAffineBounds :=
  problem (x w z : ℝ)
    maximize Real.log (Real.sqrt x + w - 1)
    subject to
      margin : 1 ≤ z
      bridge : z ≤ x
      lower : 1 ≤ w

reformulation certifiedShiftedRootWithAffineBounds : shiftedRootWithAffineBounds := by dcp

example : certifiedShiftedRootWithAffineBounds.dcpForm.data.toProblem = shiftedRootWithAffineBounds :=
  certifiedShiftedRootWithAffineBounds.dcpForm.represents

def shiftedRootWithScaledBound :=
  problem (x w : ℝ)
    maximize Real.log (Real.sqrt (2 * x - 1) + w - 2)
    subject to
      lower : 1 ≤ x
      margin : 2 ≤ w

reformulation certifiedShiftedRootWithScaledBound : shiftedRootWithScaledBound := by dcp

example : certifiedShiftedRootWithScaledBound.dcpForm.data.toProblem = shiftedRootWithScaledBound :=
  certifiedShiftedRootWithScaledBound.dcpForm.represents

def shiftedRootWithAffineBridge :=
  problem (x y w : ℝ)
    maximize Real.log (Real.sqrt (y + 1 - (x + 1 / 2)) + w - 2)
    subject to
      bridge : x ≤ y
      lower : 2 ≤ w

reformulation certifiedShiftedRootWithAffineBridge : shiftedRootWithAffineBridge := by dcp

example : certifiedShiftedRootWithAffineBridge.dcpForm.data.toProblem = shiftedRootWithAffineBridge :=
  certifiedShiftedRootWithAffineBridge.dcpForm.represents

def shiftedRootWithScopedBound (i : Fin 2) :=
  problem (x y : Fin 2 → ℝ) (w : ℝ)
    maximize Real.log (Real.sqrt (x i + y i) + w - 2)
    subject to
      margin : 1 ≤ x + y
      lower : 2 ≤ w

section
variable (i : Fin 2)

reformulation certifiedShiftedRootWithScopedBound : (shiftedRootWithScopedBound i) := by dcp

example : (certifiedShiftedRootWithScopedBound.dcpForm i).data.toProblem =
    shiftedRootWithScopedBound i :=
  (certifiedShiftedRootWithScopedBound.dcpForm i).represents

end

def shiftedRootWithParameter (a : ℝ) :=
  problem (w : ℝ)
    maximize Real.log (Real.sqrt a + w - 2)
    subject to
      lower : 2 ≤ w

abbrev positiveParameter (a : ℝ) : Prop := a > 0

section
variable (a : ℝ) (ha : positiveParameter a)

include ha in
reformulation certifiedShiftedRootWithParameter : (shiftedRootWithParameter a) := by dcp

example : (certifiedShiftedRootWithParameter.dcpForm a ha).data.toProblem =
    shiftedRootWithParameter a :=
  (certifiedShiftedRootWithParameter.dcpForm a ha).represents

end

section
variable (a : Fin 2 → ℝ) (i : Fin 2) (ha : ∀ j, positiveParameter (a j))

include ha in
reformulation certifiedShiftedRootWithScopedParameter : (shiftedRootWithParameter (a i)) := by dcp

example : (certifiedShiftedRootWithScopedParameter.dcpForm a i ha).data.toProblem =
    shiftedRootWithParameter (a i) :=
  (certifiedShiftedRootWithScopedParameter.dcpForm a i ha).represents

end

def sumOfRootsUtility (offset : ℝ) :=
  problem (x y : ℝ)
    maximize Real.log (Real.sqrt (y - 1) + Real.sqrt (x + offset))
    subject to
      xBound : 0 ≤ x
      yBound : 1 ≤ y

reformulation certifiedSumOfRootsUtility : (sumOfRootsUtility (1 / 2)) := by dcp

example : (certifiedSumOfRootsUtility.dcpForm).data.toProblem = sumOfRootsUtility (1 / 2) :=
  certifiedSumOfRootsUtility.dcpForm.represents

section
variable (hpi : 0 < Real.pi)

include hpi in
reformulation certifiedSumOfRootsWithPi : (sumOfRootsUtility Real.pi) := by dcp

example : (certifiedSumOfRootsWithPi.dcpForm hpi).data.toProblem = sumOfRootsUtility Real.pi :=
  (certifiedSumOfRootsWithPi.dcpForm hpi).represents

end

def klSimplex {n : ℕ} (q : Fin n → ℝ) :=
  problem (x : Fin n → ℝ)
    minimize ∑ i, Fn.klDiv (x i) (q i)
    subject to
      nonnegative : 0 ≤ x
      mass : ∑ i, x i = 1

section
variable {n : ℕ} (q : Fin n → ℝ) (hq : ∀ i, 0 < q i)

include hq in
reformulation certifiedKlSimplex : (klSimplex q) := by dcp

example : (certifiedKlSimplex.dcpForm q hq).data.toProblem = klSimplex q :=
  (certifiedKlSimplex.dcpForm q hq).represents

end

def klMatrix {m n : ℕ} (q : Fin m → Fin n → ℝ) :=
  problem (x : Fin m → Fin n → ℝ)
    minimize ∑ i, ∑ j, Fn.klDiv (x i j) (q i j)
    subject to
      nonnegative : 0 ≤ x
      mass : ∑ i, ∑ j, x i j = 1

section
variable {m n : ℕ} (q : Fin m → Fin n → ℝ) (hq : ∀ i j, 0 < q i j)

include hq in
reformulation certifiedKlMatrix : (klMatrix q) := by dcp

example : (certifiedKlMatrix.dcpForm q hq).data.toProblem = klMatrix q :=
  (certifiedKlMatrix.dcpForm q hq).represents

end

def entropyMaximum :=
  problem (x : ℝ)
    maximize Fn.entr x
    subject to
      nonnegative : 0 ≤ x
      minimumEntropy : -1 ≤ Real.negMulLog x

reformulation certifiedEntropy : entropyMaximum := by dcp

example : certifiedEntropy.dcpForm.data.toProblem = entropyMaximum :=
  certifiedEntropy.dcpForm.represents

example : ConcaveOn (β := ℝ) ℝ {x | entropyMaximum.feasible x} entropyMaximum.objective :=
  certifiedEntropy.dcpForm.obj_concaveOn_feasible rfl

example : (0 : ℝ) ∈ certifiedEntropy.dcpForm.data.domain := by
  apply certifiedEntropy.dcpForm.data.feasible_mem_domain
  change certifiedEntropy.dcpForm.data.toProblem.feasible 0
  rw [certifiedEntropy.dcpForm.represents]
  change 0 ≤ (0 : ℝ) ∧ -1 ≤ Real.negMulLog 0
  simp

def vectorEntropy (n : ℕ) :=
  problem (x : Fin n → ℝ)
    maximize ∑ i, Fn.entr (x i)
    subject to
      lower : 1 ≤ x

section
variable (n : ℕ)

reformulation certifiedVectorEntropy : (vectorEntropy n) := by dcp

example : (certifiedVectorEntropy.dcpForm n).data.toProblem = vectorEntropy n :=
  (certifiedVectorEntropy.dcpForm n).represents

def entropyUpperBound :=
  problem (x : Fin n → ℝ)
    maximize ∑ i, Fn.entr (-(x i))
    subject to
      upper : x ≤ -(1 / 2)

reformulation certifiedEntropyUpperBound : (entropyUpperBound n) := by dcp

example : (certifiedEntropyUpperBound.dcpForm n).data.toProblem = entropyUpperBound n :=
  (certifiedEntropyUpperBound.dcpForm n).represents

end

def squaredParameterMargin (a : ℝ) :=
  problem (w : ℝ)
    maximize Real.log (a ^ 2 + w - 2)
    subject to
      lower : 2 ≤ w

section
variable (a : ℝ) (ha : a ≠ 0 ∧ True)

include ha in
reformulation certifiedSquaredParameterMargin : (squaredParameterMargin a) := by dcp

example : (certifiedSquaredParameterMargin.dcpForm a ha).data.toProblem =
    squaredParameterMargin a :=
  (certifiedSquaredParameterMargin.dcpForm a ha).represents

end

section
variable (a : Fin 2 → ℝ) (ha : ¬ a 0 = 0)

include ha in
reformulation certifiedFixedSquaredParameterMargin : (squaredParameterMargin (a 0)) := by dcp

example : (certifiedFixedSquaredParameterMargin.dcpForm a ha).data.toProblem =
    squaredParameterMargin (a 0) :=
  (certifiedFixedSquaredParameterMargin.dcpForm a ha).represents

end

section
variable (a : Fin 2 → ℝ) (i : Fin 2) (ha : ∀ j, (![a j, 0] : Fin 2 → ℝ) 0 ≠ 0)

include ha in
reformulation certifiedLiteralSquaredParameterMargin : (squaredParameterMargin (a i)) := by dcp

example : (certifiedLiteralSquaredParameterMargin.dcpForm a i ha).data.toProblem =
    squaredParameterMargin (a i) :=
  (certifiedLiteralSquaredParameterMargin.dcpForm a i ha).represents

end

def scopedSquaredParameterMargin {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) :=
  problem (w : Fin n → ℝ)
    maximize ∑ i ∈ s, Real.log (a i ^ 2 + w i - 2)
    subject to
      lower : 2 ≤ w

abbrev scopedMember {n : ℕ} (i : Fin n) (s : Finset (Fin n)) : Prop := i ∈ s

section
variable {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n))
  (ha : ∀ i, scopedMember i s → (a i = 0 → False))

include ha in
reformulation certifiedScopedSquaredMargin : (scopedSquaredParameterMargin a s) := by dcp

example : (certifiedScopedSquaredMargin.dcpForm a s ha).data.toProblem =
    scopedSquaredParameterMargin a s :=
  (certifiedScopedSquaredMargin.dcpForm a s ha).represents

end

end
end MorewTest.Reformulation.TerminalDCP
