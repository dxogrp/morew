/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Elab.DCP.Form
import MorewTest.DCP.CheckSupport
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Complete DCP forms retain named rows, total objectives, and exact feasibility. -/

namespace MorewTest.DCP.Form

open Morew Morew.DCP
open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open MorewTest

noncomputable section

private meta def presentationFor (source : Expr) (sense : ObjectiveSense := .minimize)
    (rows? : Option (Array Expr) := none) : MetaM Elab.Reformulation.PresentationState := do
  let type ← whnf (← inferType source)
  unless type.isAppOfArity ``Problem 2 do throwError "expected a problem"
  let decision := type.getAppArgs[0]!
  let rows ← match rows? with
    | some rows => pure rows
    | none => pure #[← mkAppM ``Problem.feasible #[source]]
  return {
    sense, domainType := decision, valueType := type.getAppArgs[1]!
    binders := #[{ name := `x, type := decision }]
    objective := ← mkAppM ``Problem.objective #[source]
    constraints := rows.mapIdx fun i predicate =>
      { name := Name.mkSimple s!"row{i}", predicate } }

private meta def requireForm (presentation : Elab.Reformulation.PresentationState)
    (manual : ManualCertificates := {}) : MetaM Expr := do
  let before ← getMCtx
  let result ← buildForm presentation manual
  assertExprMVarStateUnchanged before "DCP form assembly"
  let .ok form := result | do
    let .error error := result | unreachable!
    throwError "expected DCP form: {error.reason}"
  checkCompleteWithKernel form "incomplete DCP form"
  let canonical ← presentation.canonicalProblem
  let type ← whnf (← inferType form)
  unless type.isAppOfArity ``Morew.DCP.Form 5 && (← isDefEq type.getAppArgs.back! canonical) do
    throwError "form assembly changed the complete current problem"
  return form

private meta def rejectForm (presentation : Elab.Reformulation.PresentationState)
    (manual : ManualCertificates := {}) : MetaM Unit := do
  let before ← getMCtx
  let .error error ← buildForm presentation manual
    | throwError "unsupported DCP problem was certified"
  assertExprMVarStateUnchanged before "failed DCP form assembly"
  if (← error.reason.toString).isEmpty then throwError "form rejection has no explanation"

private meta def assertFailure (term : TSyntax `term) (sense : ObjectiveSense := .maximize)
    (parameters : Nat := 0) : TermElabM Unit := do
  let expression ← Affine.elaborate term
  lambdaBoundedTelescope expression parameters fun _ source => do
    rejectForm (← presentationFor source sense)

local syntax "dcp_form_for% " term : term
local syntax "max_dcp_form_for% " term : term
local syntax "dcp_form_rows% " term " using " "[" term,* "]" (" (" &"domain" " := " term ")")? : term

local elab_rules : term
| `(dcp_form_for% $source:term) => do
  requireForm (← presentationFor (← Affine.elaborate source))
| `(max_dcp_form_for% $source:term) => do
  requireForm (← presentationFor (← Affine.elaborate source) .maximize)
| `(dcp_form_rows% $source:term using [$rows:term,*] $[(domain := $cert:term)]?) => do
  let rows ← rows.getElems.mapM Affine.elaborate
  requireForm (← presentationFor (← Affine.elaborate source) .minimize (some rows))
    { domain? := ← cert.mapM Affine.elaborate }

def boundedProblem : Problem ℝ ℝ where
  objective x := x ^ 2
  feasible x := 0 ≤ x ∧ x ≤ 3

def boundedForm : DCP.Form boundedProblem := dcp_form_rows% boundedProblem using
  [fun x : ℝ => 0 ≤ x, fun x : ℝ => x ≤ 3]

example : boundedForm.data.rowCount = 2 := rfl
example : boundedForm.data.sense = .minimize := rfl
example : boundedForm.data.toProblem = boundedProblem := boundedForm.represents
example (x : ℝ) : (boundedForm.data.rows (0 : Fin 2)).predicate x ↔ 0 ≤ x := Iff.rfl
example (x : ℝ) : (boundedForm.data.rows (1 : Fin 2)).predicate x ↔ x ≤ 3 := Iff.rfl
example (x : ℝ) : (∀ i, (boundedForm.data.rows i).Holds x) ↔ boundedProblem.feasible x := by
  change boundedForm.data.toProblem.feasible x ↔ boundedProblem.feasible x
  rw [boundedForm.represents]

run_elab do
  let presentation ← presentationFor (← Affine.elaborate (← `(boundedProblem)))
  let real := Lean.mkConst ``Real
  for type in #[← mkAppM ``PartialOrder #[real], ← mkAppM ``AddCommMonoid #[real],
      ← mkAppM ``SMul #[real, real]] do
    withLocalDecl `foreign .instImplicit type fun _ => do
      discard <| requireForm presentation

def logProblem : Problem ℝ (OrderDual ℝ) where
  objective := Real.log
  feasible x := 1 ≤ x

def logForm : DCP.Form logProblem := max_dcp_form_for% logProblem

example : logForm.data.sense = .maximize := rfl
example : logForm.data.rowCount = 1 := rfl
example : logForm.data.toProblem = logProblem := logForm.represents
example : logForm.data.objective (-1) = Real.log (-1) :=
  congrArg (fun p : Problem ℝ ℝ => p.objective (-1)) logForm.represents

def minLogForm := dcp_form_for%
  (show Problem ℝ ℝ from ⟨fun x => -Real.log x, fun x => 1 ≤ x⟩)

def strictLogForm := max_dcp_form_for%
  (show Problem ℝ (OrderDual ℝ) from ⟨Real.log, fun x => 0 < x⟩)

-- Unrelated membership instances cannot change the guard or its projection.
open Qq in
run_elab do
  let presentation ← presentationFor (mkConst ``logProblem) .maximize (some #[q(fun x : ℝ => 0 < x)])
  withLocalDecl `other .instImplicit q(Membership ℝ (Set ℝ)) fun _ => do
    discard <| requireForm presentation

-- Exact guards remain usable in either order, even with many unrelated rows.
open Qq in
run_elab do
  for (size, first) in #[(48, false), (128, true)] do
    let rows ← (Array.range (size - 1)).mapM fun i => do
      let k : Q(ℕ) := mkNatLit (i + 1)
      pure q(fun x : ℝ => x ≤ ($k : ℝ))
    let rows := rows.push q(fun x : ℝ => 0 < x)
    let rows := if first then rows.reverse else rows
    let presentation ← presentationFor (mkConst ``logProblem) .maximize (some rows)
    discard <| requireForm presentation

-- A positive margin suffices even among many upper bounds on the same variable.
open Qq in
run_elab do
  let caps ← (Array.range 47).mapM fun i => do
    let k : Q(ℕ) := mkNatLit (i + 2)
    pure q(fun x : ℝ => x ≤ ($k : ℝ))
  let rows := caps.push q(fun x : ℝ => x ≥ 1)
  for ordered in #[rows, rows.reverse] do
    let presentation ← presentationFor (mkConst ``logProblem) .maximize (some ordered)
    discard <| requireForm presentation

-- Coordinate bounds can cover every term of a finite sum.
open Qq in
run_elab do
  let source ← Affine.elaborate (← `(show Problem ((Fin 10 → ℝ) × (Fin 10 → ℝ)) (OrderDual ℝ) from
    ⟨fun p => ∑ i, (Real.log (p.1 i) + Real.sqrt (p.2 i)), fun _ => True⟩))
  let mut rows := #[]
  for i in [:10] do
    let k : Q(Fin 10) := toExpr (Fin.ofNat 10 i)
    rows := rows.push q(fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) => 0 < p.1 $k)
    rows := rows.push q(fun p : (Fin 10 → ℝ) × (Fin 10 → ℝ) => 0 ≤ p.2 $k)
  discard <| requireForm (← presentationFor source .maximize (some rows))

-- A common parameter margin may come from a hypothesis or a constraint.
open Qq in
run_elab do
  let source ← Affine.elaborate (← `(show Problem (Fin 16 → ℝ) (OrderDual ℝ) from
    ⟨fun x => ∑ i, Real.log (x i), fun _ => True⟩))
  withLocalDeclD `δ q(ℝ) fun (δ : Q(ℝ)) => do
    let rows ← (Array.range 16).mapM fun i => do
      let k : Q(Fin 16) := toExpr (Fin.ofNat 16 i)
      pure q(fun x : Fin 16 → ℝ => $δ ≤ x $k)
    let verify (rows : Array Expr) : MetaM Unit := do
      discard <| requireForm (← presentationFor source .maximize (some rows))
    withLocalDeclD `hδ q($δ ≥ 1) fun _ => verify rows
    verify (rows.push q(fun _ : Fin 16 → ℝ => 1 ≤ $δ))

private abbrev entry (x : Fin 4 → ℝ × ℝ) (i : Fin 4) := x i

-- Coordinate changes can occur below a nonlinear head or a product projection.
private def pointwiseLogForm := max_dcp_form_for%
  (show Problem ((Fin 4 → ℝ × ℝ) × (Fin 4 → ℝ × ℝ)) (OrderDual ℝ) from
    ⟨fun p => ∑ i, Real.log ((entry p.1 i).1 + (p.2 i).1),
      fun p => ∀ i, 0 < ((p.1 + p.2) i).1⟩)

private def diagonalLogForm := max_dcp_form_for%
  (show Problem (SymmMatrix 4) (OrderDual ℝ) from
    ⟨fun P => Real.log (Real.sqrt (P.toMatrix.diag (Fin.last 3))),
      fun P => 1 ≤ P.toMatrix.transpose 3 3⟩)

private def shiftedDiagonalLogForm := max_dcp_form_for%
  (show Problem (SymmMatrix 3) (OrderDual ℝ) from
    ⟨fun P => Real.log ((P.toMatrix + 1).diag 0), fun P => 1 ≤ P.toMatrix 0 0 + 1⟩)

private opaque price : ℝ := 2

private opaque rates : Fin 3 → ℝ := fun _ => 2

private def closedRateForm := dcp_form_for%
  (show Problem ℝ ℝ from ⟨fun x => x ^ 2 / rates 0, fun _ => ∀ i, 1 ≤ rates i⟩)

private opaque counts : Fin 3 → ℕ := fun _ => 2

private def closedCountForm := dcp_form_for%
  (show Problem ℝ ℝ from ⟨fun x => x ^ 2 / (counts 0 : ℝ), fun _ => ∀ i, 1 ≤ (counts i : ℝ)⟩)

private def closedPriceForm := dcp_form_for%
  (show Problem ℝ ℝ from ⟨fun x => x ^ 2 / price, fun _ => price = 2⟩)

private def closedMarginForm := max_dcp_form_for%
  (show Problem (Fin 3 → ℝ) (OrderDual ℝ) from
    ⟨fun x => ∑ i, Real.log (x i), fun x => 1 ≤ price ∧ ∀ i, price ≤ x i⟩)

-- Each logarithm needs a different projection from the common domain.
open Qq in
run_elab do
  let mut objective : Q(ℝ → ℝ) := q(fun x => Real.log x)
  let mut rows := #[q(fun x : ℝ => 0 < x)]
  for i in [:20] do
    let k : Q(ℕ) := mkNatLit (i + 1)
    objective := q(fun x : ℝ => $objective x + Real.log (x + ($k : ℝ)))
    rows := rows.push (if i % 2 == 0 then q(fun x : ℝ => x + ($k : ℝ) > 0)
      else q(fun x : ℝ => x + ($k : ℝ) ∈ Set.Ioi 0))
  let presentation ← presentationFor (mkConst ``logProblem) .maximize (some rows)
  discard <| requireForm { presentation with objective }

-- Definitionally equal Fin coordinates agree, while a different index is unguarded.
run_elab do
  for term in #[
      ← `(show Problem (Fin 3 → ℝ) (OrderDual ℝ) from
        ⟨fun x => Real.log (x (Fin.ofNat 3 1)), fun x => x 1 > 0⟩),
      ← `(show Problem (Fin 3 → ℝ) (OrderDual ℝ) from
        ⟨fun x => Real.log (x ⟨1, by decide⟩), fun x => x 1 > 0⟩)] do
    discard <| requireForm (← presentationFor (← Affine.elaborate term) .maximize)
  assertFailure (← `(show Problem (Fin 3 → ℝ) (OrderDual ℝ) from
    ⟨fun x => Real.log (x 2), fun x => x 1 > 0⟩))

def reversedMarginLogForm := max_dcp_form_for%
  (show Problem ℝ (OrderDual ℝ) from ⟨Real.log, fun x => x ≥ 1⟩)

def equalityLogForm := max_dcp_form_for%
  (show Problem ℝ (OrderDual ℝ) from ⟨Real.log, fun x => x = 1⟩)

def marginLogForm (a : ℝ) (_ha : 0 < a) := max_dcp_form_for%
  (show Problem ℝ (OrderDual ℝ) from ⟨Real.log, fun x => a ≤ x⟩)

def transitiveLogForm := max_dcp_form_for%
  (show Problem (ℝ × ℝ) (OrderDual ℝ) from
    ⟨fun x => Real.log x.1, fun x => 1 ≤ x.2 ∧ x.2 ≤ x.1⟩)

-- A grouped finite bound is admitted before its sibling logarithmic constraints.
def groupedFamilyForm (n : Nat) := max_dcp_form_for%
  (show Problem (Fin n → ℝ) (OrderDual ℝ) from
    ⟨fun x => ∑ i, Real.log (x i), fun x => ∀ i, 1 ≤ x i ∧ 0 ≤ Real.log (x i)⟩)

example (n : Nat) : (groupedFamilyForm n).data.rowCount = 1 := rfl
example (x : Fin 2 → ℝ) :
    ((groupedFamilyForm 2).data.rows (0 : Fin 1)).predicate x ↔
      ∀ i, 1 ≤ x i ∧ 0 ≤ Real.log (x i) := Iff.rfl

def supportedLogForm (n : Nat) (s : Finset (Fin n)) := max_dcp_form_for%
  (show Problem (Fin n → ℝ) (OrderDual ℝ) from
    ⟨fun x => ∑ i ∈ s, Real.log (x i),
      fun x => ∀ i, let support := s; i ∈ support → 1 ≤ x i ∧ 0 ≤ Real.log (x i)⟩)

-- The first root can vanish. Strict positivity comes from the second one.
private def twoRootLogForm (n : ℕ) (s : Finset (Fin n)) := max_dcp_form_for%
  (show Problem (((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) (OrderDual ℝ) from
    ⟨fun x => ∑ i ∈ s, Real.log (Real.sqrt (x.1.1 i - 1) + Real.sqrt (x.1.2 i - 1) + x.2 i - 3),
      fun x => (∀ i ∈ s, 1 ≤ x.1.1 i) ∧ (∀ i ∈ s, 2 ≤ x.1.2 i) ∧ ∀ i ∈ s, 3 ≤ x.2 i⟩)

def finiteSumArgumentLogForm (n : ℕ) (s : Fin n → Finset (Fin n)) (a b : ℝ)
    (_h : b ≤ a ∧ 1 ≤ b) := max_dcp_form_for%
  (show Problem ((Fin n → ℝ) × (Fin n → ℝ)) (OrderDual ℝ) from
    ⟨fun x => ∑ i, ∑ j ∈ s i, Real.log (x.1 i + x.2 j),
      fun x => ∀ i, ∀ j ∈ s i, a ≤ x.1 i + x.2 j⟩)

def finiteSumEqualityLogForm (n : ℕ) (s : Fin n → Finset (Fin n)) := max_dcp_form_for%
  (show Problem ((Fin n → ℝ) × (Fin n → ℝ)) (OrderDual ℝ) from
    ⟨fun x => ∑ i, ∑ j ∈ s i, Real.log (x.1 i + x.2 j),
      fun x => ∀ i, ∀ j ∈ s i, x.1 i + x.2 j = 1⟩)

def finiteMatrixBoundsLogForm (n : ℕ) (s : Fin n → Finset (Fin n)) := max_dcp_form_for%
  (show Problem (Fin n → Fin n → ℝ) (OrderDual ℝ) from
    ⟨fun x => ∑ i, ∑ j ∈ s i, Real.log (x i j),
      fun x => ∀ i, ∀ j ∈ s i, 1 ≤ x i j ∧ x i j < 5⟩)

def finiteShiftedLogForm (n : ℕ) (s : Fin n → Finset (Fin n)) := max_dcp_form_for%
  (show Problem (Fin n → Fin n → ℝ) (OrderDual ℝ) from
    ⟨fun x => ∑ i, ∑ j ∈ s i, Real.log (3 - x i j),
      fun x => ∀ i, ∀ j ∈ s i, x i j ≤ 2⟩)

def finiteShiftedIntervalLogProblem (n : ℕ) (s : Fin n → Finset (Fin n)) :
    Problem (Fin n → Fin n → ℝ) (OrderDual ℝ) where
  objective x := ∑ i, ∑ j ∈ s i, Real.log (3 - x i j)
  feasible x := ∀ i, let support := s i; ∀ j ∈ support, x i j ∈ Set.Icc 0 2

def finiteShiftedIntervalLogForm (n : ℕ) (s : Fin n → Finset (Fin n)) :
    DCP.Form (finiteShiftedIntervalLogProblem n s) :=
  max_dcp_form_for% (finiteShiftedIntervalLogProblem n s)

example (n : ℕ) (s : Fin n → Finset (Fin n)) :
    (finiteShiftedIntervalLogForm n s).data.rowCount = 1 := rfl

example (n : ℕ) (s : Fin n → Finset (Fin n)) :
    (finiteShiftedIntervalLogForm n s).data.toProblem = finiteShiftedIntervalLogProblem n s :=
  (finiteShiftedIntervalLogForm n s).represents

def abstractFamilyForm (ι : Type) [Fintype ι] := max_dcp_form_for%
  (show Problem (ι → ℝ) (OrderDual ℝ) from
    ⟨fun x => ∑ i, Real.log (x i), fun x => ∀ i, 1 ≤ x i⟩)

def pointwiseEqualityLogForm := max_dcp_form_for%
  (show Problem (Fin 2 → ℝ) (OrderDual ℝ) from
    ⟨fun x => ∑ i, Real.log (x i), fun x => x = fun _ => 1⟩)

example (x : Fin 2 → ℝ) :
    (pointwiseEqualityLogForm.data.rows (0 : Fin 1)).predicate x ↔ x = fun _ => 1 := Iff.rfl

def finiteTransitiveLogForm := max_dcp_form_for%
  (show Problem ((Fin 2 → ℝ) × ℝ) (OrderDual ℝ) from
    ⟨fun x => Real.log x.2, fun x => (∀ i, 1 ≤ x.1 i) ∧ x.1 0 ≤ x.2⟩)

-- A quantified link can expose a ground bound connected by a local hypothesis.
def specializedBridgeForm (a b : ℝ) (_h : b ≤ a) := max_dcp_form_for%
  (show Problem ((Fin 2 → ℝ) × (Fin 2 → ℝ)) (OrderDual ℝ) from
    ⟨fun p => ∑ i, Real.log (p.1 i),
      fun p => (∀ i, p.2 i ≤ p.1 i) ∧ 1 ≤ b ∧ a ≤ p.2 0 ∧ p.2 1 = p.2 0⟩)

-- A bridge preserves its coordinate across families and post-index projections.
def projectedBridgeForm := max_dcp_form_for%
  (show Problem ((Fin 2 → ℝ × ℝ) × (Fin 2 → ℝ)) (OrderDual ℝ) from
    ⟨fun p => Real.log (p.1 0).1, fun p =>
      1 ≤ (p.1 0).2 ∧ (∀ i, (p.1 i).2 ≤ p.2 i) ∧ ∀ i, p.2 i ≤ (p.1 i).1⟩)

run_elab do
  assertFailure (← `(show Problem ((Fin 2 → ℝ × ℝ) × (Fin 2 → ℝ)) (OrderDual ℝ) from
    ⟨fun p => Real.log (p.1 0).1, fun p =>
      1 ≤ (p.1 1).2 ∧ (∀ i, (p.1 i).2 ≤ p.2 i) ∧ ∀ i, p.2 i ≤ (p.1 i).1⟩))

-- The structural product rule needs the coordinate guard inside the affine sum.
def weightedLogForm (a : ℝ) (_ha : 0 ≤ a) := max_dcp_form_for%
  (show Problem (Fin 3 → ℝ) (OrderDual ℝ) from
    ⟨fun x => ∑ i, Real.log (a * x i + 1), fun x => ∀ i, 0 ≤ x i⟩)

-- The complete bridge supplies the index used to specialize the lower bound.
def reindexedLogForm (j : Fin 2 → Fin 3) := max_dcp_form_for%
  (show Problem (((Fin 3 → ℝ) × (Fin 2 → ℝ)) × ℝ) (OrderDual ℝ) from
    ⟨fun x => Real.log x.2, fun x =>
      (∀ k, 1 ≤ x.1.1 k) ∧ x.1.1 (j 0) ≤ x.1.2 0 ∧ x.1.2 0 ≤ x.2⟩)

def directBoundAfterReindexingForm (j : Fin 2 → Fin 2) := max_dcp_form_for%
  (show Problem (Fin 2 → ℝ) (OrderDual ℝ) from
    ⟨fun x => Real.log (x 0), fun x => (∀ i, x (j i) ≤ x i) ∧ 1 ≤ x 0⟩)

def fixedCoordinatesLogForm := max_dcp_form_for%
  (show Problem (Fin 2 → ℝ) (OrderDual ℝ) from
    ⟨fun x => Real.log (x 0), fun x => ∀ i, 1 + ![1, 2] i ≤ x i⟩)

def matrixCoordinatesLogForm := max_dcp_form_for%
  (show Problem (Fin 2 → Fin 2 → ℝ) (OrderDual ℝ) from
    ⟨fun x => Real.log (x 0 0), fun x => x = ![![1, 2], ![3, 4]]⟩)

def emptyFamilyForm := dcp_form_for%
  (show Problem ℝ ℝ from
    ⟨fun _ => 0, fun x => ∀ i ∈ (∅ : Finset ℕ), Real.log x ≤ (i : ℝ)⟩)

-- Only the affine guards are available to the objective, in either row order.
run_elab do
  for term in #[
      ← `(show Problem ℝ (OrderDual ℝ) from
        ⟨fun x => Real.log (Real.sqrt x), fun x => 1 ≤ Real.sqrt x ∧ 0 ≤ x⟩),
      ← `(show Problem ℝ (OrderDual ℝ) from
        ⟨fun x => Real.log (Real.sqrt x), fun x => 0 ≤ x ∧ 1 ≤ Real.sqrt x⟩)] do
    let presentation ← presentationFor (← Affine.elaborate term) .maximize
    let .error error ← buildForm presentation
      | throwError "nonlinear constraint supplied a domain condition"
    unless ← isDefEq error.expression presentation.objective do
      throwError "the square-root row should be certified on the affine domain"

def chainedGuardProblem : Problem ℝ ℝ where
  objective x := -Real.log (Real.sqrt x)
  feasible x := 1 ≤ Real.log (Real.sqrt x) ∧ 1 ≤ Real.sqrt x ∧ 0 ≤ x

private def rootDomain : CertifiedDomain chainedGuardProblem.feasible :=
  .positive (AffineMap.id ℝ ℝ) fun _ hx =>
    Real.sqrt_pos.mp (lt_of_lt_of_le zero_lt_one hx.2.1)

-- Explicit positivity suffices for both a nonlinear row and the objective.
def chainedGuardForm : DCP.Form chainedGuardProblem := dcp_form_rows% chainedGuardProblem using
  [fun x : ℝ => 1 ≤ Real.log (Real.sqrt x), fun x : ℝ => 1 ≤ Real.sqrt x, fun x : ℝ => 0 ≤ x]
  (domain := rootDomain)

example : chainedGuardForm.data.toProblem = chainedGuardProblem := chainedGuardForm.represents
example (x : ℝ) : (chainedGuardForm.data.rows (0 : Fin 3)).predicate x ↔
    1 ≤ Real.log (Real.sqrt x) := Iff.rfl
example (x : ℝ) : (chainedGuardForm.data.rows (1 : Fin 3)).predicate x ↔
    1 ≤ Real.sqrt x := Iff.rfl
example (x : ℝ) : (chainedGuardForm.data.rows (2 : Fin 3)).predicate x ↔ 0 ≤ x := Iff.rfl

run_elab do
  assertFailure (← `(chainedGuardProblem)) .minimize
  assertFailure (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => 0 ≤ Real.log x ∧ 1 ≤ x - Real.exp (-x)⟩))

def intervalGuardForm := max_dcp_form_for%
  (show Problem ℝ (OrderDual ℝ) from
    ⟨Real.sqrt, fun x => x ∈ Set.Icc 1 (Real.sqrt x + 1)⟩)

example (x : ℝ) : (intervalGuardForm.data.rows (0 : Fin 1)).predicate x ↔
    x ∈ Set.Icc 1 (Real.sqrt x + 1) := Iff.rfl

-- A nonlinear epigraph supplies nonnegativity only through an explicit proof.
private def squareEpigraph : Problem (ℝ × ℝ) (OrderDual ℝ) :=
  ⟨fun p => Real.sqrt p.2, fun p => p.1 ^ 2 ≤ p.2⟩

private def epigraphDomain : CertifiedDomain squareEpigraph.feasible :=
  .lowerBound AffineMap.snd 0 fun p h => (sq_nonneg p.1).trans h

run_elab do
  let presentation ← presentationFor (mkConst ``squareEpigraph) .maximize
  rejectForm presentation
  discard <| requireForm presentation { domain? := some (mkConst ``epigraphDomain) }

def sqrtProblem : Problem ℝ (OrderDual ℝ) where
  objective := Real.sqrt
  feasible x := 0 ≤ x

def sqrtForm : DCP.Form sqrtProblem := max_dcp_form_for% sqrtProblem

example : (0 : ℝ) ∈ sqrtForm.data.domain := by
  apply sqrtForm.data.feasible_mem_domain 0
  change sqrtForm.data.toProblem.feasible 0
  rw [sqrtForm.represents]
  exact le_rfl

example : sqrtForm.data.objective 0 = 0 := by
  have h := congrArg (fun p : Problem ℝ ℝ => p.objective 0) sqrtForm.represents
  simpa [sqrtProblem] using h

private def entropy (x : ℝ) : ℝ := Real.negMulLog x

@[morew_dcp] private def entropyAtom : Atom (Set.Ici 0) .concave entropy where
  sound := Real.concaveOn_negMulLog

def entropyProblem : Problem ℝ (OrderDual ℝ) where
  objective := entropy
  feasible x := 0 ≤ x

def entropyForm : DCP.Form entropyProblem := max_dcp_form_for% entropyProblem

example : entropyForm.data.toProblem.feasible 0 := by
  rw [entropyForm.represents]
  exact le_rfl

example : entropyForm.data.objective 0 = 0 := by
  have h := congrArg (fun p : Problem ℝ ℝ => p.objective 0) entropyForm.represents
  simpa [entropyProblem, entropy] using h

def unrestrictedProblem : Problem ℝ ℝ where
  objective x := x ^ 2
  feasible _ := True

def emptyForm := dcp_form_rows% unrestrictedProblem using []
def trueRowForm := dcp_form_for% unrestrictedProblem
example : emptyForm.data.rowCount = 0 := rfl
example : trueRowForm.data.rowCount = 1 := rfl
example : emptyForm.data.toProblem = unrestrictedProblem := emptyForm.represents

def abstractSpaceForm (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] :=
  dcp_form_rows% (show Problem X ℝ from ⟨fun _ => 0, fun _ => True⟩) using []

def DecisionAlias (n : ℕ) := Fin n → ℝ

def aliasForm (n : ℕ) :=
  dcp_form_rows% (show Problem (DecisionAlias n) ℝ from ⟨fun _ => 0, fun _ => True⟩) using []

example (n : ℕ) : (aliasForm n).data.rowCount = 0 := rfl

-- Feasibility alone does not establish a circular guard or make an open set convex.
run_elab do
  for term in #[
      ← `(show Problem ℝ (OrderDual ℝ) from ⟨Real.log, fun _ => True⟩),
      ← `(show Problem ℝ (OrderDual ℝ) from ⟨Real.log, fun _ => 1 ≤ (0 : ℝ)⟩),
      ← `(show Problem ℝ (OrderDual ℝ) from ⟨Real.log, fun x => 0 ≤ x⟩),
      ← `(show Problem (ℝ × ℝ) (OrderDual ℝ) from
        ⟨fun p => Real.log p.1, fun p => p.1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ 0 ≤ p.2⟩),
      ← `(show Problem ℝ (OrderDual ℝ) from ⟨Real.log, fun x => 0 ≤ Real.log x⟩),
      ← `(show Problem ℝ (OrderDual ℝ) from ⟨Real.sqrt, fun x => 0 ≤ Real.sqrt x⟩),
      ← `(show Problem ℝ (OrderDual ℝ) from ⟨fun _ => 0, fun x => x ≠ 0⟩)] do
    assertFailure term
  assertFailure (← `(fun s : Finset (Fin 2) =>
    show Problem (Fin 2 → ℝ) (OrderDual ℝ) from
      ⟨fun x => Real.log (x 0), fun x => ∀ i ∈ s, 1 ≤ x i⟩)) .maximize 1

run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ ℝ from ⟨id, fun x => x ≠ 0⟩))
  let presentation ← presentationFor source
  let .error error ← buildForm presentation
    | throwError "unsupported row was certified"
  unless ← isDefEq error.expression presentation.constraints[0]!.predicate do
    throwError "constraint failure did not identify its source predicate"

private def hiddenBound (x : ℝ) : Prop := 1 ≤ x

run_elab do
  assertFailure (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => hiddenBound x⟩))
  assertFailure (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => letI : LE ℝ := ⟨fun _ _ => True⟩; 1 ≤ x⟩))

-- Manual certificates are checked on their own domains, then restricted by assembly.
private def identityOn (d : CertifiedDomain (fun x : ℝ => 0 ≤ x)) : CertifiedMin (@id ℝ) where
  domain := d.domain
  domain_convex := d.domain_convex
  derivation := (Derivation.affine d.domain_convex (AffineMap.id ℝ ℝ)).weaken .affineConvex

-- A supplied domain can be opaque to automatic evidence discovery.
run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ ℝ from ⟨id, fun x => 0 ≤ x⟩))
  let presentation ← presentationFor source
  let objective ← Affine.elaborate (← `(identityOn))
  forallTelescope (← inferType objective) fun args _ => do
    let manual := mkApp objective args[0]!
    rejectForm presentation { objective? := some manual }
    discard <| requireForm presentation { objective? := some manual, domain? := some args[0]! }

private def manualObjective : CertifiedMax Real.log where
  domain := Set.Ioi 0
  domain_convex := convex_Ioi 0
  derivation := .atom Atoms.log

run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => x ∈ Set.Ioc 0 2⟩))
  let presentation ← presentationFor source .maximize
  let objective ← Affine.elaborate (← `(manualObjective))
  let type ← mkAppM ``PartialOrder #[mkConst ``Real]
  withLocalDecl `foreignOrder .instImplicit type fun _ => do
    discard <| requireForm presentation { objective? := some objective }

private def manualMinObjective : CertifiedMin (fun x : ℝ => -Real.log x) where
  domain := Set.Ioi 0
  domain_convex := convex_Ioi 0
  derivation := (Derivation.atom Atoms.log).neg

private def manualBound : CertifiedConstraint (fun x : ℝ => x ≤ 3) where
  domain := Set.Ici 0
  domain_convex := convex_Ici 0
  derivation := .le
    ((Derivation.affine (convex_Ici 0) (AffineMap.id ℝ ℝ)).weaken .affineConvex)
    ((Derivation.const (convex_Ici 0) 3).weaken
      (.trans .constantAffine .affineConcave))

private def narrowObjective : CertifiedMax Real.log where
  domain := Set.Ioi 1
  domain_convex := convex_Ioi 1
  derivation := (Derivation.atom Atoms.log).restrict
    (fun _ hx => zero_lt_one.trans hx) (convex_Ioi 1)

private def strictSqrtObjective : CertifiedMax Real.sqrt where
  domain := Set.Ioi 0
  domain_convex := convex_Ioi 0
  derivation := (Derivation.atom Atoms.sqrt).restrict Set.Ioi_subset_Ici_self (convex_Ioi 0)

run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => 1 ≤ x ∧ x ≤ 3⟩))
  let rows ← #[← `(fun x : ℝ => 1 ≤ x), ← `(fun x : ℝ => x ≤ 3)].mapM Affine.elaborate
  let presentation ← presentationFor source .maximize (some rows)
  let objective ← Affine.elaborate (← `(manualObjective))
  let bound ← Affine.elaborate (← `(manualBound))
  discard <| requireForm presentation { objective? := some objective, constraints := #[none, some bound] }
  let minimum ← Affine.elaborate (← `(show Problem ℝ ℝ from
    ⟨fun x => -Real.log x, fun x => 1 ≤ x ∧ x ≤ 3⟩))
  discard <| requireForm (← presentationFor minimum .minimize (some rows))
    { objective? := some (← Affine.elaborate (← `(manualMinObjective))),
      constraints := #[none, some bound] }
  rejectForm presentation { objective? := some (← Affine.elaborate (← `(narrowObjective))) }
  rejectForm { presentation with sense := .minimize } { objective? := some objective }
  rejectForm { presentation with objective := ← Affine.elaborate (← `(fun x : ℝ => Real.log x + 1)) }
    { objective? := some objective }
  rejectForm presentation { objective? := some bound }
  rejectForm presentation { constraints := #[some bound, none] }
  rejectForm presentation { constraints := #[some bound] }
  let unknown ← mkFreshExprMVar (← inferType objective)
  rejectForm presentation { objective? := some unknown }
  unless !(← unknown.mvarId!.isAssigned) do
    throwError "form assembly assigned an unresolved manual certificate"
  rejectForm (← presentationFor (← Affine.elaborate (← `(sqrtProblem))) .maximize)
    { objective? := some (← Affine.elaborate (← `(strictSqrtObjective))) }

-- Manual certificates retain their scalar-action instance even for constant objectives.
run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ ℝ from ⟨fun _ => 1, fun _ => True⟩))
  let presentation ← presentationFor source
  let (canonicalGroup, canonicalModule) ← Morew.Elab.Affine.Space.canonicalSpace (mkConst ``Real)
  withLocalDecl `foreignModule .instImplicit (← inferType canonicalModule) fun foreignModule => do
    let type ← mkAppOptM ``CertifiedMin #[some (mkConst ``Real), some canonicalGroup,
      some foreignModule, some presentation.objective]
    withLocalDeclD `certificate type fun certificate => do
      unless (← inferType certificate).containsFVar foreignModule.fvarId! do
        throwError "manual algebra regression did not retain the nonstandard module"
      rejectForm presentation { objective? := some certificate }

private def groupedCertificate : CertifiedConstraint (fun x : ℝ => 0 ≤ x ∧ x ≤ 3) where
  domain := Set.univ
  domain_convex := convex_univ
  derivation := .convexSet (by
    change Convex ℝ (Set.univ ∩ Set.Icc (0 : ℝ) 3)
    exact convex_univ.inter (convex_Icc 0 3))

run_elab do
  let presentation ← presentationFor (← Affine.elaborate (← `(boundedProblem)))
  discard <| requireForm presentation
    { constraints := #[some (← Affine.elaborate (← `(groupedCertificate)))] }

-- A manual row still supplies its affine guards. Exhaustion cannot silently drop them.
run_elab do
  let presentation ← presentationFor (mkConst ``boundedProblem)
  let objective ← Affine.elaborate (← `(show CertifiedMin (fun x : ℝ => x ^ 2) from
    ⟨Set.univ, convex_univ, .atom Atoms.square⟩))
  let manual : ManualCertificates :=
    { objective? := some objective, constraints := #[some (mkConst ``groupedCertificate)] }
  let session ← AnalysisContext.create
  let .ok _ ← session.decomposeConstraint presentation.constraints[0]!.predicate
    | throwError "could not measure row decomposition"
  let maxWork := session.config.maxWork - (← session.remaining)
  let before ← getMCtx
  let .error error ← buildForm presentation manual (some { maxWork })
    | throwError "manual certificates hid exhaustion during guard admission"
  assertExprMVarStateUnchanged before "guard admission at exhaustion"
  unless error.reason.hasTag (· == `morew.dcp.stepLimit) do
    throwError "lost the work limit failure: {error.reason}"
  discard <| requireForm presentation manual

private def groupedInterval (x : ℝ) : Prop := x ∈ Set.Icc 1 4 ∧ Real.log x = Real.log x

private def intervalCertificate : CertifiedConstraint groupedInterval where
  domain := Set.univ
  domain_convex := convex_univ
  derivation := .convexSet (by
    have same : {x | groupedInterval x} = Set.Icc (1 : ℝ) 4 := by ext x; simp [groupedInterval]
    rw [same, Set.univ_inter]
    exact convex_Icc _ _)

run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => x ∈ Set.Icc 1 4 ∧ Real.log x = Real.log x⟩))
  let certificate ← Affine.elaborate (← `(intervalCertificate))
  discard <| requireForm (← presentationFor source .maximize) { constraints := #[some certificate] }

-- A supplied certificate can retain a complete named predicate outside automatic syntax.
private def hiddenBoundCertificate : CertifiedConstraint hiddenBound where
  domain := Set.univ
  domain_convex := convex_univ
  derivation := .le
    ((Derivation.const convex_univ 1).weaken (.trans .constantAffine .affineConvex))
    ((Derivation.affine convex_univ (AffineMap.id ℝ ℝ)).weaken .affineConcave)

run_elab do
  let source ← Affine.elaborate (← `(show Problem ℝ (OrderDual ℝ) from
    ⟨Real.log, fun x => 1 ≤ x ∧ hiddenBound x⟩))
  let rows ← #[← `(fun x : ℝ => 1 ≤ x), ← `(fun x : ℝ => hiddenBound x)].mapM Affine.elaborate
  let presentation ← presentationFor source .maximize (some rows)
  let certificate ← Affine.elaborate (← `(hiddenBoundCertificate))
  discard <| requireForm presentation { constraints := #[none, some certificate] }

end

end MorewTest.DCP.Form
