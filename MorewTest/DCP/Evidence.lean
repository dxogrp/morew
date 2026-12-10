/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Evidence
import Morew.Core
import MorewTest.ElabSupport
import Lean.Meta.Tactic.AuxLemma

/-! DCP domain evidence preserves exact propositions, finite support, and caller state. -/

namespace MorewTest.DCP.Evidence

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open Matrix

private meta def checkEvidenceExpr (goal : Expr) (success : Bool := true)
    (facts : Array Expr := #[]) (maxSteps : Nat := 4096) : MetaM Unit := do
  let before ← getMCtx
  let proof? ← Evidence.prove? goal facts (maxSteps := maxSteps)
  MorewTest.assertExprMVarStateUnchanged before "DCP evidence"
  match proof?, success with
  | some proof, true =>
    MorewTest.checkCompleteWithKernel proof "incomplete DCP evidence"
    unless ← isDefEq (← inferType proof) goal do
      throwError "DCP evidence proves the wrong proposition"
  | none, false => pure ()
  | some _, false => throwError "unexpected evidence for {goal}"
  | none, true => throwError "missing evidence for {goal}"

private meta def checkEvidence (term : TSyntax `term) (success : Bool := true)
    (facts : Array Expr := #[]) (maxSteps : Nat := 4096) : TermElabM Unit := do
  let expression ← MorewTest.Affine.elaborate term
  lambdaTelescope expression fun _ goal => checkEvidenceExpr goal success facts maxSteps

-- Failed membership search leaves its simp rules usable by later attempts.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (p : Prop) (_ : PLift ((0 : ℕ) ∈ (Set.univ : Set ℕ) → p)) => p))
  let impossible ← MorewTest.Affine.elaborate (← `((0 : ℕ) ∈ (∅ : Set ℕ)))
  let membership ← MorewTest.Affine.elaborate (← `((0 : ℕ) ∈ (Set.univ : Set ℕ)))
  lambdaTelescope statement fun parameters goal => do
    let implication ← mkProjection parameters[1]! `down
    let rules : Evidence.RuleProvider := fun target prove use => do
      unless target == goal do return none
      unless (← prove impossible).isNone do return none
      let some proof ← prove membership | return none
      use (mkApp implication proof)
    let before ← getMCtx
    let some proof ← Evidence.prove? goal (rules := rules)
      | throwError "true membership failed after false membership"
    MorewTest.assertExprMVarStateUnchanged before "DCP membership alternatives"
    MorewTest.checkCompleteWithKernel proof "incomplete membership-based evidence"
    unless ← isDefEq (← inferType proof) goal do
      throwError "membership-based evidence proves the wrong proposition"

-- Membership evidence also works when an exported pass follows an internal pass.
run_cmd Lean.Elab.Command.liftTermElabM <| withDeclNameForAuxNaming `MorewMembershipVisibility do
  let goal ← MorewTest.Affine.elaborate (← `((0 : ℕ) ∈ (Set.univ : Set ℕ)))
  withoutExporting (checkEvidenceExpr goal)
  withExporting (checkEvidenceExpr goal)

run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `((0 : ℝ) ≤ 2))
  checkEvidence (← `((-2 : ℝ) < 0))
  checkEvidence (← `(fun x : ℝ => fun (_ : 0 < x) => 0 ≤ x))
  checkEvidence (← `(fun x : ℝ => fun (_ : x < 0) => x ≠ 0))
  checkEvidence (← `(fun x : ℝ => fun (_ : 0 < x) => (0 : ℝ) ≠ x))
  checkEvidence (← `(fun x : ℝ => fun (_ : 0 ≤ x) => -x ≤ 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 < x) (_ : 0 ≤ y) => 0 < x + y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) (_ : y < 0) => 0 < x - y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x ≤ 0) (_ : y ≤ 0) => 0 ≤ x * y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x ≤ 0) (_ : 0 ≤ y) => x / y ≤ 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 < x) (_ : y < 0) => x / y < 0))
  checkEvidence (← `(fun x : ℝ => fun (_ : x < 0) => x⁻¹ < 0))
  checkEvidence (← `(fun x : ℝ => 0 ≤ |x|))
  checkEvidence (← `(fun x : ℝ => fun (_ : 0 < x) => 0 < |x|))
  checkEvidence (← `(fun x : ℝ => 0 ≤ x⁺))
  checkEvidence (← `(fun x : ℝ => fun (_ : 0 < x) => 0 < x⁺))
  checkEvidence (← `(fun x : ℝ => 0 ≤ x ^ 2))
  checkEvidence (← `(fun x : ℝ => fun (_ : x ≠ 0) => 0 < x ^ 2))
  checkEvidence (← `(fun x : ℝ => 0 < Real.exp x))
  checkEvidence (← `(fun x : ℝ => 0 ≤ Real.sqrt x))
  checkEvidence (← `(fun x : ℝ => fun (_ : 0 < x) => 0 < Real.sqrt x))
  checkEvidence (← `(fun x : ℝ => 0 < Real.sqrt x)) false
  checkEvidence (← `(fun x : ℝ => fun (_ : 0 ≤ x) => 0 < x)) false

-- Intrinsic signs must not spend their allowance specializing unrelated bounds.
run_cmd Lean.Elab.Command.liftTermElabM do
  let source ← MorewTest.Affine.elaborate (← `(fun (f : ℕ → ℝ) (x y : ℝ) =>
    0 < Real.exp x + Real.exp y))
  let bound ← MorewTest.Affine.elaborate (← `(fun (f : ℕ → ℝ) (k : ℕ) =>
    ∀ i, f i + (k : ℝ) ≤ 1000))
  lambdaTelescope source fun locals goal => do
    let bounds := (Array.range 30).map fun k =>
      (`bound, bound.beta #[locals[0]!, mkNatLit k])
    withLocalDeclsDND bounds fun _ => checkEvidenceExpr goal (maxSteps := 256)

-- Structural signs can combine with a local bound on the other summand.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (a x y : ℝ) (_ : 0 < a) (_ : 0 < x) (_ : 1 ≤ y) =>
    0 < a * x + y - 1))
  checkEvidence (← `(fun (x y w : ℝ) (_ : 0 < x) (_ : 0 < y) (_ : 1 ≤ w) =>
    0 < min x y + w - 1))
  checkEvidence (← `(fun (x y w : ℝ) (_ : x < 0) (_ : y < 0) (_ : w ≤ 1) =>
    0 < 1 - (max x y + w)))
  checkEvidence (← `(fun (a b x y : ℝ) (_ : a < 0) (_ : 0 < b) (_ : x ≤ y) =>
    0 < y - (x + a * b)))
  checkEvidence (← `(fun (x w : ℝ) (_ : 1 ≤ x + (1 / 2 : ℝ)) (_ : 1 ≤ w) =>
    0 < Real.sqrt x + w - 1))
  checkEvidence (← `(fun (x y w : ℝ) (_ : x ≤ y) (_ : 2 ≤ w) =>
    2 < Real.sqrt (y + 1 - (x + 1 / 2)) + w))
  checkEvidence (← `(fun (x y w : ℝ) (_ : x ≤ y) (_ : 2 ≤ w) =>
    2 < Real.sqrt (y - x + 1 / 2) + w))
  checkEvidence (← `(fun (x y : Fin 2 → ℝ) (i : Fin 2) (w : ℝ)
    (_ : ∀ j, 1 ≤ x j + y j) (_ : 2 ≤ w) => 2 < Real.sqrt (x i + y i) + w))
  checkEvidence (← `(fun (x y : ℝ) (_ : 0 < x) (_ : 2 ≤ y) => 2 < x ^ 2 + y))
  checkEvidence (← `(fun (x y : ℝ) (_ : 0 < x) (_ : 2 ≤ y) => 2 < |x| + y))

-- A sum sign can use an index and membership opened for its summand.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (s : Finset ℕ) (w : ℕ → ℝ) (x : ℝ)
    (_ : ∀ i ∈ s, 0 ≤ w i) (_ : 2 ≤ x) => 1 ≤ x + ∑ i ∈ s, w i))
  checkEvidence (← `(fun (s : Finset ℕ) (w : ℕ → ℝ) (x : ℝ)
    (_ : s = ∅) (_ : 2 ≤ x) => 1 ≤ x + ∑ i ∈ s, w i))

-- A failed intrinsic pass leaves capacity for a bound on the whole expression.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x : ℕ → ℝ) (i : ℕ)
    (_ : ∀ j, 1 ≤ x j + x j + x j + x j + x j + x j + x j + x j + x j + x j) =>
    0 < x i + x i + x i + x i + x i + x i + x i + x i + x i + x i)) (maxSteps := 256)
  checkEvidence (← `(fun (x : ℕ → ℝ) (i : ℕ)
    (_ : ∀ j, 1 ≤ Real.exp (x j) + Real.exp (x j) + Real.exp (x j) +
      Real.exp (x j) + Real.exp (x j) + Real.exp (x j) + Real.exp (x j) + x j) =>
    0 < Real.exp (x i) + Real.exp (x i) + Real.exp (x i) + Real.exp (x i) +
      Real.exp (x i) + Real.exp (x i) + Real.exp (x i) + x i)) (maxSteps := 256)

-- Linear evidence accepts both orientations of canonical real order.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun x : ℝ => fun (_ : x ≥ 1) => 0 < x))
  checkEvidence (← `(fun x : ℝ => fun (_ : x > 1) => 0 < x))
  checkEvidence (← `(fun x : ℝ => fun (_ : 1 ≤ x) => x > 0))
  checkEvidence (← `(fun x : ℝ => fun (_ : @GE.ge ℝ ⟨fun a b => b ≤ a⟩ x 1) => 0 < x)) false

private noncomputable abbrev affineMargin (x : ℝ) : ℝ := x + 1

-- Reducible aliases preserve the connections between linear comparisons.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x y : ℝ) (_ : 1 ≤ x + 1) (_ : x + 1 ≤ y) => 0 < y))
  checkEvidence (← `(fun (x y : ℝ) (_ : 1 ≤ affineMargin x) (_ : x + 1 ≤ y) => 0 < y))
  checkEvidence (← `(fun (x y : ℝ) (_ : affineMargin x ≤ y) (_ : 1 ≤ x + 1) => 0 < y))
  checkEvidence (← `(fun (x y : ℝ) (_ : 1 ≤ x) (_ : x ≤ y + 1) => 0 < affineMargin y))
  checkEvidence (← `(fun (x y : ℝ) (_ : 1 ≤ y) (_ : y ≤ 2 * affineMargin x - 2) => 0 < x))

-- Linear evidence uses bounds connected to the requested comparison.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x y : ℝ) (_ : x ≤ 0) (_ : 1 ≤ x) => 0 < y)) false
  checkEvidence (← `(fun (x y z : ℝ) (_ : y ≤ z) (_ : x ≤ 0) (_ : 1 ≤ y) => 0 < z))

private abbrev Weight := ℝ

run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x : ℝ) (_ : 1 ≤ (2 : Weight) • x) => 0 < x))
  checkEvidence (← `(fun (a b : ℝ) (_ : 1 ≤ a • b) => 0 < a * b))
  checkEvidence (← `(fun (x : ℝ) (_ : 1 ≤ (2 : ℕ) • x) => 0 < x))
  checkEvidence (← `(fun (x : ℝ) (_ : 1 ≤ ((3 / 2 : ℚ) : ℝ) * x) => 0 < x))
  checkEvidence (← `(fun (x : ℝ) (_ : 1 ≤ @HSMul.hSMul ℕ ℝ ℝ ⟨fun _ a => -a⟩ 2 x) => 0 < x))
    false

-- Specialize finite facts at coordinates mentioned by a relevant comparison.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (t : ℝ)
    (_ : ∀ i, 1 ≤ x i) (_ : x 0 ≤ t) => 0 < t))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (t : ℝ) (s : Finset (Fin 2))
    (_ : ∀ i ∈ s, 1 ≤ x i) (_ : x 0 ≤ t) (_ : (0 : Fin 2) ∈ s) => 0 < t))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (t : ℝ) (s : Finset (Fin 2))
    (_ : ∀ i ∈ s, 1 ≤ x i) (_ : x 0 ≤ t) => 0 < t)) false
  checkEvidence (← `(fun (a : Fin 3 → ℝ) (b : Fin 2 → ℝ) (j : Fin 2 → Fin 3) (t : ℝ)
    (_ : ∀ k, 1 ≤ a k) (_ : a (j 0) ≤ b 0) (_ : b 0 ≤ t) => 0 < t))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (_ : ∀ i, ![1, 2] i ≤ x i) => 0 < x 0))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (_ : ∀ i, 1 + ![1, 2] i ≤ x i) => 0 < x 0))
  checkEvidence (← `(fun (x : Fin 2 → Fin 2 → ℝ)
    (_ : ∀ i j, x i j = ![![1, 2], ![3, 4]] i j) => 0 < x 0 0))
  checkEvidence (← `(fun (n : ℕ) (i : Fin n) (y : Fin n → ℝ) (z : ℝ)
    (_ : 1 ≤ z) (_ : z ≤ y ⟨i.rev.val, i.rev.isLt⟩) => 0 < y i.rev))

-- A local index alone does not determine where to specialize a bound.
run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← MorewTest.Affine.elaborate (← `(fun (ι : Type) (i : ι) (a : ι → ℝ) (t : ℝ)
    (_ : ∀ j, 1 ≤ a j) (_ : ∀ j, a j ≤ t) => 0 < t))
  lambdaTelescope expression fun args goal => do
    let before ← getMCtx
    let .error .unavailable ← Evidence.proveWithBudget goal (pure true)
      | throwError "DCP evidence guessed the index of a bound"
    MorewTest.assertExprMVarStateUnchanged before "DCP evidence with an unanchored bound"
    checkEvidenceExpr goal (facts := #[mkApp args[5]! args[1]!])

-- Match the coordinate in a requested comparison before exploring other indices.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (s : ℕ → Finset ℕ) (u v : ℕ → ℕ → ℝ)
    (a : ℝ) (i j : ℕ) (_ : j ∈ s i) (_ : ∀ i, ∀ j ∈ s i, u i j ≤ v i j)
    (_ : ∀ i, ∀ j ∈ s i, v i j ≤ 2) (_ : 3 ≤ a) => u i j < a)) (maxSteps := 96)
  checkEvidence (← `(fun (n : ℕ) (s : Fin n → Finset (Fin n)) (i j : Fin n)
    (_ : j ∈ s i) => Set.MapsTo (fun x : Fin n → Fin n → ℝ => x i j)
      (Set.univ ∩ {x | ∀ i, ∀ j ∈ s i, 0 ≤ x i j} ∩ {x | ∀ i, ∀ j ∈ s i, x i j ≤ 2})
      (Set.Iio 3))) (maxSteps := 512)
  checkEvidence (← `(fun (n : ℕ) (s : Fin n → Finset (Fin n)) (i j : Fin n) =>
    Set.MapsTo (fun x : Fin n → Fin n → ℝ => x i j)
      {x | ∀ i, ∀ j ∈ s i, x i j ≤ 2} (Set.Iio 3))) false
  checkEvidence (← `(fun (n : ℕ) (s : Fin n → Finset (Fin n)) (i j : Fin n)
    (_ : j ∈ s i) => Set.MapsTo (fun x : Fin n → Fin n → ℝ => x i j)
      {x | ∀ i, ∀ j ∈ s i, x i j ≤ 3} (Set.Iio 3))) false
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (x : ℕ → ℝ)
    (_ : ∀ j ∈ s, 2 < x j) (_ : i ∈ s) => 1 ≤ x i))
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (x : ℕ → ℝ)
    (_ : ∀ j ∈ s, 2 = x j) (_ : i ∈ s) => x i < 3))
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (x : ℕ → ℝ)
    (_ : ∀ j ∈ s, 2 = x j) (_ : i ∈ s) => 2 < x i)) false

-- Scoped bounds can contribute facts before the other end of the chain is known.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (u v : ℕ → ℝ) (i : ℕ)
    (_ : ∀ i, u i ≤ v i + 0) (_ : ∀ i, u i ≤ v i + 1) (_ : ∀ i, u i ≤ v i + 2)
    (_ : ∀ i, u i ≤ v i + 3) (_ : ∀ i, u i ≤ v i + 4) (_ : ∀ i, u i ≤ v i + 5)
    (_ : ∀ i, u i ≤ v i + 6) (_ : ∀ i, u i ≤ v i + 7) (_ : ∀ i, u i ≤ v i + 8)
    (_ : ∀ i, u i ≤ v i + 9) (_ : ∀ i, v i ≤ 1) => u i < 3))
  checkEvidence (← `(fun (u v : ℕ → ℝ) (i : ℕ)
    (_ : ∀ i, v i - 0 ≤ u i) (_ : ∀ i, v i - 1 ≤ u i) (_ : ∀ i, v i - 2 ≤ u i)
    (_ : ∀ i, 1 ≤ v i) => 0 < u i)) (maxSteps := 512)

-- A scoped bound can combine with a supplied sign at its other endpoint.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (u : ℕ → ℝ) (a : ℝ) (i : ℕ)
    (_ : ∀ j, Real.exp a ≤ u j) => 0 < u i)) false
  checkEvidence (← `(fun (u : ℕ → ℝ) (a : ℝ) (i : ℕ)
    (_ : 0 < Real.exp a) (_ : ∀ j, Real.exp a ≤ u j) => 0 < u i))

-- Checking one bound's sign must leave room for subsequent candidate bounds.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (j : Fin 2 → Fin 2)
    (_ : ∀ i, x (j i) ≤ x i) (_ : 1 ≤ x 0) => 0 < x 0))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (j : Fin 2 → Fin 2)
    (_ : ∀ i, x (j i) ≤ x i) (_ : ∀ i, 1 ≤ x i) => 0 < x 0))

-- A bound on the whole expression can establish its sign without establishing
-- any sign for its individual summands.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (n : ℕ) (x y : Fin n → ℝ) (i : Fin n)
    (_ : ∀ i, 1 ≤ x i + y i) => 0 < x i + y i))
  checkEvidence (← `(fun (n : ℕ) (s : Fin n → Finset (Fin n)) (i j : Fin n)
    (_ : j ∈ s i) (a : ℝ) (_ : 0 < a) => Set.MapsTo
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) => x.1 i + x.2 j)
      (Set.univ ∩ { x | ∀ i, ∀ j ∈ s i, a ≤ x.1 i + x.2 j }) (Set.Ioi 0)))
  checkEvidence (← `(fun (n : ℕ) (s : Fin n → Finset (Fin n)) (i j : Fin n)
    (_ : j ∈ s i) (a b : ℝ) (_ : b ≤ a) (_ : 1 ≤ b) => Set.MapsTo
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) => x.1 i + x.2 j)
      (Set.univ ∩ { x | ∀ i, ∀ j ∈ s i, a ≤ x.1 i + x.2 j }) (Set.Ioi 0)))
  checkEvidence (← `(fun (n : ℕ) (s : Fin n → Finset (Fin n)) (i j : Fin n)
    (_ : j ∈ s i) (a b : ℝ) (_ : b ≤ a ∧ 1 ≤ b) => Set.MapsTo
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) => x.1 i + x.2 j)
      (Set.univ ∩ { x | ∀ i, ∀ j ∈ s i, a ≤ x.1 i + x.2 j }) (Set.Ioi 0)))
  checkEvidence (← `(fun (n : ℕ) (x y : Fin n → ℝ) (i : Fin n)
    (_ : ∀ i, x i + y i = 1) => 0 < x i + y i))
  checkEvidence (← `(fun (n : ℕ) (s : Fin n → Finset (Fin n)) (i j : Fin n)
    (_ : j ∈ s i) => Set.MapsTo
      (fun x : (Fin n → ℝ) × (Fin n → ℝ) => x.1 i + x.2 j)
      (Set.univ ∩ { x | ∀ i, ∀ j ∈ s i, (1 : ℝ) = x.1 i + x.2 j }) (Set.Ioi 0)))

-- Numeric evidence uses the goal's canonical real order despite unrelated local instances.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun [LT ℝ] => @LT.lt ℝ Real.instLT 0 2))
  checkEvidence (← `(fun [LE ℝ] [LT ℝ] [Preorder ℝ] => @LE.le ℝ Real.instLE 0 2))
  checkEvidence (← `(fun [LT ℝ] => @LT.lt ℝ inferInstance 0 2)) false
  checkEvidence (← `(@LT.lt ℝ ⟨fun a b => b < a⟩ 0 2)) false

-- Local lets may close numeric goals, including chains of arithmetic values.
run_cmd Lean.Elab.Command.liftTermElabM do
  let two ← MorewTest.Affine.elaborate (← `((2 : ℝ)))
  let lowerBound ← MorewTest.Affine.elaborate (← `(fun a : ℝ => 1 ≤ a))
  let strictBound ← MorewTest.Affine.elaborate (← `(fun a : ℝ => 2 < a))
  let successor ← MorewTest.Affine.elaborate (← `(fun a : ℝ => a + 1))
  let reversedBound ← MorewTest.Affine.elaborate
    (← `(fun a : ℝ => @LE.le ℝ ⟨fun x y => y ≤ x⟩ 1 a))
  withLetDecl `a (mkConst ``Real) two fun a => do
    checkEvidenceExpr (lowerBound.beta #[a])
    checkEvidenceExpr (strictBound.beta #[a]) false
    withLetDecl `b (mkConst ``Real) a fun b => do
      checkEvidenceExpr (lowerBound.beta #[b])
      checkEvidenceExpr (reversedBound.beta #[b]) false
      withLetDecl `c (mkConst ``Real) (successor.beta #[b]) fun c => do
        checkEvidenceExpr (strictBound.beta #[c])
  withLocalDeclD `a (mkConst ``Real) fun a => do
    withLetDecl `b (mkConst ``Real) a fun b => do
      checkEvidenceExpr (lowerBound.beta #[b]) false

run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) (_ : 0 ≤ y) => 0 ≤ x • y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x ≤ 0) (_ : y ≤ 0) => 0 ≤ x • y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x ≤ 0) (_ : 0 ≤ y) => x • y ≤ 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) (_ : y ≤ 0) => x • y ≤ 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 < x) (_ : 0 < y) => 0 < x • y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x < 0) (_ : y < 0) => 0 < x • y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x < 0) (_ : 0 < y) => x • y < 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 < x) (_ : y < 0) => x • y < 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) (_ : 0 ≤ y) => 0 < x • y)) false

run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) => 0 ≤ max x y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ y) => 0 ≤ max x y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x ≤ 0) (_ : y ≤ 0) => max x y ≤ 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 < x) => 0 < max x y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 < y) => 0 < max x y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x < 0) (_ : y < 0) => max x y < 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) (_ : 0 ≤ y) => 0 ≤ min x y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x ≤ 0) => min x y ≤ 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : y ≤ 0) => min x y ≤ 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 < x) (_ : 0 < y) => 0 < min x y))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x < 0) => min x y < 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : y < 0) => min x y < 0))
  checkEvidence (← `(fun x y : ℝ => fun (_ : x ≤ 0) => max x y ≤ 0)) false
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) => 0 ≤ min x y)) false
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) (_ : 0 ≤ y) => 0 < min x y)) false
  checkEvidence (← `(fun x y : ℝ => fun (_ : x ≤ 0) (_ : y ≤ 0) => max x y < 0)) false

-- Unrelated supplied ranges must leave capacity for elementary sign rules.
run_cmd Lean.Elab.Command.liftTermElabM do
  let exponential ← MorewTest.Affine.elaborate (← `(show
    Set.MapsTo (fun x : ℝ => Real.exp x) Set.univ (Set.Ioi 0)
    from fun x _ => Real.exp_pos x))
  let square ← MorewTest.Affine.elaborate (← `(show
    Set.MapsTo (fun x : ℝ => x ^ 2) Set.univ (Set.Ici 0)
    from fun x _ => (sq_nonneg x : (0 : ℝ) ≤ x ^ 2)))
  for facts in #[#[exponential, square], #[square, exponential]] do
    checkEvidence (← `(Set.MapsTo (fun x : ℝ => max (Real.exp x) (x ^ 2))
      Set.univ (Set.Ici 0))) (facts := facts) (maxSteps := 256)
    checkEvidence (← `(Set.MapsTo (fun x : ℝ => max (x ^ 2) (Real.exp x))
      Set.univ (Set.Ici 0))) (facts := facts) (maxSteps := 256)

private noncomputable def shifted (x : ℝ) : ℝ := x + 1
private def supported (s : Finset ℕ) (i : ℕ) : Prop := i ∈ s

-- The fallback still matches facts through ordinary definitional aliases.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun x : ℝ => fun (_ : 0 ≤ shifted x) => 0 ≤ x + 1))
  checkEvidence (← `(fun x : ℝ => fun (_ : 0 ≤ x + 1) => 0 ≤ shifted x))

-- Infer a fact's unused index from a premise in scope, retaining alternatives and aliases.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (s : Finset ℕ) (i j : ℕ) (P : ℕ → Prop) (Q : Prop)
    (_ : i ∈ s) (_ : j ∈ s) (_ : P j) (_ : ∀ k ∈ s, P k → Q) => Q))
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (P : Prop)
    (_ : i ∈ s) (_ : ∀ j, supported s j → P) => P))
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (P : Prop)
    (_ : i ∈ s) (_ : ∀ j, supported s j → P) => P)) false (maxSteps := 1)
  checkEvidence (← `(fun (s : Finset ℕ) (P : Prop) (_ : ∀ i ∈ s, P) => P)) false
  checkEvidence (← `(fun (P : Prop) (_ : ∀ i ∈ (∅ : Finset ℕ), P) => P)) false
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (P : Prop)
    (_ : i ∈ s ∧ True) (_ : ∀ j ∈ s, P) => P))
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (P : Prop)
    (_ : True ∧ (i ∈ s ∧ True)) (_ : ∀ j, supported s j → P) => P))
  checkEvidence (← `(fun (s : Finset ℕ) (i j : ℕ) (P : ℕ → Prop) (Q : Prop)
    (_ : i ∈ s ∧ j ∈ s) (_ : P j) (_ : ∀ k ∈ s, P k → Q) => Q))
  checkEvidence (← `(fun (s t : Finset ℕ) (i : ℕ) (P : Prop)
    (_ : i ∈ t ∧ True) (_ : ∀ j ∈ s, P) => P)) false
  checkEvidence (← `(fun (s : Finset ℕ) (P : Prop)
    (_ : True ∧ True) (_ : ∀ j ∈ s, P) => P)) false
  checkEvidence (← `(fun (P : Prop)
    (_ : True ∧ True) (_ : ∀ j ∈ (∅ : Finset ℕ), P) => P)) false

-- Conjunctions retain quantified facts and all of their enclosing scope premises.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (f : ℕ → ℝ) (_ : (∀ i, 0 ≤ f i) ∧ True) => 0 ≤ f 0))
  checkEvidence (← `(fun (s t : Finset ℕ) (i j : ℕ) (P : ℕ → ℕ → Prop)
    (_ : i ∈ s) (_ : j ∈ t) (_ : ∀ k ∈ s, True ∧ (∀ l ∈ t, P k l)) => P i j))
  checkEvidence (← `(fun (s t : Finset ℕ) (i j : ℕ) (P : ℕ → ℕ → Prop)
    (_ : i ∈ s) (_ : ∀ k ∈ s, True ∧ (∀ l ∈ t, P k l)) => P i j)) false
  checkEvidence (← `(fun (s t : Finset ℕ) (i j : ℕ) (P : ℕ → ℕ → Prop)
    (_ : j ∈ t) (_ : ∀ k ∈ s, True ∧ (∀ l ∈ t, P k l)) => P i j)) false
  checkEvidence (← `(fun (D : Set ℝ) (f : ℝ → ℝ)
    (_ : Set.MapsTo f D (Set.Ici 0) ∧ True) =>
    Set.MapsTo (fun x => f x + 1) D (Set.Ioi 0)))
  checkEvidence (← `(fun (D E : Set ℝ) (f : ℝ → ℝ)
    (_ : Set.MapsTo f E (Set.Ici 0) ∧ True) =>
    Set.MapsTo (fun x => f x + 1) D (Set.Ioi 0))) false
  checkEvidence (← `(fun (n : ℕ) => Set.MapsTo (fun x : Fin n → ℝ => x)
    ((Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ))) ∩ Set.univ)
    (Set.pi Set.univ (fun _ => Set.Ici (0 : ℝ)))))
  checkEvidence (← `(fun (n : ℕ) => Set.MapsTo (fun x : Fin n → ℝ => x)
    ((Set.pi Set.univ (fun _ => Set.Ici (0 : ℝ))) ∩ Set.univ)
    (Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ))))) false

-- Nested scopes infer indices from complete premises and retain failed alternatives.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (s t : Finset ℕ) (i j k : ℕ) (P : ℕ → Prop) (Q : Prop)
    (_ : (i ∈ s ∧ j ∈ s) ∧ k ∈ t) (_ : P j)
    (_ : ∀ a, supported s a → True ∧ (∀ b, supported t b → P a → Q)) => Q))
  checkEvidence (← `(fun (s t : Finset ℕ) (i j : ℕ) (P : ℕ → Prop) (Q : Prop)
    (_ : i ∈ s ∧ j ∈ s) (_ : P j)
    (_ : ∀ a, supported s a → True ∧ (∀ b, supported t b → P a → Q)) => Q)) false
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (Q : Prop)
    (_ : i ∈ s) (_ : ∀ a, supported s a → True ∧ False) => Q))
  checkEvidence (← `(fun (s : Finset ℕ) (Q : Prop)
    (_ : ∀ a, supported s a → True ∧ False) => Q)) false
  checkEvidence (← `(fun (s t : Finset ℕ) (P : Prop)
    (_ : ∀ i ∈ t, i ∈ s) (_ : ∀ i ∈ s, P) => P)) false

-- Backtracking preserves spent work; exhausted searches preserve caller state.
run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← MorewTest.Affine.elaborate (← `(fun (s : Finset ℕ) (i j : ℕ)
    (P : ℕ → Prop) (Q : Prop) (_ : i ∈ s ∧ j ∈ s) (_ : P j)
    (_ : ∀ k, supported s k → P k → Q) => Q))
  lambdaTelescope expression fun _ goal => do
    let used ← IO.mkRef 0
    let charge (limit : Nat) : MetaM Bool := do
      let spent ← used.get
      if spent ≥ limit then return false
      used.set (spent + 1)
      return true
    let before ← getMCtx
    let some proof ← Evidence.prove? goal (spend? := some (charge 4096))
      | throwError "scoped evidence failed with sufficient budget"
    MorewTest.checkCompleteWithKernel proof "incomplete scoped evidence"
    MorewTest.assertExprMVarStateUnchanged before "scoped evidence"
    let spent ← used.get
    unless spent > 1 do throwError "scoped evidence did not charge its search"
    used.set 0
    if (← Evidence.prove? goal (spend? := some (charge (spent - 1)))).isSome then
      throwError "scoped evidence succeeded without its required budget"
    unless (← used.get) == spent - 1 do throwError "scoped evidence restored spent work"
    MorewTest.assertExprMVarStateUnchanged before "exhausted scoped evidence"
    let some proof ← Evidence.prove? goal
      | throwError "exhausted scoped evidence affected the next search"
    MorewTest.checkCompleteWithKernel proof "incomplete evidence after exhaustion"
    MorewTest.assertExprMVarStateUnchanged before "evidence after exhaustion"

run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (s : Finset ℕ) (w : ℕ → ℝ)
    (_ : ∀ i ∈ s, 0 ≤ w i) (x : ℝ) (_ : 0 ≤ x) => 0 ≤ ∑ i ∈ s, w i * x))
  checkEvidence (← `(fun (s : Finset ℕ) (w : ℕ → ℝ)
    (_ : ∀ i ∈ s, w i ≤ 0) => (∑ i ∈ s, w i) ≤ 0))
  checkEvidence (← `(fun (s : Finset ℕ) (t : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (_ : ∀ i ∈ s, ∀ j ∈ t i, 0 ≤ w i j) (x : ℝ) (_ : 0 ≤ x) =>
    0 ≤ ∑ i ∈ s, ∑ j ∈ t i, w i j * x))
  checkEvidence (← `(fun (s t : Finset ℕ) (w : ℕ → ℝ)
    (_ : ∀ i ∈ t, 0 ≤ w i) => 0 ≤ ∑ i ∈ s, w i)) false
  checkEvidence (← `(fun (w : ℕ → ℝ) => 0 ≤ ∑ i ∈ (∅ : Finset ℕ), w i))

run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(Set.MapsTo (fun x : ℝ => Real.exp x) Set.univ (Set.Ioi 0)))
  checkEvidence (← `(Set.MapsTo (fun x : ℝ => Real.sqrt x) (Set.Ioi 0) (Set.Ioi 0)))
  checkEvidence (← `(Set.MapsTo (fun x : ℝ => |x|) Set.univ (Set.Ici 0)))
  checkEvidence (← `(Set.MapsTo (fun x : ℝ => x) (Set.Icc 0 1) (Set.Ici 0)))
  checkEvidence (← `(Set.MapsTo (fun x : ℝ => x) (Set.Ici 0 ∩ Set.Iic 1) (Set.Icc 0 1)))
  checkEvidence (← `(fun (n : ℕ) => Set.MapsTo (fun x : Fin n → ℝ => x)
    (Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)))
    (Set.pi Set.univ (fun _ => Set.Ici (0 : ℝ)))))
  checkEvidence (← `(fun (D : Set ℝ) (f : ℝ → ℝ)
    (_ : Set.MapsTo f D (Set.Ioi 0)) => Set.MapsTo (fun x => Real.sqrt (f x)) D (Set.Ioi 0)))
  checkEvidence (← `(fun (s : Finset ℕ) (D : Set ℝ) (f : ℕ → ℝ → ℝ)
    (_ : ∀ i ∈ s, Set.MapsTo (f i) D (Set.Ici 0)) =>
    Set.MapsTo (fun x => ∑ i ∈ s, f i x) D (Set.Ici 0)))
  checkEvidence (← `(fun (s : Finset ℕ) (D : Set ℝ) (f : ℝ → ℝ)
    (_ : ∀ i ∈ s, Set.MapsTo f D (Set.Ioi 0)) =>
    Set.MapsTo (fun x => ∑ _i ∈ s, f x) D (Set.Ici 0)))
  checkEvidence (← `(fun (s : Finset ℕ) (t : ℕ → Finset ℕ) (D : Set ℝ) (f : ℝ → ℝ)
    (_ : ∀ i ∈ s, ∀ j ∈ t i, Set.MapsTo f D (Set.Ioi 0)) =>
    Set.MapsTo (fun x => ∑ i ∈ s, ∑ _j ∈ t i, f x) D (Set.Ici 0)))
  checkEvidence (← `(fun (s t : Finset ℕ) (D : Set ℝ) (f : ℝ → ℝ)
    (_ : ∀ i ∈ t, Set.MapsTo f D (Set.Ioi 0)) =>
    Set.MapsTo (fun x => ∑ _i ∈ s, f x) D (Set.Ici 0))) false
  checkEvidence (← `(fun (s : Finset ℕ) (D : Set ℝ) (f : ℝ → ℝ)
    (_ : ∀ i ∈ s, Set.MapsTo f D (Set.Ioi 0)) =>
    Set.MapsTo f D (Set.Ici 0))) false
  checkEvidence (← `(fun (n : ℕ) (D : Set ℝ) (f : Fin n → ℝ → ℝ)
    (_ : ∀ i, Set.MapsTo (f i) D (Set.Ioi 0)) =>
    Set.MapsTo (fun x i => Real.sqrt (f i x)) D
      (Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)))))
  checkEvidence (← `(Set.MapsTo (fun x : ℝ => ![Real.exp x, Real.exp (x + 1)])
    Set.univ (Set.Ici (0 : Fin 2 → ℝ))))
  checkEvidence (← `(Set.MapsTo (fun x : ℝ => ![Real.exp x, Real.exp (x + 1)])
    Set.univ (Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)))))
  checkEvidence (← `(fun (D : Set ℝ) (f g : ℝ → ℝ)
    (_ : Set.MapsTo f D (Set.Ioi 0)) (_ : Set.MapsTo g D (Set.Ioi 0)) =>
    Set.MapsTo (fun x => ![f x, g x]) D
      (Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)))))
  checkEvidence (← `(Set.MapsTo (fun _ : ℝ => (![] : Fin 0 → ℝ))
    Set.univ (Set.Ici (0 : Fin 0 → ℝ))))
  checkEvidence (← `(Set.MapsTo (fun x : ℝ => ![Real.exp x, -Real.exp x])
    Set.univ (Set.Ici (0 : Fin 2 → ℝ)))) false
  checkEvidence (← `(Set.MapsTo (fun x : ℝ => x) (Set.Ici 0) (Set.Ioi 0))) false

/-! Elementary rules preserve the actual operation and order instances. -/

run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) (_ : 0 ≤ y) =>
    0 ≤ @HAdd.hAdd ℝ ℝ ℝ ⟨fun a b => -(a + b)⟩ x y)) false
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) (_ : 0 ≤ y) =>
    0 ≤ @HSMul.hSMul ℝ ℝ ℝ ⟨fun a b => -(a * b)⟩ x y)) false
  checkEvidence (← `(fun x : ℝ => @LE.le ℝ ⟨fun a b => b < a⟩ 0 |x|)) false
  checkEvidence (← `(fun [HAdd ℝ ℝ ℝ] [LE ℝ] (x : ℝ) =>
    @LE.le ℝ inferInstance 0 x)) false
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) =>
    0 ≤ @Max.max ℝ ⟨fun a _ => -a⟩ x y)) false
  checkEvidence (← `(fun x y : ℝ => fun (_ : 0 ≤ x) (_ : 0 ≤ y) =>
    0 ≤ @Min.min ℝ ⟨fun a _ => -a⟩ x y)) false

private structure Nonnegative (x : ℝ) where
  proof : 0 ≤ x

private opaque closedSignal : ℕ → ℝ := fun _ => 1

-- A caller can supply a direct premise for an elementary rule.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : ℝ) (_ : PLift (0 < x)) => 0 < Real.sqrt x))
  lambdaTelescope statement fun parameters goal => do
    let positive ← mkProjection parameters[1]! `down
    let premise ← inferType positive
    let extra (target : Expr) : MetaM (Option Expr) := do
      return if ← isDefEq target premise then some positive else none
    let before ← getMCtx
    let some proof ← Evidence.prove? goal (extra := extra)
      | throwError "square root sign did not use the supplied premise"
    MorewTest.assertExprMVarStateUnchanged before "DCP structural premise callback"
    MorewTest.checkCompleteWithKernel proof "incomplete structural premise evidence"

-- A standalone structural sign can use bounds specialized at its operand's index.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (i : Fin 2)
    (_ : ∀ j, 1 ≤ x j) => 0 < (x i)⁻¹))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i : Fin 2)
    (_ : ∀ j ∈ s, 1 ≤ x j) (_ : i ∈ s) => 0 < (x i)⁻¹))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i : Fin 2)
    (_ : ∀ j ∈ s, 1 ≤ x j) => 0 < (x i)⁻¹)) false

private abbrev scopedMember (i : Fin 2) (s : Finset (Fin 2)) : Prop := i ∈ s

private abbrev nonzero (x : ℝ) : Prop := ¬ x = 0

-- A structural sign used by arithmetic can take an exact nonzero premise.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x w : ℝ) (_ : x ≠ 0 ∧ 2 ≤ w) => 2 < x ^ 2 + w))
  checkEvidence (← `(fun (x w : ℝ) (_ : nonzero x) (_ : 2 ≤ w) => 2 < x ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (i : Fin 2) (w : ℝ)
    (_ : ¬ x ⟨i.val, i.isLt⟩ = 0) (_ : 2 ≤ w) => 2 < x i ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (w : ℝ)
    (_ : x 0 ≠ 0) (_ : 2 ≤ w) => 2 < x 0 ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (w : ℝ)
    (_ : 0 < x 0) (_ : x 1 ≠ 0) (_ : 2 ≤ w) => 2 < x 0 ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (i : Fin 2) (w : ℝ)
    (_ : ∀ j, x j ≠ 0 ∧ True) (_ : 2 ≤ w) => 2 < x i ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (i : Fin 2) (w : ℝ)
    (_ : ∀ j, ![x j, 0] 0 = 0 → False) (_ : 2 ≤ w) => 2 < x i ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i : Fin 2) (w : ℝ)
    (_ : ∀ j ∈ s, x j ≠ 0) (_ : i ∈ s) (_ : 2 ≤ w) => 2 < x i ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i : Fin 2) (w : ℝ)
    (_ : ∀ j ∈ s, ¬ x j = 0) (_ : i ∈ s) (_ : 2 ≤ w) => 2 < x i ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i : Fin 2) (w : ℝ)
    (_ : ∀ j ∈ s, x j = 0 → False) (_ : i ∈ s) (_ : 2 ≤ w) => 2 < x i ^ 2 + w))
  checkEvidence (← `(fun (x y : Fin 2 → ℝ) (i : Fin 2) (w : ℝ)
    (_ : ∀ j, x j ≠ 0 → y j ≠ 0) (_ : ¬ x i = 0) (_ : 2 ≤ w) => 2 < y i ^ 2 + w))
  checkEvidence (← `(fun (x y : Fin 2 → ℝ) (i : Fin 2) (w : ℝ)
    (_ : ∀ j, x j ≠ 0 → y j ≠ 0) (_ : x i = 0 → False) (_ : 2 ≤ w) => 2 < y i ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i : Fin 2) (w : ℝ)
    (_ : ∀ j, scopedMember j s → x j ≠ 0) (_ : i ∈ s) (_ : 2 ≤ w) => 2 < x i ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i : Fin 2) (w : ℝ)
    (_ : ∀ j ∈ s, x j ≠ 0) (_ : scopedMember i s ∧ True)
    (_ : 2 ≤ w) => 2 < x i ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i : Fin 2) (w : ℝ)
    (_ : ∀ j ∈ s, x j ≠ 0) (_ : 2 ≤ w) => 2 < x i ^ 2 + w)) false
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i : Fin 2) (w : ℝ)
    (_ : ∀ j, (let k := j; k ∈ s) → x j ≠ 0) (_ : i ∈ s ∧ True)
    (_ : 2 ≤ w) => 2 < x i ^ 2 + w))
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i k : Fin 2) (w : ℝ)
    (_ : ∀ j, (let l := j; l ∈ s) → x j ≠ 0) (_ : k ∈ s)
    (_ : 2 ≤ w) => 2 < x i ^ 2 + w)) false
  checkEvidence (← `(fun (x : Fin 2 → ℝ) (s : Finset (Fin 2)) (i : Fin 2) (w : ℝ)
    (_ : ∀ j k, scopedMember k s → x j ≠ 0) (_ : i ∈ s)
    (_ : 2 ≤ w) => 2 < x i ^ 2 + w)) false
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x w : ℝ) (_ : PLift (x ≠ 0)) (_ : 2 ≤ w) => 2 < x ^ 2 + w))
  lambdaTelescope statement fun parameters goal => do
    let nonzero ← mkProjection parameters[2]! `down
    checkEvidenceExpr goal (facts := #[nonzero])
    let premise ← inferType nonzero
    let extra (target : Expr) : MetaM (Option Expr) :=
      pure (if target == premise then some nonzero else none)
    let before ← getMCtx
    let some proof ← Evidence.prove? goal (extra := extra)
      | throwError "square sign did not use the supplied nonzero premise"
    MorewTest.assertExprMVarStateUnchanged before "DCP structural nonzero callback"
    MorewTest.checkCompleteWithKernel proof "incomplete structural nonzero evidence"

private meta def checkRangeEvidence (goal : Expr) (ranges : Evidence.RangeProvider)
    (rules : Evidence.RuleProvider := fun _ _ _ => pure none) (maxSteps : Nat := 4096) :
    MetaM Unit := do
  let before ← getMCtx
  let some proof ← Evidence.proveWithRanges? goal (ranges := ranges) (rules := rules)
      (maxSteps := maxSteps) | throwError "missing range evidence for {goal}"
  MorewTest.assertExprMVarStateUnchanged before "DCP range search"
  MorewTest.checkCompleteWithKernel proof "incomplete DCP range proof"
  unless ← isDefEq (← inferType proof) goal do throwError "range evidence proves the wrong goal"

private def comparisonRangeProblem (u : ℕ → ℝ) : Morew.Problem ℕ ℝ :=
  ⟨u, fun _ => True⟩

-- A retained comparison uses the caller's reduction settings when finding related facts.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (u : ℕ → ℝ) (i : ℕ) (t : ℝ) (_ : (comparisonRangeProblem u).objective i < t)
      (_ : PLift (0 < 2 * (comparisonRangeProblem u).objective i)) => 0 < t))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[4]! `down
    withReducible <| checkRangeEvidence goal fun _ _ use =>
      withTransparency .default (use range)

-- A quantified range uses an index from a comparison connected to the goal.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : ℕ → ℝ) (t : ℝ) (_ : ∀ i, Nonnegative (x i))
      (_i0 _i1 _i2 _i3 _i4 _i5 _i6 _i7 _i8 _i9 _i10 _i11 _i12 _i13 _i14 _i15 : ℕ)
      (j : ℕ) (_ : x j < t) => 0 < t))
  lambdaTelescope statement fun parameters goal => do
    let range ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      let proof ← mkProjection (mkApp parameters[2]! i) `proof
      mkLambdaFVars #[i] proof
    checkRangeEvidence goal (fun _ _ use => use range) (maxSteps := 512)

-- A quantified range can specialize at an index in an affine operand.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : Fin 2 → ℝ) (i : Fin 2) (_ : PLift (∀ j, 1 ≤ x j)) => 0 < x i + 1))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[2]! `down
    checkRangeEvidence goal (fun _ _ use => use range)

-- One quantified range can supply bounds at both indices in an affine goal.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : Fin 2 → ℝ) (i j : Fin 2) (_ : PLift (∀ k, 1 ≤ x k)) => 0 < x i + x j))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[3]! `down
    let calls ← IO.mkRef (0 : Nat)
    checkRangeEvidence goal fun _ _ use => do
      calls.modify (· + 1)
      use range
    unless (← calls.get) == 1 do
      throwError "the quantified range provider was not called exactly once"

-- A closed indexed function application can also anchor an offered range.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (y : ℝ) (_ : 0 ≤ y) (_ : PLift (∀ k, 1 ≤ closedSignal k)) =>
      0 < closedSignal 0 + y))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[2]! `down
    checkRangeEvidence goal (fun _ _ use => use range)

-- One anchor can ground different comparisons at the two endpoints of a range.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : ℕ → ℕ → ℝ) (i j : ℕ) (_ : 1 ≤ x j i)
      (_ : PLift (∀ k l, x k l ≤ x l k)) => 0 < x i j))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[4]! `down
    checkRangeEvidence goal (fun _ _ use => use range)

-- A range can discharge the goal without another comparison, but cannot export
-- a proof depending on a hypothesis introduced only inside its callback.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : ℝ) (_ : Nonnegative x) => 0 ≤ x))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[1]! `proof
    checkRangeEvidence goal (fun _ _ use => use range)
    let before ← getMCtx
    let leaking : Evidence.RangeProvider := fun _ _ use =>
      withLocalDeclD `unsupported goal fun hypothesis => use hypothesis
    if (← Evidence.proveWithRanges? goal (ranges := leaking)).isSome then
      throwError "range evidence escaped its local assumption"
    MorewTest.assertExprMVarStateUnchanged before "range callback scope"
    checkRangeEvidence goal fun sources prove use => do
      if let some proof ← leaking sources prove use then return some proof
      use range

-- A range can provide a checked sign for an endpoint of a grounded comparison.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (u v : ℕ → ℝ) (i : ℕ) (_ : ∀ j, Real.sqrt (v j) ≤ u j)
      (_ : PLift (1 ≤ v i)) => 0 < u i))
  let sqrtPositive ← MorewTest.Affine.elaborate (← `(
    fun (v : ℕ → ℝ) (i : ℕ) (h : 1 ≤ v i) => Real.sqrt_pos.2 (zero_lt_one.trans_le h)))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[4]! `down
    let before ← getMCtx
    if (← Evidence.proveWithRanges? goal (ranges := fun _ _ use => use range)).isSome then
      throwError "a new range triggered sign discovery for the square-root endpoint"
    MorewTest.assertExprMVarStateUnchanged before "DCP range sign search"
    let positive := sqrtPositive.beta #[parameters[1]!, parameters[2]!, range]
    checkRangeEvidence goal (fun _ _ use => use positive)

-- Supply a complete lower bound when the bridge contains an index absent from the local comparisons.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (u v : ℕ → ℝ) (j : ℕ → ℕ) (t : ℝ)
      (_ : u 0 < t) (_ : ∀ i, 0 ≤ v i) (_ : PLift (v (j 0) ≤ u 0)) => 0 < t))
  lambdaTelescope statement fun parameters goal => do
    let range ← mkProjection parameters[6]! `down
    let indexedBound := mkApp parameters[5]! (mkApp parameters[2]! (mkNatLit 0))
    let lowerBound ← mkAppM ``le_trans #[indexedBound, range]
    let condition ← inferType lowerBound
    let extra (target : Expr) : MetaM (Option Expr) := do
      return if ← isDefEq target condition then some lowerBound else none
    let before ← getMCtx
    if (← Evidence.proveWithRanges? goal (extra := extra)
        (ranges := fun _ _ use => use range)).isSome then
      throwError "range search used an ungrounded bound or requested a residual comparison"
    MorewTest.assertExprMVarStateUnchanged before "DCP grounded range search"
    checkEvidenceExpr goal (facts := #[lowerBound])

-- Scoped comparisons do not enumerate new indices through repeated reindexing.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x y : Fin 2 → ℝ) (f : ℝ → ℝ) (j : Fin 2 → Fin 2)
      (_ : ∀ i, f (x i) ≤ y i) (_ : ∀ i, y (j i) ≤ y i)
      (_ : PLift (0 < f (x 0))) => 0 < y 0))
  lambdaTelescope statement fun parameters goal => do
    let before ← getMCtx
    let .error .unavailable ← Evidence.proveWithBudget goal (pure true)
      | throwError "reindexing did not stop at the available indices"
    MorewTest.assertExprMVarStateUnchanged before "DCP scoped index search"
    let range ← mkProjection parameters[6]! `down
    checkRangeEvidence goal (fun _ _ use => use range)

-- A failed range search visits its provider once.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (u : ℕ → ℝ) (t : ℝ) (_ : u 0 < t) => 0 < t))
  lambdaTelescope statement fun _ goal => do
    let calls ← IO.mkRef (0 : Nat)
    let ranges : Evidence.RangeProvider := fun _ _ _ => do
      calls.modify (· + 1)
      return none
    let before ← getMCtx
    if (← Evidence.proveWithRanges? goal (ranges := ranges)).isSome then
      throwError "unsupported comparison was proved"
    unless (← calls.get) == 1 do
      throwError "range search did not visit its provider exactly once"
    MorewTest.assertExprMVarStateUnchanged before "DCP range traversal"

/-! Callback proofs are checked, and generated declarations obey the transaction boundary. -/

private meta def checkCallback (fail : Bool) : TermElabM Unit := do
  let expression ← MorewTest.Affine.elaborate
    (← `(fun x : ℝ => fun (_ : Nonnegative x) => 0 ≤ x))
  lambdaTelescope expression fun parameters goal => do
    let created ← IO.mkRef (#[] : Array Name)
    let callback (target : Expr) : MetaM (Option Expr) := do
      let proof ← mkProjection parameters[1]! `proof
      unless ← isDefEq (← inferType proof) target do return none
      let proof ← mkLambdaFVars parameters proof
      let name ← mkAuxLemma [] (← inferType proof) proof (cache := false)
      created.modify (·.push name)
      return some (mkAppN (mkConst name) parameters)
    let target ← if fail then mkAppM ``And #[goal, ← mkAppM ``LT.lt #[parameters[0]!,
      (← elabTerm (← `((0 : ℝ))) none)]] else pure goal
    let before ← getMCtx
    let proof? ← Evidence.prove? target #[] callback
    MorewTest.assertExprMVarStateUnchanged before "DCP evidence callback"
    unless proof?.isSome == !fail do throwError "unexpected callback evidence result"
    if let some proof := proof? then
      MorewTest.checkCompleteWithKernel proof "incomplete callback evidence"
    let names ← created.get
    unless !names.isEmpty do throwError "DCP callback was not exercised"
    for name in names do
      unless (← getEnv).contains name == !fail do
        throwError "DCP evidence retained or discarded the wrong callback declaration"

run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (f : ℝ → ℝ) (x y : Fin 2 → ℝ)
      (_ : ∀ i, f (x i) ≤ y i) (_ : Nonnegative (f (x 0))) => 0 ≤ y 0 ∧ 0 < y 0))
  lambdaTelescope statement fun parameters goals => do
    let args := goals.getAppArgs
    if (← Evidence.prove? args[0]!).isSome then
      throwError "the comparison unexpectedly succeeds without range evidence"
    for (goal, success) in #[(args[0]!, true), (args[1]!, false)] do
      let names ← IO.mkRef (#[] : Array Name)
      let ranges : Evidence.RangeProvider := fun _ _ use => do
        let proof ← mkProjection parameters[4]! `proof
        let closed ← mkLambdaFVars parameters proof
        let name ← mkAuxLemma [] (← inferType closed) closed (cache := false)
        names.modify (·.push name)
        use (mkAppN (mkConst name) parameters)
      let before ← getMCtx
      let proof? ← Evidence.proveWithRanges? goal (ranges := ranges)
      MorewTest.assertExprMVarStateUnchanged before "DCP range callback"
      unless proof?.isSome == success do throwError "unexpected range callback evidence result"
      if let some proof := proof? then
        MorewTest.checkCompleteWithKernel proof "incomplete range callback evidence"
        unless ← isDefEq (← inferType proof) goal do
          throwError "range callback evidence proves the wrong proposition"
      let created ← names.get
      unless !created.isEmpty do throwError "DCP range callback was not exercised"
      for name in created do
        unless (← getEnv).contains name == success do
          throwError "DCP evidence retained or discarded the wrong range callback declaration"

run_cmd Lean.Elab.Command.liftTermElabM do
  checkCallback false
  checkCallback true
  let hole ← mkFreshExprMVar (mkConst ``Real)
  let goal ← mkAppM ``LE.le #[← elabTerm (← `((0 : ℝ))) none, hole]
  let before ← getMCtx
  if (← Evidence.prove? goal).isSome then throwError "incomplete goal was accepted"
  MorewTest.assertExprMVarStateUnchanged before "incomplete DCP evidence"
  let goal ← elabTerm (← `((0 : ℝ) ≤ 1)) none
  let before ← getMCtx
  let names ← IO.mkRef (#[] : Array Name)
  let callback (target : Expr) : MetaM (Option Expr) := do
    let name ← mkAuxLemma [] (mkConst ``True) (mkConst ``True.intro) (cache := false)
    names.modify (·.push name)
    return some (← mkSorry target true)
  -- The invalid callback is ignored; the closed numerical goal still has a checked proof.
  let some proof ← Evidence.prove? goal #[] callback | throwError "numeric evidence failed"
  MorewTest.checkCompleteWithKernel proof "callback placeholder escaped"
  MorewTest.assertExprMVarStateUnchanged before "invalid DCP evidence callback"
  let created ← names.get
  unless !created.isEmpty do throwError "the invalid callback was not exercised"
  for name in created do
    if (← getEnv).contains name then
      throwError "invalid DCP evidence callback retained an auxiliary declaration"
  let chargeCalls ← IO.mkRef 0
  let denied : MetaM Bool := do
    chargeCalls.modify (· + 1)
    return false
  if (← Evidence.prove? goal #[] (fun _ => pure none) 0 (some denied)).isSome then
    throwError "zero evidence budget was ignored"
  unless (← chargeCalls.get) == 0 do
    throwError "exhausted local evidence budget consulted the external spender"
  let before ← getMCtx
  let providerCalls ← IO.mkRef 0
  let provider (_ : Expr) : MetaM (Option Expr) := do
    providerCalls.modify (· + 1)
    return none
  if (← Evidence.prove? goal #[] provider 4096 (some denied)).isSome then
    throwError "external evidence budget was ignored"
  unless (← chargeCalls.get) == 1 && (← providerCalls.get) == 0 do
    throwError "external evidence refusal did not stop the search"
  MorewTest.assertExprMVarStateUnchanged before "external DCP evidence budget"

-- An impossible coordinate enumeration preserves enough budget for a supplied rule.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (_ : PLift (∀ i : Fin 100, i.val ≤ 98)) => ∀ i : Fin 100, i.val ≤ 98))
  lambdaTelescope statement fun parameters goal => do
    let supplied ← mkProjection parameters[0]! `down
    let rules : Evidence.RuleProvider := fun target _ use => do
      if target == goal then use supplied else pure none
    let before ← getMCtx
    let some proof ← Evidence.prove? goal (maxSteps := 64) (rules := rules)
      | throwError "impossible enumeration exhausted the supplied rule's allowance"
    MorewTest.checkCompleteWithKernel proof "invalid finite evidence fallback"
    MorewTest.assertExprMVarStateUnchanged before "finite evidence preflight"

-- The shared-budget entry distinguishes failed proof search from resource limits.
run_cmd Lean.Elab.Command.liftTermElabM do
  let goal ← MorewTest.Affine.elaborate (← `((0 : ℝ) < 0))
  let structural ← MorewTest.Affine.elaborate (← `(fun x : ℝ => 2 < x ^ 2 + x))
  let before ← getMCtx
  let .error .steps ← Evidence.proveWithBudget goal (pure false)
    | throwError "shared evidence step refusal was not reported"
  let .error .unavailable ← Evidence.proveWithBudget goal (pure true)
    | throwError "unsupported evidence was reported as a resource failure"
  lambdaTelescope structural fun _ goal => do
    let remaining ← IO.mkRef (1 : Nat)
    let charge : MetaM Bool := do
      if (← remaining.get) == 0 then return false
      remaining.set 0
      return true
    let .error .steps ← Evidence.proveWithBudget goal charge
      | throwError "a speculative pass lost the caller's step refusal"
  let mut deep := Lean.mkConst ``True
  for _ in [:65] do
    deep ← mkArrow (mkConst ``Real) deep
  let .error .depth ← Evidence.proveWithBudget deep (pure true)
    | throwError "evidence obligation depth limit was not reported"
  let timeout (_ : Expr) : MetaM (Option Expr) := do
    Core.throwMaxHeartbeat `evidenceTest `maxHeartbeats (← readThe Core.Context).maxHeartbeats
    return none
  let .error .heartbeats ← Evidence.proveWithBudget goal (pure true) (extra := timeout)
    | throwError "local evidence heartbeat limit was not reported"
  MorewTest.assertExprMVarStateUnchanged before "detailed evidence failure"

end MorewTest.DCP.Evidence
