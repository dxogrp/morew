/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import MorewTest.DCP.Evidence.Support

/-! Connected comparison evidence and scoped bounds at matched indices. -/

namespace MorewTest.DCP.Evidence

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open Matrix

-- Follow the observed coordinate through two related families without
-- specializing the unrelated bounds at every fixed coordinate of f.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (f g x y : ℕ → ℝ) (i : ℕ)
    (_ : 0 ≤ f 0) (_ : 0 ≤ f 1) (_ : 0 ≤ f 2) (_ : 0 ≤ f 3)
    (_ : ∀ j, g j ≤ 1) (_ : ∀ j, g j ≤ 2) (_ : ∀ j, g j ≤ 3) (_ : ∀ j, g j ≤ 4)
    (_ : ∀ j, x j ≤ y j) (_ : ∀ j, y j ≤ 1) => x i < 2)) (maxSteps := 80)

-- Quantified comparisons can refer to a projection or permutation of the
-- observed tuple, and use both the subtype index and its value.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (i j : Fin 3) (f : Fin 3 → ℝ) (g : Fin 3 → Fin 3 → ℝ)
    (_ : ∀ k l, f k ≤ g k l) (_ : 1 ≤ f i) => 0 < g i j))
  checkEvidence (← `(fun (i j : Fin 3) (f g : Fin 3 → Fin 3 → ℝ)
    (_ : ∀ k l, f l k ≤ g k l) (_ : 1 ≤ f j i) => 0 < g i j))
  checkEvidence (← `(fun (s : Finset ℕ) (i : s) (f : ℕ → ℝ) (g : s → ℝ)
    (_ : ∀ k : s, f k ≤ g k) (_ : 1 ≤ f i) => 0 < g i))

-- Transfer the observed coordinate in either direction. A different
-- support needs its own membership proof.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (s : Finset ℕ) (i : s) (f : ℕ → ℝ) (g : s → ℝ)
    (_ : ∀ k : s, f k ≤ g k) (_ : ∀ k : s, 1 ≤ f k) => 0 < g i))
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (_ : i ∈ s) (f : ℕ → ℝ) (g : s → ℝ)
    (_ : ∀ k : s, g k ≤ f k) (_ : ∀ k : s, 1 ≤ g k) => 0 < f i))
  checkEvidence (← `(fun (s t : Finset ℕ) (i : t) (hi : i.val ∈ s) (f : ℕ → ℝ) (g : s → ℝ)
    (_ : ∀ k : s, g k ≤ f k) (_ : 1 ≤ g ⟨i.val, hi⟩) => 0 < f i.val))
  checkEvidence (← `(fun (s t : Finset ℕ) (i : s) (f : ℕ → ℝ) (g : s → ℝ)
    (_ : ∀ k : s, f k ≤ g k) (_ : ∀ k ∈ t, 1 ≤ f k) => 0 < g i)) false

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

private noncomputable abbrev weighted (x y : ℝ) := 2 * x + y

-- A compiled literal and a normalized cast can have different instance proofs.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x y : ℝ) (_ : 1 ≤ ((2 : ℕ) : ℝ) * x + y) => 0 < weighted x y))
  checkEvidence (← `(fun (x y : ℝ) (_ : 0 < 2 * x + y) => 0 < ((2 : ℕ) : ℝ) * x + y))
  checkEvidence (← `(fun (x y : ℝ) (_ : 1 ≤ (2 : ℕ) • x + y) => 0 < weighted x y))
  checkEvidence (← `(fun (x y : ℝ) (_ : 1 ≤ ((1 / 2 : ℚ) : ℝ) * x + y) =>
    0 < (1 / 2) * x + y))
  checkEvidence (← `(fun (x y : ℝ) (_ : 1 ≤ @Nat.cast ℝ ⟨fun _ => 7⟩ 2 * x + y) =>
    0 < weighted x y)) false

-- A subtype carries its support. A bare index still needs a membership.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (s : Finset ℕ) (g : ℕ → ↥s) (x : ℕ → ℝ)
    (_ : ∀ i, 0 < x (g i).val) (j : ℕ) => 0 ≤ x (g j).val))
  checkEvidence (← `(fun (s : Finset ℕ) (i : s) (x : s → ℝ)
    (_ : ∀ j : s, 1 ≤ x j) => 0 < x i))
  checkEvidence (← `(fun (s : Finset ℕ) (i : s) (x : ℕ → ℝ)
    (_ : ∀ j ∈ s, 1 ≤ x j) => 0 < x i))
  checkEvidence (← `(fun (s t : Finset ℕ) (i : t) (x : ℕ → ℝ)
    (_ : ∀ j ∈ s, 1 ≤ x j) => 0 < x i)) false
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (x : ℕ → ℝ)
    (_ : ∀ j : s, 1 ≤ x j) => 0 < x i)) false
  checkEvidence (← `(fun (s t : Finset ℕ) (i : t) (x : ℕ → ℝ)
    (_ : ∀ j : s, 1 ≤ x j) (_ : i.val ∈ s) => 0 < x i))
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (x : ℕ → ℝ)
    (_ : ∀ j : s, x j ≠ 0) (_ : i ∈ s) => 0 < x i ^ 2))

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
  checkEvidence (← `(fun (x y : Fin 2 → ℝ) (t : ℝ)
    (_ : ∀ i j, 1 ≤ x i + y j) (_ : x 0 + y 1 ≤ t) => 0 < t))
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
    let .error .unavailable ← Evidence.Search.prove goal {}
      | throwError "DCP evidence guessed the index of a bound"
    MorewTest.assertExprMVarStateUnchanged before "DCP evidence with an unanchored bound"
    checkEvidenceExpr goal (facts := #[mkApp args[5]! args[1]!])

-- Match the coordinate in a requested comparison before exploring other indices.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (s : ℕ → Finset ℕ) (u v : ℕ → ℕ → ℝ)
    (a : ℝ) (i j : ℕ) (_ : j ∈ s i) (_ : ∀ i, ∀ j ∈ s i, u i j ≤ v i j)
    (_ : ∀ i, ∀ j ∈ s i, v i j ≤ 2) (_ : 3 ≤ a) => u i j < a))
  checkEvidence (← `(fun (n : ℕ) (s : Fin n → Finset (Fin n)) (i j : Fin n)
    (_ : j ∈ s i) => Set.MapsTo (fun x : Fin n → Fin n → ℝ => x i j)
      (Set.univ ∩ {x | ∀ i, ∀ j ∈ s i, 0 ≤ x i j} ∩ {x | ∀ i, ∀ j ∈ s i, x i j ≤ 2})
      (Set.Iio 3)))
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
    (_ : ∀ i, 1 ≤ v i) => 0 < u i))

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

-- Arbitrary implications and generated coordinates do not enlarge the evidence index.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (i : ℕ) (P : ℕ → Prop) (Q : Prop)
    (_ : P i) (_ : ∀ j, P j → Q) => Q)) false
  checkEvidence (← `(fun (i : ℕ) (next : ℕ → ℕ) (f g : ℕ → ℝ)
    (_ : ∀ j, f (next j) ≤ g j) (_ : ∀ j, 1 ≤ f j) => 0 < g i)) false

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
    (_ : ∀ j, x j ≠ 0 → y j ≠ 0) (_ : ¬ x i = 0) (_ : 2 ≤ w) => 2 < y i ^ 2 + w)) false
  checkEvidence (← `(fun (x y : Fin 2 → ℝ) (i : Fin 2) (w : ℝ)
    (_ : ∀ j, x j ≠ 0 → y j ≠ 0) (_ : x i = 0 → False) (_ : 2 ≤ w) => 2 < y i ^ 2 + w)) false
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

end MorewTest.DCP.Evidence
