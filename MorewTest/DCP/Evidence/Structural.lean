/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import MorewTest.DCP.Evidence.Support

/-! Numeric, structural-sign, and membership evidence with exact typed operations. -/

namespace MorewTest.DCP.Evidence

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open Matrix

-- A closed bound may reuse the same sum many times.
open Qq in
run_elab do
  let mut total : Q(ℝ) := q(1)
  for _ in [:20] do total := q($total + $total)
  checkEvidenceExpr q(0 < $total)
  checkEvidenceExpr q(0 < (2 : ℕ) • ((2 / 3 : ℚ) : ℝ))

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

-- Either side can supply strict positivity without strengthening every summand.
run_cmd Lean.Elab.Command.liftTermElabM do
  let source ← MorewTest.Affine.elaborate (← `(fun (x y : ℝ) (_ : 0 ≤ x) (_ : 0 < y) =>
    fun a : ℝ => 0 < a + y ∧ 0 < y + a))
  lambdaBoundedTelescope source 4 fun args goal => do
    let mut total := args[0]!
    for _ in [:9] do total ← mkAppM ``HAdd.hAdd #[total, total]
    checkEvidenceExpr (goal.beta #[total])
  checkEvidence (← `(fun (a x y : ℝ) (_ : 0 < a) (_ : x ≤ 0) (_ : y < 0) =>
    a * x + y * a < 0))
  checkEvidence (← `(fun (a x y : ℝ) (_ : 0 < a) (_ : x ≤ 0) (_ : y ≤ 0) =>
    a * x + y * a < 0)) false

-- A square is nonnegative without any hypotheses. The final summand
-- supplies strictness even when the sum of squares is shared.
open Qq in
run_elab do
  withLocalDeclDQ `x q(ℝ) fun x => do
    withLocalDeclDQ `y q(ℝ) fun y => do
      let mut sum : Q(ℝ) := q($x ^ 2)
      for _ in [:16] do sum := q($sum + $sum)
      withLocalDeclD `hy q(1 ≤ $y) fun _ => do
        checkEvidenceExpr q(0 < $sum + $y)
        checkEvidenceExpr q(-($sum + $y) < 0)
      -- A bound can also supply strictness for a sum of distinct squares.
      let mut shifted : Q(ℝ) := q($x ^ 2)
      for i in [:12] do
        let k : Q(ℝ) ← mkNumeral q(ℝ) (i + 1)
        shifted := q($shifted + ($x + $k) ^ 2)
      withLocalDeclD `hy q(1 ≤ $y) fun _ => checkEvidenceExpr q(0 < $shifted + $y)

-- One signed operand suffices even when the other contains shared extrema.
open Qq in
run_elab do
  withLocalDeclDQ `x q(ℝ) fun x => do
    let mut value : Q(ℝ) := x
    for _ in [:6] do value := q(max ($value + 1) ($value - 1))
    checkEvidenceExpr q(0 ≤ max $value (Real.exp $x))
    checkEvidenceExpr q(0 ≤ max $value ($x ^ 2 + 1))
    checkEvidenceExpr q(0 ≤ Finset.univ.sup' Finset.univ_nonempty ![$value, (0 : ℝ)])
      (maxSteps := 64)
    let steps ← IO.mkRef (0 : Nat)
    let charge := do
      steps.modify (· + 1)
      return decide ((← steps.get) ≤ 4096)
    let .error .unavailable ← Evidence.Search.prove q(0 ≤ $value) { charge }
      | throwError "expected no sign proof for the shared maximum"
    checkEvidenceExpr q(min (-$value) (-Real.exp $x) < 0)

private abbrev nonzero (x : ℝ) := x ≠ 0
private abbrev supported (s : Finset ℕ) (i : ℕ) := i ∈ s
private abbrev positiveDefinite (P : Matrix (Fin 2) (Fin 2) ℝ) := P.PosDef

-- A predicate abbreviation may occur on either side of the lookup.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x : ℝ) (_ : 0 < x) => nonzero x))
  checkEvidence (← `(fun (x : ℝ) (_ : nonzero x) => x ≠ 0))
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (_ : supported s i) => i ∈ s))
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (_ : i ∈ s) => supported s i))
  checkEvidence (← `(fun (P : Matrix (Fin 2) (Fin 2) ℝ) (_ : P.PosDef) => positiveDefinite P))

-- Real powers preserve strict and nonstrict positivity of their bases.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (x p : ℝ) (_ : 0 ≤ x) => 0 ≤ Real.rpow x p))
  checkEvidence (← `(fun (x p : ℝ) (_ : 0 ≤ x) => 0 ≤ x ^ p))
  checkEvidence (← `(fun (x p : ℝ) (_ : 0 < x) => 0 < Real.rpow x p))
  checkEvidence (← `(fun (x p : ℝ) (_ : 0 < x) => 0 < x ^ p))
  checkEvidence (← `(fun (x p : ℝ) (_ : 0 ≤ x) => 0 < x ^ p)) false
  checkEvidence (← `(fun (x p : ℝ) (_ : 0 < x) => 0 < @HPow.hPow ℝ ℝ ℝ ⟨fun a _ => -a⟩ x p)) false

-- Skipping a split on the first sum leaves the pointwise proof of the second available.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (f g : Fin 100 → ℝ) (_ : ∀ i, 0 ≤ g i) =>
    0 ≤ max (∑ i, f i) (∑ i, g i))) (maxSteps := 60)

-- A symbolic index requires every entry to satisfy the requested sign.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun i : Fin 3 => 0 ≤ (![1, 0, 3] : Fin 3 → ℝ) i))
  checkEvidence (← `(fun i : Fin 3 => 0 < (![1, 0, 3] : Fin 3 → ℝ) i)) false
  checkEvidence (← `(fun i : Fin 2 => 0 < (![![-1, 2], ![0, 3]] : Fin 2 → Fin 2 → ℝ) i 1))

-- Matrix evidence retains the matrix and the support of each quantified premise.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ)
    (_ : P.PosDef) => P.PosSemidef))
  checkEvidence (← `(fun n => Set.MapsTo (fun P : Matrix (Fin n) (Fin n) ℝ => P)
    {P | P.PosSemidef} {P | P.IsSymm}))
  checkEvidence (← `(fun (n : ℕ) (s : Finset ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (_ : ∀ i ∈ s, (A i).IsSymm) (x : ℕ → ℝ) => (∑ i ∈ s, x i • A i).IsSymm))
  checkEvidence (← `(fun (n : ℕ) (s t : Finset ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (_ : ∀ i ∈ s, (A i).IsSymm) (x : ℕ → ℝ) => (∑ i ∈ t, x i • A i).IsSymm)) false

-- Positive definiteness requires a strictly positive margin on the same matrix.
run_cmd Lean.Elab.Command.liftTermElabM do
  checkEvidence (← `(fun (s : Finset ℕ) (A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (_ : ∀ i : s, (A i + B i - 1).PosSemidef) (j : ℕ) (_ : j ∈ s) => (A j + B j).PosDef))
  checkEvidence (← `(fun (s : Finset ℕ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (_ : ∀ i : s, (A i - 1).PosSemidef) (j : ℕ) => (A j).PosDef)) false
  checkEvidence (← `(fun n => Set.MapsTo (fun P : Matrix (Fin n) (Fin n) ℝ => P)
    {P | (P - 1).PosSemidef} {P | P.PosDef}))
  checkEvidence (← `(fun (n : ℕ) (ε : ℝ) (_ : 0 < ε) =>
    Set.MapsTo (fun P : Matrix (Fin n) (Fin n) ℝ => P)
      {P | (P - ε • 1).PosSemidef} {P | P.PosDef}))
  checkEvidence (← `(fun (s : Finset ℕ) (δ : ℕ → ℝ) (_ : ∀ i ∈ s, 0 < δ i)
    (i : ℕ) (_ : i ∈ s) => Set.MapsTo (fun P : Matrix (Fin 2) (Fin 2) ℝ => P)
      {P | ∀ j ∈ s, (P - δ j • 1).PosSemidef} {P | P.PosDef}))
  checkEvidence (← `(fun (s : Finset ℕ) (δ : ℕ → ℝ) (_ : ∀ i ∈ s, 0 < δ i) =>
    Set.MapsTo (fun P : Matrix (Fin 2) (Fin 2) ℝ => P)
      {P | ∀ j ∈ s, (P - δ j • 1).PosSemidef} {P | P.PosDef})) false
  checkEvidence (← `(fun (P Q : Matrix (Fin 2) (Fin 2) ℝ)
    (_ : P.PosSemidef) (_ : (Q - 1).PosSemidef) => P.PosDef)) false
  checkEvidence (← `(fun (P : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ)
    (_ : 0 ≤ ε) (_ : (P - ε • 1).PosSemidef) => P.PosDef)) false
  checkEvidence (← `(fun (P : Matrix (Fin 2) (Fin 2) ℝ)
    (_ : (P - @HSMul.hSMul ℝ (Matrix (Fin 2) (Fin 2) ℝ) _
      ⟨fun _ _ => 0⟩ 1 1).PosSemidef) => P.PosDef)) false
  checkEvidence (← `(Set.MapsTo (fun p : Matrix (Fin 2) (Fin 2) ℝ × ℝ => p.1)
    {p | 0 < p.2 ∧ (p.1 - p.2 • 1).PosSemidef} {P | P.PosDef})) false

-- Intrinsic signs must not spend their allowance specializing unrelated bounds.
run_cmd Lean.Elab.Command.liftTermElabM do
  let source ← MorewTest.Affine.elaborate (← `(fun (f : ℕ → ℝ) (x y : ℝ) =>
    0 < Real.exp x + Real.exp y))
  let bound ← MorewTest.Affine.elaborate (← `(fun (f : ℕ → ℝ) (k : ℕ) =>
    ∀ i, f i + (k : ℝ) ≤ 1000))
  lambdaTelescope source fun locals goal => do
    let bounds := (Array.range 30).map fun k =>
      (`bound, bound.beta #[locals[0]!, mkNatLit k])
    withLocalDeclsDND bounds fun _ => checkEvidenceExpr goal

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
  checkEvidence (← `(fun (x w v : ℝ) (_ : v ≤ x) (_ : 1 + 1 / 2 ≤ v) (_ : 3 ≤ w)
    (_ : x + w ≤ 10) => 0 < Real.sqrt (x - 1) + w - 3))
  checkEvidence (← `(fun (x y w : ℝ) (_ : x ≤ y) (_ : 2 ≤ w) =>
    2 < Real.sqrt (y + 1 - (x + 1 / 2)) + w))
  checkEvidence (← `(fun (x y w : ℝ) (_ : x ≤ y) (_ : 2 ≤ w) =>
    2 < Real.sqrt (y - x + 1 / 2) + w))
  checkEvidence (← `(fun (x y : Fin 2 → ℝ) (i : Fin 2) (w : ℝ)
    (_ : ∀ j, 1 ≤ x j + y j) (_ : 2 ≤ w) => 2 < Real.sqrt (x i + y i) + w))
  checkEvidence (← `(fun (x y : ℝ) (_ : 0 < x) (_ : 2 ≤ y) => 2 < x ^ 2 + y))
  checkEvidence (← `(fun (x y : ℝ) (_ : 0 < x) (_ : 2 ≤ y) => 2 < |x| + y))
  checkEvidence (← `(fun (x y p : ℝ) (_ : 0 < x) (_ : 2 ≤ y) => 2 < Real.rpow x p + y))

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
    0 < x i + x i + x i + x i + x i + x i + x i + x i + x i + x i))
  checkEvidence (← `(fun (x : ℕ → ℝ) (i : ℕ)
    (_ : ∀ j, 1 ≤ Real.exp (x j) + Real.exp (x j) + Real.exp (x j) +
      Real.exp (x j) + Real.exp (x j) + Real.exp (x j) + Real.exp (x j) + x j) =>
    0 < Real.exp (x i) + Real.exp (x i) + Real.exp (x i) + Real.exp (x i) +
      Real.exp (x i) + Real.exp (x i) + Real.exp (x i) + x i))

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
      Set.univ (Set.Ici 0))) (facts := facts)
    checkEvidence (← `(Set.MapsTo (fun x : ℝ => max (x ^ 2) (Real.exp x))
      Set.univ (Set.Ici 0))) (facts := facts)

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
  checkEvidence (← `(fun (s : Finset ℕ) (i : ℕ) (hi : i ∈ s) (b : ℕ → ℝ)
    (_ : 0 ≤ b i) => 0 ≤ s.sup' ⟨i, hi⟩ b))
  checkEvidence (← `(fun (s t : Finset ℕ) (hs : s.Nonempty) (i : ℕ) (_ : i ∈ t) (b : ℕ → ℝ)
    (_ : 0 ≤ b i) => 0 ≤ s.sup' hs b)) false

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
  checkEvidence (← `(fun (x y : ℝ) (_ : 0 < x) (_ : 0 < y) [LE ℝ] [LT ℝ] [Preorder ℝ] =>
    @LE.le ℝ Real.instLE 0 (x + y)))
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

-- A caller can supply a direct premise for an elementary rule.
run_cmd Lean.Elab.Command.liftTermElabM do
  let statement ← MorewTest.Affine.elaborate (← `(
    fun (x : ℝ) (_ : PLift (0 < x)) => 0 < Real.sqrt x))
  lambdaTelescope statement fun parameters goal => do
    let positive ← mkProjection parameters[1]! `down
    checkEvidenceExpr goal (facts := #[positive])

end MorewTest.DCP.Evidence
