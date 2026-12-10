/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.DCP
import MorewTest.DCP.CheckSupport

/-! Curvature, domain, and composition regressions for the extended scalar and quadratic atoms. -/

namespace MorewTest.DCP.ExtendedAtoms

open Lean Lean.Meta Lean.Elab.Term Qq
open Matrix Morew Morew.DCP MorewTest.DCP.Check

private meta def checkNative (term : TSyntax `term) (curvature : Curvature)
    (parameters : Nat := 0) : TermElabM Unit := do
  let expression ← MorewTest.Affine.elaborate term
  lambdaBoundedTelescope expression parameters fun _ source => do
    check source (← univDomain source) curvature true (some { maxExpansionDepth := 0 })

run_elab do
  assertDCP (← `(fun x : ℝ => Fn.huber 0 x)) .convex
  assertDCP (← `(fun (M : ℝ) (_hM : 0 ≤ M) (x : ℝ) => Fn.huber M (x ^ 2))) .convex 2
  assertDCP (← `(fun (M : ℝ) (_hM : 0 ≤ M) (x : ℝ) => Fn.huber M (-(x ^ 2)))) .convex 2
  assertDCP (← `(fun x : ℝ => Real.cosh x)) .convex
  assertDCP (← `(fun x : ℝ => Real.cosh (-(Real.exp x)))) .convex
  assertDCP (← `(fun x : ℝ => (Real.cosh x) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => |Real.cosh (x ^ 2)|)) .convex
  checkNative (← `(fun x : ℝ => Real.cosh (Real.cosh x - 1))) .convex
  checkNative (← `(fun x : ℝ => (1 + Real.cosh x) ^ 2)) .convex
  checkNative (← `(fun x : ℝ => (Real.cosh x + Real.cosh (x + 1) - 2) ^ 2)) .convex
  checkNative (← `(fun x : ℝ => Real.cosh (2 * Real.cosh (x ^ 2) + 3 * Real.cosh x - 5))) .convex
  checkNative (← `(fun (n : ℕ) (x : Fin n → ℝ) =>
    ∑ i, (Real.cosh (x i) + Real.cosh ((x i) ^ 2) +
      Real.cosh (x i + 1) + Real.cosh (x i + 2) - 4) ^ 2)) .convex 1
  assertDCP (← `(fun x : ℝ => (Fn.softplus (x ^ 2)) ^ 2)) .convex
  checkNative (← `(fun x : ℝ => Real.cosh (Real.log (1 + Real.exp (x ^ 2))))) .convex
  assertRejected (← `(fun x : ℝ => Fn.huber (-1) x)) .convex
  assertRejected (← `(fun x : ℝ => Fn.huber (x ^ 2) x)) .convex
  assertRejected (← `(fun (M : ℝ) (x : ℝ) => Fn.huber M x)) .convex 1

run_elab do
  checkNative (← `(fun x : ℝ => (Real.cosh x + Real.cosh (x + 1) + Real.cosh (x + 2) +
    Real.cosh (x + 3) + Real.cosh (x + 4) + Real.cosh (x + 5) + Real.cosh (x + 6) +
    Real.cosh (x + 7) - 8) ^ 2)) .convex

-- Specialize checked bounds under the index and membership binders of a sum.
run_elab do
  checkNative (← `(fun (n : ℕ) (s : Finset (Fin n)) (x : Fin n → ℝ) =>
    (∑ i ∈ s, (Real.cosh (x i) + Real.cosh (x i + 1) - 2)) ^ 2)) .convex 2
  assertRejected (← `(fun (n : ℕ) (x : Fin n → ℝ) =>
    (∑ i, (Real.cosh (x i) - 2)) ^ 2)) .convex 1

-- The live memberships of nested sums can determine indices absent from the summand.
run_elab do
  checkNative (← `(fun (s : Finset ℕ) (t : ℕ → Finset ℕ) (a : ℕ) (_ha : a ∈ s) (x : ℝ) =>
    (∑ i ∈ s, ∑ _j ∈ t i, (Real.cosh x + Real.cosh (x + 1) - 2)) ^ 2)) .convex 4
  checkNative (← `(fun (s : Finset ℕ) (t : ℕ → Finset ℕ) (a : ℕ) (_ha : a ∈ s) (x : ℝ) =>
    (∑ i ∈ s, ∑ _k ∈ s, ∑ _j ∈ t i, (Real.cosh x + Real.cosh (x + 1) - 2)) ^ 2)) .convex 4

run_elab do
  assertDCP (← `(fun x : Fin 2 → ℝ => Fn.logSumExp x)) .convex
  assertDCP (← `(fun (n : ℕ) (_hn : 0 < n) (x : Fin n → ℝ) =>
    Fn.logSumExp (fun i => (x i) ^ 2))) .convex 2
  checkNative (← `(fun (n : ℕ) (_hn : 0 < n) (x : Fin n → ℝ) =>
    Real.log (∑ i, Real.exp ((x i) ^ 2)))) .convex 2
  assertDCP (← `(fun (n : ℕ) (x : Fin (n + 1) → ℝ) => Fn.logSumExp x)) .convex 1
  assertDCP (← `(fun (n : ℕ) (_hn : n ≠ 0) (x : Fin n → ℝ) => Fn.logSumExp x)) .convex 2
  assertDCP (← `(fun (n : ℕ) [NeZero n] (x : Fin n → ℝ) => Fn.logSumExp x)) .convex 2
  checkNative (← `(fun (n : ℕ) [Nonempty (Fin n)] (x : Fin n → ℝ) =>
    Real.log (∑ i, Real.exp (x i)))) .convex 2
  assertRejected (← `(fun (n : ℕ) (x : Fin n → ℝ) => Fn.logSumExp x)) .convex 1
  assertRejected (← `(fun (n : ℕ) (x : Fin n → ℝ) =>
    Real.log (∑ i, Real.exp (x i)))) .convex 1
  assertRejected (← `(fun x : Fin 0 → ℝ => Fn.logSumExp x)) .convex
  assertRejected (← `(fun x : Fin 2 → ℝ =>
    Real.log (∑ i ∈ ({0} : Finset (Fin 2)), Real.exp (x i)))) .convex

run_elab do
  let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
  let config := some { maxExpansionDepth := 0 }
  for term in #[
      ← `(fun x : ℝ => Fn.entr x),
      ← `(fun x : ℝ => Real.negMulLog x),
      ← `(fun x : ℝ => -x * Real.log x),
      ← `(fun x : ℝ => -(x * Real.log x))] do
    let source ← MorewTest.Affine.elaborate term
    check source { domain, convexity } .concave true config
    check source { domain, convexity } .convex false config
    check source (← univDomain source) .concave false config
  for term in #[
      ← `(fun x : ℝ => Fn.relEntr x (Real.sqrt (x + 1))),
      ← `(fun x : ℝ => x * Real.log (x / Real.sqrt (x + 1))),
      ← `(fun x : ℝ => (Fn.klDiv x (x + 1)) ^ 2),
      ← `(fun x : ℝ => (x * Real.log (x / (x + 1)) - x + (x + 1)) ^ 2)] do
    let source ← MorewTest.Affine.elaborate term
    check source { domain, convexity } .convex true config
  for term in #[← `(fun x : ℝ => Fn.relEntr x x), ← `(fun x : ℝ => Fn.klDiv x x)] do
    let source ← MorewTest.Affine.elaborate term
    check source { domain, convexity } .convex false config

-- The entropy domain uses the index proof when a vector tail has symbolic length.
run_elab do
  withLocalDeclDQ `n q(ℕ) fun n => do
    withLocalDeclDQ `hn q(1 < $n) fun hn => do
      withLocalDeclDQ `y q(Fin $n → ℝ) fun y => do
        let entry : Q(ℝ) := q($y ⟨1, $hn⟩)
        let tail : Q(ℝ) := q(Matrix.vecCons 0 $y ⟨2, Nat.succ_lt_succ $hn⟩)
        let source : Q(ℝ → ℝ) := q(fun x : ℝ => Fn.entr (x + $entry))
        let projected : Q(ℝ → ℝ) := q(fun x : ℝ =>
          Fn.entr (Matrix.vecCons 0 (fun i => x + $y i) ⟨2, Nat.succ_lt_succ $hn⟩))
        for (objective, lower) in #[(source, tail), (projected, entry)] do
          let domain := q(Set.Ici (-$lower))
          let convexity := q(convex_Ici (𝕜 := ℝ) (-$lower))
          check objective { domain, convexity } .concave true (some { maxExpansionDepth := 0 })

run_elab do
  assertDCP (← `(fun (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (_hQ : Q.PosSemidef)
    (x : Fin n → ℝ) => (Fn.quadForm x Q) ^ 2)) .convex 3
  checkNative (← `(fun (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (_hQ : Q.PosSemidef)
    (x : Fin n → ℝ) => (x + 1) ⬝ᵥ (Q *ᵥ (x + 1)))) .convex 3
  assertDCP (← `(fun (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (_hQ : (-Q).PosSemidef)
    (x : Fin n → ℝ) => Fn.quadForm x Q)) .concave 3
  assertDCP (← `(fun (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (_hQ : (-Q).PosSemidef)
    (x : Fin n → ℝ) => (Fn.quadForm x Q) ^ 2)) .convex 3
  checkNative (← `(fun (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (_hQ : Q.PosSemidef)
    (x : Fin n → ℝ) => x ⬝ᵥ ((-Q) *ᵥ x))) .concave 3
  assertDCP (← `(fun (n : ℕ) (x : Fin n → ℝ) => Fn.quadForm x 0)) .convex 1
  checkNative (← `(fun x : Fin 3 → ℝ => Fn.quadForm x (Matrix.diagonal ![1, 0, 3]))) .convex
  checkNative (← `(fun x : Fin 3 → ℝ => Fn.quadForm x (-Matrix.diagonal ![1, 0, 3]))) .concave
  checkNative (← `(fun (n : ℕ) (d : Fin n → ℝ) (_h : ∀ i, 0 ≤ d i)
    (x : Fin n → ℝ) => Fn.quadForm x (Matrix.diagonal d))) .convex 3
  assertDCP (← `(fun (Q : Matrix (Fin 0) (Fin 0) ℝ) (x : Fin 0 → ℝ) =>
    Fn.quadForm x Q)) .concave 1
  assertRejected (← `(fun (Q : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) =>
    Fn.quadForm x Q)) .convex 1
  assertRejected (← `(fun x : Fin 2 → ℝ => Fn.quadForm x (Matrix.diagonal x))) .convex
  for curvature in #[Curvature.convex, .concave] do
    assertRejected (← `(fun x : Fin 2 → ℝ =>
      Fn.quadForm x (Matrix.diagonal ![(1 : ℝ), -1]))) curvature

-- Squared Euclidean norms and self-dot products retain their natural vector spelling.
run_elab do
  checkNative (← `(fun (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) => Fn.norm2 (A *ᵥ x - b) ^ 2)) .convex 4
  checkNative (← `(fun (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) => let residual := A *ᵥ x - b; residual ⬝ᵥ residual)) .convex 4
  checkNative (← `(fun (ι : Type) [Fintype ι] (x : ι → ℝ) => x ⬝ᵥ x)) .convex 2
  checkNative (← `(fun x : Fin 0 → ℝ => Fn.norm2 x ^ 2)) .convex
  for term in #[
      ← `(fun x : Fin 2 → ℝ => (Fn.norm2 x ^ 2) ^ 2),
      ← `(fun x : Fin 2 → ℝ => (x ⬝ᵥ x) ^ 2)] do
    checkNative term .convex
  assertRejected (← `(fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) => x.1 ⬝ᵥ x.2)) .convex
  assertRejected (← `(fun x : Fin 2 → ℝ => Fn.norm2 (fun i => Real.sin (x i)) ^ 2)) .convex
  assertRejected (← `(fun x : Fin 2 → ℝ =>
    letI : HPow ℝ ℕ ℝ := ⟨fun a _ => -a⟩
    Fn.norm2 x ^ (2 : ℕ))) .convex

end MorewTest.DCP.ExtendedAtoms
