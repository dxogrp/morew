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
    (parameters : Nat := 0) (success : Bool := true) : TermElabM Unit := do
  let expression ← MorewTest.Affine.elaborate term
  lambdaBoundedTelescope expression parameters fun _ source => do
    check source (← univDomain source) curvature success (some { maxExpansionDepth := 0 })

-- A matched parameter regime determines the curvature, even when competing
-- rules for the same operation require different parameters.
run_elab do
  let domain : Morew.Elab.DCP.DomainContext := {
    domain := q(Set.Ioi (0 : ℝ))
    convexity := q(convex_Ioi (𝕜 := ℝ) (0 : ℝ)) }
  for (term, curvature) in #[
      (← `(fun x : ℝ => Real.rpow x 2), Curvature.convex),
      (← `(fun x : ℝ => x ^ (1 / 2 : ℝ)), .concave),
      (← `(fun x : ℝ => Fn.cvar (1 / 2) ![x, x ^ 2, -x]), .convex),
      (← `(fun x : ℝ => x + Fn.cvar (3 / 4) ![x, 0, -x]), .convex),
      (← `(fun x : ℝ => Fn.sumLargest 2 ![x, x ^ 2, -x]), .convex)] do
    let source ← MorewTest.Affine.elaborate term
    check source domain curvature
    let .error error ← Morew.Elab.DCP.derive source domain curvature.neg
      | throwError "unexpected opposite curvature for {source}"
    unless error.reason.hasTag (· == `morew.dcp.curvature) do
      throwError "lost the matched curvature for {source}: {error.reason}"
  -- Retrying composition can resolve an input's parameter regime, both for
  -- automatically discovered and explicitly selected outer atoms.
  let source := q(fun x : ℝ => Real.exp (x ^ (1 / 2 : ℝ)))
  for selection? in #[none, some (Morew.Elab.DCP.AtomSelection.declaration ``Atoms.exp)] do
    let .error error ← Morew.Elab.DCP.derive source domain .convex (selection? := selection?)
      | throwError "unexpected convexity for {source}"
    unless error.reason.hasTag (· == `morew.dcp.curvature) &&
        error.expression.isAppOfArity ``HPow.hPow 6 do
      throwError "lost the fractional power's curvature: {error.reason}"

-- A matched outer rule must report its failing input, even if a different
-- parameter regime would admit a stronger rule for the same operation.
run_elab do
  for source in #[
      q(fun x : ℝ => Fn.sumLargest 1 ![Real.exp x, -x ^ 2]),
      q(fun x : ℝ => Fn.cvar (1 / 2) ![Real.exp x, -x ^ 2]),
      q(fun x : ℝ => Real.rpow (-x ^ 2) 3)] do
    let .error error ← Morew.Elab.DCP.derive source (← univDomain source) .convex
      | throwError "unexpected convexity for {source}"
    unless error.reason.hasTag (· == `morew.dcp.curvature) &&
        error.expression.isAppOfArity ``HPow.hPow 6 do
      throwError "lost the input curvature for {source}: {error.reason}"
  withLocalDeclDQ `M q(ℝ) fun M => do
    let source := q(fun x : ℝ => Fn.sumLargest 1 ![Real.exp x, Fn.huber $M x])
    let .error error ← Morew.Elab.DCP.derive source (← univDomain source) .convex
      | throwError "accepted an unknown Huber threshold"
    unless Morew.Elab.DCP.Match.isMissingPremise error.reason &&
        error.expression.isAppOf ``Fn.huber do
      throwError "lost the Huber threshold premise: {error.reason}"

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

-- A zero numerator is allowed, but a zero denominator is excluded.
run_elab do
  let hx := q((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ))
  let hy := q((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  let hyWeak := q((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  let config := some { maxExpansionDepth := 0 }
  for source in #[
      q(fun p : ℝ × ℝ => Fn.relEntr p.1 p.2),
      q(fun p : ℝ × ℝ => p.1 * Real.log (p.1 / p.2)),
      q(fun p : ℝ × ℝ => Fn.klDiv p.1 p.2),
      q(fun p : ℝ × ℝ => p.1 * Real.log (p.1 / p.2) - p.1 + p.2)] do
    check source {
      domain := q({p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | 0 < p.2})
      convexity := q(Convex.inter $hx $hy) } .convex true config
    check source { domain := q({p : ℝ × ℝ | 0 < p.2}), convexity := q($hy) } .convex false config
    check source {
      domain := q({p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | 0 ≤ p.2})
      convexity := q(Convex.inter $hx $hyWeak) } .convex false config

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
  checkNative (← `(fun (n : ℕ) (d : Fin n → ℝ) (_h : 0 ≤ d)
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

-- Fixed endpoint exponents use the constant and identity rules on all reals.
run_elab do
  checkNative (← `(fun x : ℝ => Real.rpow (Real.sin x) 0)) .constant
  checkNative (← `(fun (p : ℝ) (_hp : p = 0) (x : ℝ) => (Real.sin x) ^ p)) .constant 2
  checkNative (← `(fun x : ℝ => x ^ (1 : ℝ))) .affine
  checkNative (← `(fun (p : ℝ) (_hp : p = 1) (x : ℝ) => Real.rpow (Real.exp x) p)) .convex 2
  checkNative (← `(fun (x : ℝ × ℝ) => Real.rpow x.1 x.2)) .convex 0 false
  withoutExpansion (← `(fun x : ℝ => Real.rpow x (1 / 2))) .concave false
  withoutExpansion (← `(fun x : ℝ => x ^ (3 / 2 : ℝ))) .convex false

run_elab do
  let domain := { domain := q(Set.Ici (0 : ℝ)), convexity := q(convex_Ici (𝕜 := ℝ) (0 : ℝ)) }
  let config := some { maxExpansionDepth := 0 }
  for (term, curvature) in #[
      (← `(fun x : ℝ => Real.rpow x (3 / 2)), Curvature.convex),
      (← `(fun x : ℝ => x ^ (3 / 2 : ℝ)), .convex),
      (← `(fun x : ℝ => Real.rpow x (1 / 2)), .concave),
      (← `(fun x : ℝ => x ^ (1 / 2 : ℝ)), .concave),
      (← `(fun x : ℝ => Real.rpow (1 + Real.sqrt x) (-2)), .convex),
      (← `(fun x : ℝ => (1 + Real.sqrt x) ^ (-2 : ℝ)), .convex),
      (← `(fun x : ℝ => (1 + Real.sqrt x)⁻¹), .convex),
      (← `(fun x : ℝ => 1 / (-(1 + Real.sqrt x))), .concave),
      (← `(fun x : ℝ => (-Real.exp x) ^ 2 / (1 + Real.sqrt x)), .convex),
      (← `(fun x : ℝ => Real.sqrt (x ^ (1 / 3 : ℝ) * x ^ (1 - 1 / 3 : ℝ))), .concave)] do
    check (← MorewTest.Affine.elaborate term) domain curvature true config
  for (term, curvature) in #[
      (← `(fun x : ℝ => x ^ (-2 : ℝ)), Curvature.convex),
      (← `(fun x : ℝ => (Real.sqrt x)⁻¹), .convex),
      (← `(fun x : ℝ => (x ^ 2 - 1) ^ 2 / (1 + Real.sqrt x)), .convex),
      (← `(fun x : ℝ => x ^ (1 / 2 : ℝ) * x ^ (1 / 3 : ℝ)), .concave),
      (← `(fun x : ℝ =>
        letI : HPow ℝ ℝ ℝ := ⟨fun a _ => Real.sin a⟩
        x ^ (3 / 2 : ℝ)), .convex)] do
    check (← MorewTest.Affine.elaborate term) domain curvature false config

-- Both reciprocal spellings require the strict half-line for the requested curvature.
run_elab do
  let config := some { maxExpansionDepth := 0 }
  for source in #[q(fun x : ℝ => x⁻¹), q(fun x : ℝ => 1 / x)] do
    check source { domain := q(Set.Ioi (0 : ℝ)), convexity := q(convex_Ioi (𝕜 := ℝ) (0 : ℝ)) }
      .convex true config
    check source { domain := q(Set.Ici (0 : ℝ)), convexity := q(convex_Ici (𝕜 := ℝ) (0 : ℝ)) }
      .convex false config
    check source { domain := q(Set.Iio (0 : ℝ)), convexity := q(convex_Iio (𝕜 := ℝ) (0 : ℝ)) }
      .concave true config
    check source { domain := q(Set.Iic (0 : ℝ)), convexity := q(convex_Iic (𝕜 := ℝ) (0 : ℝ)) }
      .concave false config

-- Either factor may use power notation. The two bases vary independently.
run_elab do
  let hx := q((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ))
  let hy := q((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  let config := some { maxExpansionDepth := 0 }
  for source in #[
      q(fun p : ℝ × ℝ => Real.rpow p.1 (1 / 3) * Real.rpow p.2 (1 - 1 / 3)),
      q(fun p : ℝ × ℝ => p.1 ^ (1 / 3 : ℝ) * Real.rpow p.2 (1 - 1 / 3)),
      q(fun p : ℝ × ℝ => Real.rpow p.1 (1 / 3) * p.2 ^ (1 - 1 / 3 : ℝ)),
      q(fun p : ℝ × ℝ => p.1 ^ (1 / 3 : ℝ) * p.2 ^ (1 - 1 / 3 : ℝ))] do
    check source {
      domain := q({p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | 0 ≤ p.2})
      convexity := q(Convex.inter $hx $hy) } .concave true config
    check source { domain := q({p : ℝ × ℝ | 0 ≤ p.1}), convexity := q($hx) } .concave false config
    check source { domain := q({p : ℝ × ℝ | 0 ≤ p.2}), convexity := q($hy) } .concave false config

-- Either signed square rule can certify the numerator before the denominator fails.
run_elab do
  for source in #[
      q(fun p : ℝ × ℝ => Real.exp p.1 ^ 2 / (1 + p.2 ^ 2)),
      q(fun p : ℝ × ℝ => (-Real.exp p.1) ^ 2 / (1 + p.2 ^ 2)),
      q(fun p : ℝ × ℝ => Fn.norm2 ![Real.exp p.1] ^ 2 / (1 + p.2 ^ 2))] do
    let .error error ← Morew.Elab.DCP.derive source (← univDomain source) .convex
      | throwError "certified a perspective with a convex denominator"
    unless error.reason.hasTag (· == `morew.dcp.curvature) &&
        error.expression.isAppOfArity ``HPow.hPow 6 &&
        error.expression.getAppArgs[4]!.isAppOf ``Prod.snd do
      throwError "lost the denominator curvature failure for {source}: {error.reason}"

-- All vector perspectives require a positive denominator, even at dimension zero.
run_elab do
  for n in #[q(0 : ℕ), q(2 : ℕ)] do
    let scale := q(LinearMap.snd ℝ (Fin $n → ℝ) ℝ)
    let config := some { maxExpansionDepth := 0 }
    for source in #[
        q(fun p : (Fin $n → ℝ) × ℝ => (∑ i, p.1 i ^ 2) / p.2),
        q(fun p : (Fin $n → ℝ) × ℝ => (p.1 ⬝ᵥ p.1) / p.2),
        q(fun p : (Fin $n → ℝ) × ℝ => Fn.norm2 p.1 ^ 2 / p.2),
        q(fun p : (Fin $n → ℝ) × ℝ => ‖WithLp.toLp 2 p.1‖ ^ 2 / p.2)] do
      check source {
        domain := q({p : (Fin $n → ℝ) × ℝ | 0 < p.2})
        convexity := q((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).linear_preimage $scale) } .convex true config
      check source {
        domain := q({p : (Fin $n → ℝ) × ℝ | 0 ≤ p.2})
        convexity := q((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage $scale) } .convex false config

-- Equivalent perspectives compose at symbolic dimension with a positive concave denominator.
run_elab do
  let domain ← MorewTest.Affine.elaborate (← `(fun n : ℕ => {p : (Fin n → ℝ) × ℝ | 0 ≤ p.2}))
  let convexity ← MorewTest.Affine.elaborate (← `(fun n : ℕ =>
    (convex_Ici (𝕜 := ℝ) (0 : ℝ)).affine_preimage (AffineMap.snd : ((Fin n → ℝ) × ℝ) →ᵃ[ℝ] ℝ)))
  for term in #[
      ← `(fun (n : ℕ) (p : (Fin n → ℝ) × ℝ) =>
        (Fn.norm2 (p.1 + 1) ^ 2 / (1 + Real.sqrt p.2)) ^ 2),
      ← `(fun (n : ℕ) (p : (Fin n → ℝ) × ℝ) =>
        ‖WithLp.toLp 2 (p.1 + 1)‖ ^ 2 / (1 + Real.sqrt p.2)),
      ← `(fun (n : ℕ) (p : (Fin n → ℝ) × ℝ) =>
        Fn.norm2 (fun i => (p.1 i) ^ 2) ^ 2 / (1 + Real.sqrt p.2)),
      ← `(fun (n : ℕ) (p : (Fin n → ℝ) × ℝ) =>
        ((∑ i, Real.exp (p.1 i) ^ 2) / (1 + Real.sqrt p.2)) ^ 2),
      ← `(fun (n : ℕ) (p : (Fin n → ℝ) × ℝ) =>
        let v := fun i => -(p.1 i) ^ 2
        (v ⬝ᵥ v) / (1 + Real.sqrt p.2))] do
    let expression ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope expression 1 fun args source =>
      check source { domain := domain.beta args, convexity := convexity.beta args } .convex true
        (some { maxExpansionDepth := 0 })
  for term in #[
      ← `(fun (n : ℕ) (p : (Fin n → ℝ) × ℝ) =>
        (∑ i, Real.exp (p.1 i) ^ 2) / p.2),
      ← `(fun (n : ℕ) (p : (Fin n → ℝ) × ℝ) =>
        (∑ i, Real.exp (p.1 i) ^ 2) / (1 + p.2 ^ 2)),
      ← `(fun (n : ℕ) (p : (Fin n → ℝ) × ℝ) =>
        (∑ i, (1 - (p.1 i) ^ 2) ^ 2) / (1 + p.2))] do
    let expression ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope expression 1 fun args source =>
      check source { domain := domain.beta args, convexity := convexity.beta args } .convex false
        (some { maxExpansionDepth := 0 })

end MorewTest.DCP.ExtendedAtoms
