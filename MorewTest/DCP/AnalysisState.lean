/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import MorewTest.DCP.CheckSupport

/-! Work limits and scope of evaluation domains, local bindings, and registered ranges. -/

namespace MorewTest.DCP.AnalysisState

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP MorewTest.DCP.Check

-- A shared expression succeeds at its measured work limit and fails one unit below it.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ =>
    let y := Real.exp x
    let z := y + y
    (z + z) ^ 2))
  let domain ← univDomain source
  let session ← AnalysisContext.create
  let .ok proof ← session.derive source domain .convex
    | throwError "could not measure the work for a shared expression"
  checkCertificate source domain .convex proof
  let used := session.config.maxWork - (← session.remaining)
  let before ← getMCtx
  let .error error ← derive source domain .convex (some { maxWork := used - 1 })
    | throwError "accepted a shared expression below its work limit"
  MorewTest.assertExprMVarStateUnchanged before "analysis at exhaustion"
  unless error.reason.hasTag (· == `morew.dcp.stepLimit) do
    throwError "lost the work limit failure: {error.reason}"
  check source domain .convex true (some { maxWork := used })

-- Each square has several compatible atom declarations. Rechecking failed
-- child curvatures at every level used to exhaust the default allowance.
open Qq in
run_elab do
  let source ← withLocalDeclDQ `x q(ℝ) fun x => do
    let mut term : Q(ℝ) := q(Real.exp $x)
    for _ in [:8] do term := q($term ^ 2)
    mkLambdaFVars #[x] term
  check source (← univDomain source) .convex

-- A failed alternative must not consume work for unvisited coordinates.
-- The range of a dot product also stays symbolic at a literal dimension.
open Qq in
run_elab do
  let norm := q(fun x : Fin 10000 → ℝ => Morew.Fn.norm2 x ^ 2)
  check norm (← univDomain norm) .convex
  let dot := q(fun x : Fin 500 → ℝ => dotProduct x x)
  check dot (← univDomain dot) .convex
  let sum := q(fun x : Fin 10000 → ℝ => (∑ i, Real.exp (x i)) ^ 2)
  check sum (← univDomain sum) .convex
  let maximum := q(fun x : Fin 10000 → ℝ =>
    (Finset.univ.sup' Finset.univ_nonempty (fun i => Real.exp (x i))) ^ 2)
  check maximum (← univDomain maximum) .convex

-- Matching a two-coordinate atom and constructing its coordinate proofs
-- must preserve the symbolic finite expressions in each operand.
open Qq in
run_elab do
  let peak := q(fun x : Fin 500 → ℝ => max (∑ i, x i) 0)
  check peak (← univDomain peak) .convex
  let nonlinear := q(fun x : Fin 500 → ℝ =>
    max (id (∑ i, Real.exp (x i))) (Finset.univ.sup' Finset.univ_nonempty x))
  check nonlinear (← univDomain nonlinear) .convex

-- Each call checks its own domain. A strict bound cannot leak to a weaker domain.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => Real.log x))
  let weak : DomainContext := {
    domain := ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
    convexity := ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))) }
  let strict : DomainContext := {
    domain := ← MorewTest.Affine.elaborate (← `(Set.Ioi (0 : ℝ)))
    convexity := ← MorewTest.Affine.elaborate (← `(convex_Ioi (𝕜 := ℝ) (0 : ℝ))) }
  check source weak .concave false
  check source strict .concave
  check source weak .concave false

-- Appending an indexed guard must retain the original evaluation domain.
open Qq in
run_elab do
  let ctx ← AnalysisContext.create
  let domain ← ctx.intersectDomain q(Set.Ioi (0 : ℝ)) q(Set.Iic (2 : ℝ))
  let dc : DomainContext := {
    domain
    convexity := q((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).inter (convex_Iic (2 : ℝ))) }
  let .ok proof ← ctx.derive q(fun x : ℝ => Real.log x) dc .concave
    | throwError "the indexed analysis lost the lower bound"
  checkWithKernel proof

section
open Morew Morew.DCP

private noncomputable def normFive : Atom Set.univ .convex (Fn.norm2 (n := 5)) := Atoms.norm2

attribute [local morew_dcp] normFive

-- A registration at another dimension cannot supply a missing coordinate sign.
run_elab do
  let domain ← MorewTest.Affine.elaborate (← `({p : ℝ × ℝ | 1 ≤ p.2}))
  let convexity ← MorewTest.Affine.elaborate (← `((convex_Ici (𝕜 := ℝ) (1 : ℝ)).linear_preimage
    (LinearMap.snd ℝ ℝ ℝ)))
  for term in #[
      ← `(fun p : ℝ × ℝ => let v := ![Real.exp p.1, 1 - p.1 ^ 2]; dotProduct v v / p.2),
      ← `(fun p : ℝ × ℝ => let v := ![Real.exp p.1, 1 - p.1 ^ 2]; (∑ i, v i ^ 2) / p.2)] do
    let source ← MorewTest.Affine.elaborate term
    let .error error ← derive source { domain, convexity } .convex
      | throwError "accepted a coordinate without the required sign"
    unless error.reason.hasTag (· == `morew.dcp.domainEvidence) do
      throwError "expected a missing coordinate sign: {error.reason}"

private noncomputable def basicNormFive : Atom Set.univ .convex (Fn.norm2 (n := 5)) where
  sound := Atoms.norm2.sound

attribute [-morew_dcp] Atoms.norm2
attribute [local morew_dcp] basicNormFive

-- Both local rules match dimension five. Only one supplies monotonicity.
run_elab do
  assertDCPOn (← `(fun p : ℝ × ℝ => (∑ _i : Fin 5, Real.exp p.1 ^ 2) / p.2))
    (← `({p : ℝ × ℝ | 1 ≤ p.2}))
    (← `((convex_Ici (𝕜 := ℝ) (1 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))) .convex

end

-- Decision-dependent aliases and projections stay inside the certified function's point binder.
run_elab do
  for term in #[
      ← `(fun x : ℝ => let y := x ^ 2; let z := y + y; z + z),
      ← `(fun x : ℝ => let y := Real.exp x; y ^ 2),
      ← `(fun x : ℝ => let y := (x ^ 2, x); y.1 + y.2),
      ← `(fun x : ℝ =>
        let p : Morew.Problem ℝ ℝ := { objective := fun y => y ^ 2 + x ^ 2, feasible := fun _ => True }
        p.objective x)] do
    assertDCP term .convex
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => let y := x + x; y ^ 2))
  let domain ← univDomain source
  check source domain .convex (selection? := some (.declaration ``Morew.DCP.Atoms.square))
  check source domain .convex false (selection? := some (.declaration ``Morew.DCP.Atoms.exp))
  assertRejected (← `(fun x : ℝ =>
    let y := x ^ 2
    letI : HAdd ℝ ℝ ℝ := ⟨fun a b => a - b⟩
    y + Real.exp x)) .convex

-- Independent finite instances stay in scope. Evidence depending on an inner binder cannot escape.
run_elab do
  assertDCP (← `(fun (ι : Type) (e : Fin 2 ≃ ι) (x : ι → ℝ) =>
    letI := Fintype.ofEquiv (Fin 2) e
    let y := ∑ i, (x i) ^ 2
    y + y)) .convex 2
  let boundEvidence ← MorewTest.Affine.elaborate (←
    `(fun x : ℕ → ℝ => fun i : Empty =>
      let finiteEvidence : Finite ℕ := Empty.elim i
      x 0))
  unless (← Morew.Elab.Expr.sourceFiniteInstancesSyntax boundEvidence).isEmpty do
    throwError "binder-dependent finite evidence escaped its scope"
  assertRejected (← `(fun x : ℕ → ℝ => dotProduct ![(1 : ℝ), 2] ![x 0, x 1])) .affine

private theorem nonnegative {a : ℝ} (h : 0 ≤ a ∨ False) : 0 ≤ a :=
  h.elim id False.elim

private noncomputable def scaledExp (a x : ℝ) : ℝ := a * Real.exp x

@[morew_dcp] private noncomputable def scaledExpAtom (a : ℝ) (ha : 0 ≤ a) :
    Morew.DCP.Atom Set.univ .convex (scaledExp a) where
  sound := Morew.DCP.Atoms.exp.sound.smul_nonneg a ha
  ranges := [{ target := Set.Ici 0, sound := fun x _ => mul_nonneg ha (Real.exp_pos x).le }]

-- Local proof bindings apply to both atom parameters and the resulting range facts.
run_elab do
  assertDCP (← `(fun (a : ℝ) (h : 0 ≤ a ∨ False) (x : ℝ) =>
    let _ha : 0 ≤ a := nonnegative h
    let y := x ^ 2
    a * y)) .convex 2
  assertDCP (← `(fun (a : ℝ) (h : 0 ≤ a ∨ False) (x : ℝ) =>
    have _ha : 0 ≤ a := nonnegative h
    (scaledExp a x) ^ 2)) .convex 2
  assertRejected (← `(fun (a : ℝ) (_h : 0 ≤ a ∨ False) (x : ℝ) =>
    (scaledExp a x) ^ 2)) .convex 2

-- A fixed child contributes its registered range only on the atom's domain.
run_elab do
  assertDCP (← `(fun (a : ℝ) (_ha : 0 < a) (x : ℝ) =>
    (Real.exp x + (2 * Morew.Fn.klDiv 1 a + 1)) ^ 2)) .convex 2
  assertDCP (← `(fun (a : ℝ) (_ha : 0 < a) (x : ℝ) =>
    let k := Morew.Fn.klDiv 1 a
    ((1 + k) * Real.exp x) ^ 2)) .convex 2
  assertDCP (← `(fun (a : ℝ) (_ha : 0 < a) (x : ℝ) =>
    (Real.exp x + Morew.Fn.klDiv 1 (1 + Morew.Fn.klDiv 1 a)) ^ 2)) .convex 2
  assertDCP (← `(fun (a : ℝ) (_ha : 0 < a) (x : ℝ) =>
    (max x (Morew.Fn.klDiv 1 a)) ^ 2)) .convex 2
  assertRejected (← `(fun (a : ℝ) (_ha : 0 ≤ a) (x : ℝ) =>
    (Real.exp x + Morew.Fn.klDiv 1 a) ^ 2)) .convex 2

-- An affine shortcut must retain parameter bounds under a sum. The
-- coefficient is fixed, but its proof depends on the summation index.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun (a : Fin 3 → ℝ) (_ha : ∀ i, 0 < a i)
      (x : ℝ) => (Real.exp x + ∑ i, Morew.Fn.klDiv 1 (a i) * x) ^ 2))
  let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
  lambdaBoundedTelescope source 2 fun _ f => check f { domain, convexity } .convex
  assertDCP (← `(fun (n : ℕ) (a : Fin n → ℝ) (_ha : ∀ i, 0 < a i) (x : ℝ) =>
    Morew.Fn.geoMean (fun i => Morew.Fn.klDiv 1 (a i)) * Real.exp x)) .convex 3

-- Unresolved expressions fail without assigning any caller metavariables.
run_elab do
  let source ← MorewTest.elaborateUnchecked (← `(fun x : ℝ => (_ : ℝ) * x ^ 2))
  check source (← univDomain source) .convex false

private noncomputable def rangeProbe (_x : ℝ) : ℝ := 1

private theorem rangeProbe_pos (x : ℝ) : 0 < rangeProbe x := zero_lt_one

@[morew_dcp] private noncomputable def strictRange :
    Morew.DCP.Atom Set.univ .constant rangeProbe where
  sound := Morew.DCP.Curvature.Holds.const .constant convex_univ 1
  ranges := [{ target := Set.Ioi 0, sound := fun x _ => rangeProbe_pos x }]

attribute [local irreducible] rangeProbe

-- Standalone evidence lookup may use an explicit proof but cannot consult the atom registry.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => 0 < rangeProbe x))
  lambdaTelescope source fun parameters goal => do
    let before ← getMCtx
    if (← Evidence.prove? goal).isSome then
      throwError "standalone evidence lookup opened a registered range"
    let supplied ← mkAppM ``rangeProbe_pos #[parameters[0]!]
    let some proof ← Evidence.prove? goal #[supplied]
      | throwError "the supplied proof did not close the goal"
    MorewTest.checkCompleteWithKernel proof "incomplete supplied range proof"
    unless ← isDefEq (← inferType proof) goal do throwError "incorrect supplied range proof"
    MorewTest.assertExprMVarStateUnchanged before "DCP evidence with a supplied range"

end MorewTest.DCP.AnalysisState
