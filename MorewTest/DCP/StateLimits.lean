/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import MorewTest.DCP.CheckSupport

/-! Shared search/expansion limits and caller-state isolation. -/

namespace MorewTest.DCP.StateLimits

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP MorewTest.DCP.Check

private noncomputable def squareHelper (x : ℝ) : ℝ := x ^ 2
private noncomputable def expHelper (x : ℝ) : ℝ := Real.exp x
private noncomputable def nestedHelper (x : ℝ) : ℝ := squareHelper x
private noncomputable def repeatedHelper (x : ℝ) : ℝ := squareHelper x + squareHelper x
private noncomputable def duplicate (x : ℝ) : ℝ := x + x + x + x
@[irreducible] private noncomputable def sealedHelper (x : ℝ) : ℝ := x ^ 2
private opaque opaqueHelper (x : ℝ) : ℝ := x ^ 2
private noncomputable def affineHelper (x : ℝ) : ℝ := x + x
private noncomputable def nestedAffineHelper (x : ℝ) : ℝ := affineHelper x
private noncomputable def aliasedHelper (x : ℝ) : ℝ :=
  let y := squareHelper x
  y + y
private noncomputable def pairHelper (x : ℝ) : ℝ × ℝ :=
  let y := x ^ 2
  (y, y + y)
private noncomputable def nestedPairHelper (x : ℝ) : (ℝ × ℝ) × ℝ :=
  let y := x + x
  let z := y + y
  (pairHelper z, z)
private noncomputable def pairDuplicate (x : ℝ) : ℝ × ℝ :=
  let y := x + x + x + x + x + x + x + x
  (y + y + y + y, y + y + y + y)
private noncomputable def problemHelper (a : ℝ) : Morew.Problem ℝ ℝ where
  objective := fun x => x ^ 2 + a ^ 2
  feasible := fun _ => True
private noncomputable def nestedProblemHelper (a : ℝ) : Morew.Problem ℝ ℝ := problemHelper a
private noncomputable def identityProblemHelper (a : ℝ) : Morew.Problem ℝ ℝ where
  objective := fun _ => a
  feasible := fun _ => True
private noncomputable def squareProblemHelper (a : ℝ) : Morew.Problem ℝ ℝ where
  objective := fun _ => a ^ 2
  feasible := fun _ => True
private noncomputable def scalarDuplicate (x : ℝ) : ℝ :=
  (fun y : ℝ => y + y + y + y + y + y + y + y) x
private noncomputable def vectorDuplicate (x : ℝ) : Fin 1 → ℝ :=
  ![(fun y : ℝ => y + y + y + y + y + y + y + y) x]
private noncomputable def nestedDuplicate (x : ℝ) : ℝ :=
  (fun y : ℝ => y + y + y + y + y + y + y + y) x + 0
private noncomputable def exponentialDuplicate (x : ℝ) : ℝ :=
  Real.exp ((fun y : ℝ => y + y + y + y + y + y + y + y) x + 0)
private noncomputable def dotDuplicate (x : Fin 2 → ℝ) : ℝ :=
  dotProduct ![1, 2] ((fun y : Fin 2 → ℝ => y + y + y + y + y + y + y + y) x)
private noncomputable def nestedDotHelper (x : ℝ) : ℝ :=
  dotProduct ![1, 2] ![affineHelper x, x]

private noncomputable def finiteHelper {ι : Type} (e : Fin 2 ≃ ι) (x : ι → ℝ) : ℝ :=
  letI := Fintype.ofEquiv (Fin 2) e
  ∑ i, (x i) ^ 2
private noncomputable def finiteAffineHelper {ι : Type} (e : Fin 2 ≃ ι) (x : ι → ℝ) : ℝ :=
  letI := Fintype.ofEquiv (Fin 2) e
  ∑ i, x i
private noncomputable def nestedFiniteDotHelper {ι : Type} (e : Fin 2 ≃ ι) (i : ι)
    (x : ι → ℝ) : ℝ := dotProduct ![1, 2] ![x i, finiteAffineHelper e x]
private noncomputable def divisionAffineHelper (c : ℝ) (hc : c ≠ 0) (x : ℝ) : ℝ :=
  let _nonzero : c ≠ 0 := hc
  (x + x) / c

private opaque inventorySpace (ι : Type) (_finite : Finite ι) : Type := ι → ℝ

section
open Morew.DCP

private def coordinate (_ x : Fin 64 → ℝ) : ℝ := x 0

private def coordinateAtom (a : Fin 64 → ℝ) :
    Atom Set.univ .affine (fun x => coordinate a x) where
  sound := Curvature.Holds.affineMap (AffineMap.proj 0 : (Fin 64 → ℝ) →ᵃ[ℝ] ℝ) convex_univ

private def conditionalAtom (a : Fin 64 → ℝ) (_ : False) :
    Atom Set.univ .affine (fun x => coordinate a x) :=
  coordinateAtom a

private def repeatedAtom : Atom Set.univ .affine (fun x => coordinate x x) :=
  coordinateAtom 0

attribute [local morew_dcp] conditionalAtom coordinateAtom
attribute [local irreducible] coordinate

-- Neither a missing premise nor mismatched whole inputs require coordinate holes.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : Fin 64 → ℝ => coordinate 0 x))
  lambdaTelescope source fun xs body => do
    for name in #[``conditionalAtom, ``repeatedAtom] do
      let charged ← IO.mkRef false
      let .error _ ← Match.declaration name xs[0]! body (fun _ => pure none)
          (chargeCoordinates := fun _ => do charged.set true; return true)
        | throwError "invalid whole-input match"
      if ← charged.get then throwError "whole-input failure allocated coordinate holes"
  -- The unconditional atom remains reachable at the coordinate allocation threshold.
  let domain ← univDomain source
  for limit in #[67, 68, 69] do
    check source domain .affine true (some { maxExpansionDepth := 0, maxSearchSteps := limit })

-- A genuine coordinate template still needs the allowance for both coordinates.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => max x (x + 1)))
  lambdaTelescope source fun xs body => do
    for limit in #[1, 2] do
      let result ← Match.declaration ``Atoms.maximum xs[0]! body (fun _ => pure none)
        (chargeCoordinates := fun count => pure (count ≤ limit))
      unless result.isOk == (limit == 2) do
        throwError "coordinate reconstruction ignored the remaining allowance"

-- Explicit and automatic selection both charge one expression and one atom attempt.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => Real.exp x))
  let domain ← univDomain source
  for selection? in #[none, some (AtomSelection.declaration ``Atoms.exp),
      some (.certificate (mkConst ``Atoms.exp))] do
    check source domain .convex false (some { maxSearchSteps := 1 }) (selection? := selection?)
    check source domain .convex true (some { maxSearchSteps := 2 }) (selection? := selection?)

end

-- A missing guard should leave a budget for later obligations. A new
-- intersection can supply that guard, and resetting the domain must drop it.
open Qq in
run_elab do
  let session ← AnalysisSession.create (some { maxSearchSteps := 128 })
  let base := q(Set.univ : Set (Fin 32 → ℝ))
  let mut domain := base
  for i in [:31] do
    let k : Q(Fin 32) := toExpr (Fin.ofNat 32 (i + 1))
    domain ← session.intersectDomain domain q(Set.ofPred (fun x : Fin 32 → ℝ => 1 ≤ x $k))
  let query (domain : Expr) := do
    let goal ← mkAppM ``Set.MapsTo #[q(fun x : Fin 32 → ℝ => x 0), domain, q(Set.Ioi (0 : ℝ))]
    Evidence.Search.prove goal {
      domainFacts? := ← session.domainFacts? domain
      facts := #[], charge := Check.charge session .evidence, remaining? := some session.remaining
      extra := fun _ => pure none, rules := fun _ _ _ => pure none, ranges := none, checkedRanges := none }
  let .error .unavailable ← query domain | throwError "expected a missing coordinate guard"
  domain ← session.intersectDomain domain q(Set.ofPred (fun x : Fin 32 → ℝ => 1 ≤ x 0))
  let .ok proof ← query domain | throwError "missed a newly admitted lower bound"
  MorewTest.checkCompleteWithKernel proof "incomplete lower bound proof"
  let reset ← session.intersectDomain base q(Set.ofPred (fun x : Fin 32 → ℝ => 0 ≤ x 0))
  let .error .unavailable ← query reset | throwError "retained a guard from a different domain"
  unless (← Check.denialMarker session) == 0 do throwError "guard lookup exhausted the shared budget"

section
open Morew Morew.DCP

private noncomputable def normFive : Atom Set.univ .convex (Fn.norm2 (n := 5)) := Atoms.norm2

attribute [local morew_dcp] normFive

-- A registration for a different dimension must not trigger expansion of a failed norm.
run_elab do
  let domain ← MorewTest.Affine.elaborate (← `({p : ℝ × ℝ | 1 ≤ p.2}))
  let convexity ← MorewTest.Affine.elaborate (← `((convex_Ici (𝕜 := ℝ) (1 : ℝ)).linear_preimage
    (LinearMap.snd ℝ ℝ ℝ)))
  for term in #[
      ← `(fun p : ℝ × ℝ => let v := ![Real.exp p.1, 1 - p.1 ^ 2]; dotProduct v v / p.2),
      ← `(fun p : ℝ × ℝ => let v := ![Real.exp p.1, 1 - p.1 ^ 2]; (∑ i, v i ^ 2) / p.2)] do
    let source ← MorewTest.Affine.elaborate term
    let session ← AnalysisSession.create (some { maxSearchSteps := 2048 })
    let .error error ← session.derive source { domain, convexity } .convex
      | throwError "accepted a coordinate without the required sign"
    unless (← Check.denialMarker session) == 0 &&
        error.reason.hasTag (· == `morew.dcp.domainEvidence) do
      throwError "expected a coordinate sign failure within the search budget: {error.reason}"

private noncomputable def basicNormFive : Atom Set.univ .convex (Fn.norm2 (n := 5)) where
  sound := Atoms.norm2.sound

attribute [-morew_dcp] Atoms.norm2
attribute [local morew_dcp] basicNormFive

-- Both local rules match dimension five, but only the second supplies monotonicity.
-- Other dimensions need expansion when the default rule is disabled.
run_elab do
  let domain ← MorewTest.Affine.elaborate (← `({p : ℝ × ℝ | 1 ≤ p.2}))
  let convexity ← MorewTest.Affine.elaborate (← `((convex_Ici (𝕜 := ℝ) (1 : ℝ)).linear_preimage
    (LinearMap.snd ℝ ℝ ℝ)))
  let source ← MorewTest.Affine.elaborate (← `(fun (n : ℕ) (p : ℝ × ℝ) =>
    (∑ _i : Fin n, Real.exp p.1 ^ 2) / p.2))
  for n in #[2, 5] do
    let body := source.beta #[mkNatLit n]
    check body { domain, convexity } .convex (n == 5) (some { maxExpansionDepth := 0 })
    check body { domain, convexity } .convex true
end

-- A failed perspective composition retains the nested helper's resource limit.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : Fin 3 → ℝ =>
    (∑ i, nestedHelper (x i) ^ 2) / (1 + x 0)))
  let domain ← MorewTest.Affine.elaborate (← `({x : Fin 3 → ℝ | 0 ≤ x 0}))
  let convexity ← MorewTest.Affine.elaborate (← `((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage
    (LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)))
  let .error error ← derive source { domain, convexity } .convex (some { maxExpansionDepth := 1 })
    | throwError "nested vector helper exceeded its expansion depth"
  unless Reduction.isExpansionLimit error.reason do
    throwError "lost the expansion limit: {error.reason}"
  check source { domain, convexity } .convex true

-- Intersection inventories retain scoped input-type evidence before operand evidence.
run_elab do
  withLocalDeclD `ι (mkSort (Level.succ Level.zero)) fun index => do
    withLocalDeclD `finite (← mkAppM ``Finite #[index]) fun finite => do
      let input ← mkAppM ``inventorySpace #[index, finite]
      let sets ← mkAppM ``Set #[input]
      let leftType ← mkAppM ``Finite #[← mkAppM ``Fin #[mkNatLit 2]]
      let rightType ← mkAppM ``Finite #[← mkAppM ``Fin #[mkNatLit 3]]
      withLocalDeclD `leftFinite leftType fun leftFinite =>
        withLocalDeclD `rightFinite rightType fun rightFinite => do
          withLocalDeclD `left (← mkArrow leftType sets) fun left => do
            withLocalDeclD `right (← mkArrow rightType sets) fun right => do
              let left := mkApp left leftFinite
              let right := mkApp right rightFinite
              let inventory ← DomainFiniteInventory.create
              let combined ← inventory.intersect left right
              let repeated ← inventory.intersect combined left
              let reversed ← inventory.intersect right repeated
              for (domain, expected) in #[(combined, #[finite, leftFinite, rightFinite]),
                  (repeated, #[finite, leftFinite, rightFinite]),
                  (reversed, #[finite, rightFinite, leftFinite])] do
                let scanned ← Morew.Elab.Expr.sourceFiniteInstancesSyntax domain
                unless scanned == expected && (← inventory.finiteInstances domain) == expected do
                  throwError "intersection inventory changed finite evidence, order, or deduplication"

-- Failed alternatives retain resource charges, including cached helper occurrences.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => squareHelper x))
  lambdaTelescope source fun _ body => do
    let bounds : Morew.Elab.Expansion.Config := {
      depth := 2, steps := 1, nodes := 10000
      depthOption := `morew.dcp.maxExpansionDepth
      stepsOption := `morew.dcp.maxExpansionSteps
      nodesOption := `morew.dcp.maxExpansionNodes
      label := "DCP" }
    let session ← IO.mkRef ({} : Morew.Elab.Expansion.Session)
    let result ← Morew.Elab.State.withIsolatedMVars do
      Morew.Elab.Expansion.runWithSession (do
        discard <| Morew.Elab.Expansion.unfoldHead? bounds body 0
        Morew.Elab.Expansion.unfoldHead? bounds body 0) session
    unless result matches .error _ do throwError "expected shared occurrence exhaustion"
    let consumed ← session.get
    unless consumed.steps == 1 && consumed.nodes > 0 do
      throwError "failure restored consumed expansion resources"
    let result ← Morew.Elab.Expansion.runWithSession
      (Morew.Elab.Expansion.unfoldHead? { bounds with steps := 2 } body 0) session
    unless result matches .ok (some _) do throwError "expected cached helper expansion"
    let consumedAgain ← session.get
    unless consumedAgain.steps == 2 && consumedAgain.nodes == 2 * consumed.nodes do
      throwError "cached expansion did not incur its occurrence and size costs"

-- Projected helpers retain inspection, accounting, and diagnostic attribution.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (pairHelper x).1))
  lambdaTelescope source fun _ body => do
    let projected ← Morew.Elab.Expr.reduceStructure body
    let .proj _ _ helper := projected | throwError "expected a projected helper"
    unless ← Morew.Elab.Affine.Expansion.canUnfold projected do
      throwError "projected helper inspection failed"
    let bounds : Morew.Elab.Expansion.Config := {
      depth := 2, steps := 1, nodes := 10000
      depthOption := `morew.dcp.maxExpansionDepth
      stepsOption := `morew.dcp.maxExpansionSteps
      nodesOption := `morew.dcp.maxExpansionNodes
      label := "DCP" }
    for disabled in #[{ bounds with depth := 0 }, { bounds with steps := 0 },
        { bounds with nodes := 0 }] do
      let reduction ← Reduction.create disabled
      unless (← reduction.unfold? projected 0) matches .ok none do
        throwError "zero budget unfolded a projected helper"
      let state ← reduction.session.get
      unless state.steps == 0 && state.nodes == 0 && state.cache[helper]?.isNone do
        throwError "disabled unfolding changed expansion accounting"
    let reduction ← Reduction.create bounds
    let result ← Morew.Elab.State.withIsolatedMVars do
      let .ok (some step) ← reduction.unfoldStep? projected 0
        | throwError "projected helper did not unfold"
      unless step.helper == helper && (← isDefEq step.expression projected) do
        throwError "projected unfolding changed the source expression"
      reduction.unfold? projected 0
    let .error error := result | throwError "expected projected occurrence exhaustion"
    let consumed ← reduction.session.get
    unless error.expression == helper do
      throwError "projected exhaustion lost the responsible helper"
    unless consumed.steps == 1 && consumed.nodes > 0 && consumed.cache[helper]?.isSome do
      throwError "projected failure restored consumed expansion resources"
    let reduction := { reduction with config := { bounds with steps := 2 } }
    unless (← reduction.unfold? projected 0) matches .ok (some _) do
      throwError "expected cached projected helper expansion"
    let consumedAgain ← reduction.session.get
    unless consumedAgain.steps == 2 && consumedAgain.nodes == 2 * consumed.nodes do
      throwError "cached projected expansion did not incur its occurrence and size costs"

-- A helper does not change how independent native substitutions are accounted for.
run_elab do
  let config : Morew.Elab.DCP.Config := { maxExpansionNodes := 100 }
  for term in #[
      ← `(fun x : ℝ => expHelper x + (fun y : ℝ => y + y + y + y + y + y + y + y)
        (x + x + x + x)),
      ← `(fun x : ℝ => (fun y : ℝ => y + y + y + y + y + y + y + y)
        (x + x + x + x) + expHelper x)] do
    let source ← MorewTest.Affine.elaborate term
    check source (← univDomain source) .convex true (some config)
  let helper ← MorewTest.Affine.elaborate (← `(fun x : ℝ => expHelper x))
  let native ← MorewTest.Affine.elaborate (← `(fun x : ℝ =>
    (fun y : ℝ => y + y + y + y + y + y + y + y) (x + x + x + x)))
  let domain ← univDomain helper
  let session ← AnalysisSession.create (some config)
  let .ok helperProof ← session.derive helper domain .convex
    | throwError "expected helper certification within the node limit"
  checkCertificate helper domain .convex helperProof
  let .ok nativeProof ← session.derive native domain .affine
    | throwError "a previous helper changed native substitution accounting"
  checkCertificate native domain .affine nativeProof

-- Metadata inspection closes independent lets and never opens a named helper.
run_elab do
  let source ← MorewTest.Affine.elaborate (←
    `(fun (ι : Type) (e : Fin 2 ≃ ι) (x : ι → ℝ) =>
      letI := Fintype.ofEquiv (Fin 2) e
      ∑ i, (x i) ^ 2))
  lambdaBoundedTelescope source 2 fun parameters source => do
    let instances ← Morew.Elab.Expr.sourceFiniteInstancesSyntax source
    let expected ← mkAppM ``Finite #[parameters[0]!]
    let mut found := false
    for inst in instances do
      checkWithKernel inst
      if ← isDefEq (← inferType inst) expected then found := true
    unless found do throwError "independent finite evidence was not collected"
    let helper := mkAppN (Lean.mkConst ``finiteHelper) parameters
    unless (← Morew.Elab.Expr.sourceFiniteInstancesSyntax helper).isEmpty do
      throwError "metadata discovery unfolded a named helper"
  let boundEvidence ← MorewTest.Affine.elaborate (←
    `(fun x : ℕ → ℝ => fun i : Empty =>
      let finiteEvidence : Finite ℕ := Empty.elim i
      x 0))
  unless (← Morew.Elab.Expr.sourceFiniteInstancesSyntax boundEvidence).isEmpty do
    throwError "binder-dependent finite evidence escaped its scope"

run_elab do
  assertDCP (← `(fun (ι : Type) (e : Fin 2 ≃ ι) (x : ι → ℝ) => finiteHelper e x))
    .convex 2

run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => squareHelper x))
  let domain ← univDomain source
  check source domain .convex false (some { maxExpansionDepth := 0 })
  check source domain .convex false (some { maxExpansionSteps := 0 })
  check source domain .convex false (some { maxExpansionNodes := 0 })
  check source domain .convex true (some { maxExpansionDepth := 1 })
  check source domain .convex false (some { maxSearchSteps := 0 })
  check source domain .convex false (some { maxExpansionNodes := 1 })
  -- Limits and failed attempts belong to one call, not the next one.
  check source domain .convex
  let nested ← MorewTest.Affine.elaborate (← `(fun x : ℝ => nestedHelper x))
  check nested domain .convex false (some { maxExpansionDepth := 1 })
  check nested domain .convex true (some { maxExpansionDepth := 2 })
  let repeated ← MorewTest.Affine.elaborate (← `(fun x : ℝ => repeatedHelper x))
  check repeated domain .convex false (some { maxExpansionSteps := 2 })
  check repeated domain .convex true (some { maxExpansionSteps := 3 })
  assertRejected (← `(fun x : ℝ => sealedHelper x)) .convex
  assertRejected (← `(fun x : ℝ => opaqueHelper x)) .convex

-- Projected helper-local lets retain their scope and charged substitutions.
run_elab do
  for term in #[
      ← `(fun x : ℝ => (pairHelper x).1),
      ← `(fun x : ℝ => (pairHelper x).2)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .convex true (some { maxExpansionDepth := 1 })
    check source domain .convex false (some { maxExpansionDepth := 0 })
  for term in #[
      ← `(fun x : ℝ => (nestedPairHelper x).1.1),
      ← `(fun x : ℝ => (nestedPairHelper x).1.2)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .convex true (some { maxExpansionDepth := 2 })
    check source domain .convex false (some { maxExpansionDepth := 1 })
    check source domain .convex false (some { maxExpansionSteps := 1 })
  -- The smaller budget admits unfolding, but not the dependent-let substitution.
  for term in #[
      ← `(fun x : ℝ => (pairDuplicate (x ^ 2)).1),
      ← `(fun x : ℝ => (pairDuplicate (x ^ 2)).2)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .convex true (some { maxExpansionNodes := 10000 })
    check source domain .convex false (some { maxExpansionNodes := 1000 })

-- Scaling alternatives share expansion accounting and stop after the first success.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (0 : ℝ) * squareHelper x))
  let domain ← univDomain source
  check source domain .convex true (some { maxExpansionSteps := 1 })
  check source domain .concave false (some { maxExpansionSteps := 1 })
  check source domain .concave true (some { maxExpansionSteps := 2 })

run_elab do
  let source ← MorewTest.Affine.elaborate
    (← `(fun x : ℝ => duplicate (x ^ 2 + x ^ 2 + x ^ 2 + x ^ 2)))
  let domain ← univDomain source
  check source domain .convex false (some { maxExpansionNodes := 100 })
  check source domain .convex true (some { maxExpansionNodes := 10000 })

-- Named decision-dependent problem containers share the expression expansion limits.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (nestedProblemHelper x).objective x))
  let domain ← univDomain source
  check source domain .convex false (some { maxExpansionDepth := 0 })
  check source domain .convex false (some { maxExpansionSteps := 0 })
  check source domain .convex false (some { maxExpansionNodes := 0 })
  check source domain .convex false (some { maxExpansionDepth := 1 })
  check source domain .convex true (some { maxExpansionDepth := 2 })
  check source domain .convex false (some { maxExpansionSteps := 1 })
  check source domain .convex true (some { maxExpansionSteps := 2 })
  check source domain .convex false (some { maxExpansionNodes := 1 })
  check source domain .convex true (some { maxExpansionNodes := 10000 })
  -- Neither the whole-expression affine shortcut nor the identity argument shortcut may unfold it.
  for term in #[
      ← `(fun x : ℝ => (identityProblemHelper x).objective x + x),
      ← `(fun x : ℝ => ((identityProblemHelper x).objective x) ^ 2)] do
    let source ← MorewTest.Affine.elaborate term
    check source domain .convex false (some { maxExpansionDepth := 0 })
    check source domain .convex true (some { maxExpansionDepth := 1 })
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (squareProblemHelper x).objective x))
  check source domain .convex false (some { maxExpansionDepth := 0 })
    (selection? := some (.declaration ``Morew.DCP.Atoms.square))
  check source domain .convex true (some { maxExpansionDepth := 1 })
    (selection? := some (.declaration ``Morew.DCP.Atoms.square))
  check source domain .convex false (some { maxExpansionDepth := 1 })
    (selection? := some (.declaration ``Morew.DCP.Atoms.exp))
  -- Direct constructors, local structures, and independent model fields require no helper unfolding.
  for term in #[
      ← `(fun x : ℝ => ({ objective := fun y => y ^ 2 + x ^ 2, feasible := fun _ => True } :
        Morew.Problem ℝ ℝ).objective x),
      ← `(fun x : ℝ =>
        let p : Morew.Problem ℝ ℝ := { objective := fun y => y ^ 2 + x ^ 2, feasible := fun _ => True }
        p.objective x),
      ← `(fun x : ℝ => (nestedProblemHelper 2).objective x)] do
    let source ← MorewTest.Affine.elaborate term
    check source domain .convex true (some {
      maxExpansionDepth := 0, maxExpansionSteps := 0, maxExpansionNodes := 0 })

-- Literal coordinate selection charges beta substitutions exposed inside a helper.
run_elab do
  for term in #[
      ← `(fun x : ℝ => scalarDuplicate (x ^ 2 + x ^ 2 + x ^ 2 + x ^ 2)),
      ← `(fun x : ℝ => vectorDuplicate (x ^ 2 + x ^ 2 + x ^ 2 + x ^ 2) 0)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .convex false (some { maxExpansionNodes := 400 })
    check source domain .convex true (some { maxExpansionNodes := 10000 })
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ =>
    (![(fun y : ℝ => y + y + y + y + y + y + y + y) (x ^ 2)] : Fin 1 → ℝ) 0))
  check source (← univDomain source) .convex true (some {
    maxExpansionDepth := 0, maxExpansionSteps := 0, maxExpansionNodes := 0 })

-- Affine shortcuts also charge substitutions nested beneath arithmetic and atoms.
run_elab do
  for term in #[
      ← `(fun x : ℝ => scalarDuplicate (x + x + x + x)),
      ← `(fun x : ℝ => nestedDuplicate (x + x + x + x)),
      ← `(fun x : ℝ => exponentialDuplicate (x + x + x + x))] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .convex false (some { maxExpansionNodes := 400 })
    check source domain .convex true (some { maxExpansionNodes := 10000 })
  -- The affine reduction policy retains native vector operations and their exact certificates.
  let source ← MorewTest.Affine.elaborate (← `(fun x : Fin 2 → ℝ => dotDuplicate (x + x + x + x)))
  check source (← univDomain source) .affine true (some { maxExpansionNodes := 10000 })

-- A failed enclosing probe keeps affine shortcuts for subtrees on either side.
run_elab do
  withLocalDeclD `a (mkConst ``Real) fun a =>
    withLocalDeclD `x (mkConst ``Real) fun x => do
      let term ← mkAppM ``HMul.hMul #[a, x]
      let mut affine := x
      for _ in [:32] do affine ← mkAppM ``HAdd.hAdd #[term, affine]
      let nonlinear := mkApp (mkConst ``Real.exp) x
      for body in #[affine, ← mkAppM ``HAdd.hAdd #[affine, nonlinear],
          ← mkAppM ``HAdd.hAdd #[nonlinear, affine]] do
        let source ← mkLambdaFVars #[x] body
        check source (← univDomain source) .convex true
          (some { maxExpansionDepth := 0, maxSearchSteps := 16 })

-- Failure to prove a nonzero divisor does not discard the numerator's affine shortcut.
run_elab do
  let source ← withLocalDeclD `x (mkConst ``Real) fun x => do
    let mut body := x
    for _ in [:64] do body ← mkAppM ``HAdd.hAdd #[x, body]
    let zero ← MorewTest.Affine.elaborate (← `((0 : ℝ)))
    body ← mkAppM ``HDiv.hDiv #[body, zero]
    mkLambdaFVars #[x] body
  check source (← univDomain source) .convex true
    (some { maxExpansionDepth := 0, maxSearchSteps := 192 })

run_elab do
  assertDCP (← `(fun x : ℝ => (affineHelper x) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => |affineHelper x|)) .convex
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (affineHelper x) ^ 2))
  let domain ← univDomain source
  check source domain .convex false (some { maxExpansionDepth := 0 })
  check source domain .convex true (some { maxExpansionDepth := 1 })
  let nested ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (nestedAffineHelper x) ^ 2))
  check nested domain .convex false (some { maxExpansionDepth := 1 })
  check nested domain .convex true (some { maxExpansionDepth := 2 })
  let repeated ← MorewTest.Affine.elaborate
    (← `(fun x : ℝ => (affineHelper x) ^ 2 + |affineHelper x|))
  check repeated domain .convex false (some { maxExpansionSteps := 1 })
  check repeated domain .convex true (some { maxExpansionSteps := 2 })

run_elab do
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (a : ℝ) (x : ℝ) => a * affineHelper x + affineHelper x * a))
  lambdaBoundedTelescope expression 1 fun _ source => do
    let domain ← univDomain source
    check source domain .affine false (some { maxExpansionDepth := 0 })
    check source domain .affine true (some { maxExpansionDepth := 1 })
    check source domain .affine false (some { maxExpansionSteps := 1 })
    check source domain .affine true (some { maxExpansionSteps := 2 })
    check source domain .affine false (some { maxSearchSteps := 1 })

-- Helpers inside affine vector and matrix operands share the enclosing DCP budgets.
run_elab do
  for term in #[
      ← `(fun x : ℝ => dotProduct ![(1 : ℝ), 2] ![affineHelper x, x]),
      ← `(fun x : ℝ => Matrix.mulVec !![(1 : ℝ), 2; 3, 4] ![affineHelper x, x] 0)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .affine
    check source domain .affine false (some { maxExpansionDepth := 0 })
    check source domain .affine false (some { maxExpansionSteps := 0 })
    check source domain .affine false (some { maxExpansionNodes := 0 })
    check source domain .affine true (some { maxExpansionDepth := 1, maxExpansionSteps := 1 })
    check source domain .affine false (some { maxExpansionNodes := 1 })
    check source domain .affine true (some { maxExpansionNodes := 10000 })
  let nested ← MorewTest.Affine.elaborate (← `(fun x : ℝ => nestedDotHelper x))
  let domain ← univDomain nested
  check nested domain .affine false (some { maxExpansionDepth := 1 })
  check nested domain .affine true (some { maxExpansionDepth := 2, maxExpansionSteps := 2 })
  let repeated ← MorewTest.Affine.elaborate
    (← `(fun x : ℝ => dotProduct ![(1 : ℝ), 2] ![affineHelper x, affineHelper x]))
  check repeated domain .affine false (some { maxExpansionSteps := 1 })
  check repeated domain .affine true (some { maxExpansionSteps := 2 })
  -- The enclosing atom and unsuccessful affine checks must leave the single helper step available.
  for term in #[
      ← `(fun x : ℝ => Real.exp (dotProduct ![(1 : ℝ), 2] ![affineHelper x, x])),
      ← `(fun x : ℝ => Real.exp (Real.exp (affineHelper x)))] do
    let source ← MorewTest.Affine.elaborate term
    check source domain .convex true (some { maxExpansionSteps := 1 })
  assertRejected (← `(fun x : ℝ =>
    letI : HAdd ℝ ℝ ℝ := ⟨fun a b => a - b⟩
    dotProduct ![(1 : ℝ), 2] ![affineHelper x + x, x])) .affine

section
open Morew Morew.DCP

private abbrev MatrixInput := Matrix (Fin 2) (Fin 2) ℝ
private abbrev FractionInput := (Fin 2 → ℝ) × MatrixInput

private noncomputable def aliasedNorm :
    Atom Set.univ .convex (fun X : MatrixInput => Fn.normNuc X) := Atoms.normNuc

private noncomputable def aliasedFraction :
    Atom {p : FractionInput | p.2.PosDef} .convex
      (fun p => Fn.matFrac p.1 p.2) := Atoms.matFrac

private noncomputable def conditionalFraction (_ : False) :
    Atom {p : FractionInput | p.2.PosDef} .convex
      (fun p => Fn.matFrac p.1 p.2) := aliasedFraction

private noncomputable def shiftedMatrix (X : MatrixInput) := X + 1
private noncomputable def doubledVector (x : Fin 2 → ℝ) := x + x

-- Once both projections determine the pair, a missing premise cannot benefit from rebuilding it.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun p : FractionInput => Fn.matFrac p.1 p.2))
  lambdaTelescope source fun xs body => do
    let charged ← IO.mkRef false
    let .error error ← Match.declaration ``conditionalFraction xs[0]! body (fun _ => pure none)
        (chargeCoordinates := fun _ => do charged.set true; return true)
      | throwError "missing matrix fraction premise was accepted"
    unless Match.isMissingPremise error.reason && !(← charged.get) do
      throwError "missing independent premise triggered product reconstruction"

-- Aliased matrix and product inputs use the same charged affine composition as the native types.
run_elab do
  let norm ← MorewTest.Affine.elaborate (← `(fun X : MatrixInput => Fn.normNuc (shiftedMatrix X)))
  let fraction ← MorewTest.Affine.elaborate
    (← `(fun p : FractionInput => Fn.matFrac (doubledVector p.1) p.2))
  let domain ← MorewTest.Affine.elaborate (← `({p : FractionInput | p.2.PosDef}))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_posDef.linear_preimage
    (LinearMap.snd ℝ (Fin 2 → ℝ) MatrixInput)))
  for (source, context, name) in #[(norm, ← univDomain norm, ``aliasedNorm),
      (fraction, { domain, convexity }, ``aliasedFraction)] do
    let selection? := some (AtomSelection.declaration name)
    check source context .convex false (some { maxExpansionSteps := 0 }) (selection? := selection?)
    check source context .convex true (some { maxExpansionSteps := 1 }) (selection? := selection?)
  withoutExpansion (← `(fun X : MatrixInput => Fn.normNuc (X * X))) .convex false
    (some (.declaration ``aliasedNorm))

end

-- Nested helper evidence remains independent of the decision point and inside its original scope.
run_elab do
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (ι : Type) (e : Fin 2 ≃ ι) (x : ι → ℝ) =>
      dotProduct ![(1 : ℝ), 2] ![finiteAffineHelper e x, 0]))
  lambdaBoundedTelescope expression 2 fun _ source => do
    let domain ← univDomain source
    check source domain .affine false (some { maxExpansionDepth := 0 })
    check source domain .affine true (some { maxExpansionDepth := 1, maxExpansionSteps := 1 })
  for term in #[
      ← `(fun (ι : Type) (e : Fin 2 ≃ ι) (i : ι) (x : ι → ℝ) =>
        dotProduct ![(1 : ℝ), 2] ![x i, finiteAffineHelper e x]),
      ← `(fun (ι : Type) (e : Fin 2 ≃ ι) (i : ι) (x : ι → ℝ) =>
        dotProduct ![(1 : ℝ), 2] ![finiteAffineHelper e x, x i])] do
    let expression ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope expression 3 fun _ source => do
      let domain ← univDomain source
      check source domain .affine false (some { maxExpansionDepth := 0 })
      check source domain .affine true (some { maxExpansionDepth := 1, maxExpansionSteps := 1 })
      check source domain .affine false (some { maxExpansionNodes := 1 })
      check source domain .affine true (some { maxExpansionNodes := 10000 })
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (ι : Type) (e : Fin 2 ≃ ι) (i : ι) (x : ι → ℝ) => nestedFiniteDotHelper e i x))
  lambdaBoundedTelescope expression 3 fun _ source => do
    let domain ← univDomain source
    check source domain .affine false (some { maxExpansionDepth := 1 })
    check source domain .affine true (some { maxExpansionDepth := 2, maxExpansionSteps := 2 })
    check source domain .affine false (some { maxExpansionSteps := 1 })
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (ι : Type) (e : Fin 2 ≃ ι) (x : ι → ℝ) =>
      Real.exp (Real.exp (finiteAffineHelper e x))))
  lambdaBoundedTelescope expression 2 fun _ source => do
    check source (← univDomain source) .convex true (some { maxExpansionSteps := 1 })
  assertDCP (← `(fun (c : ℝ) (hc : c ≠ 0) (x : ℝ) =>
    dotProduct ![(1 : ℝ), 2] ![divisionAffineHelper c hc x, x])) .affine 2
  assertRejected (← `(fun x : ℕ → ℝ => dotProduct ![(1 : ℝ), 2] ![x 0, x 1])) .affine

-- Decision-dependent aliases remain inside the certified function's point binder.
run_elab do
  for term in #[
      ← `(fun x : ℝ => let y := x ^ 2; y + y),
      ← `(fun x : ℝ => let y := x + x; y ^ 2),
      ← `(fun x : ℝ => let y := Real.exp x; y ^ 2),
      ← `(fun x : ℝ => let y := x ^ 2; let z := y + y; z + z)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .convex
    check source domain .convex true (some {
      maxExpansionDepth := 0, maxExpansionSteps := 0, maxExpansionNodes := 0 })
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => let y := x + x; y ^ 2))
  let domain ← univDomain source
  check source domain .convex true (some { maxExpansionDepth := 0 })
    (selection? := some (.declaration ``Morew.DCP.Atoms.square))
  check source domain .convex false (some { maxExpansionDepth := 0 })
    (selection? := some (.declaration ``Morew.DCP.Atoms.exp))
  assertRejected (← `(fun x : ℝ =>
    let y := x ^ 2
    letI : HAdd ℝ ℝ ℝ := ⟨fun a b => a - b⟩
    y + Real.exp x)) .convex

-- Aliases share helper occurrence, depth, and substitution-size limits.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => aliasedHelper x))
  let domain ← univDomain source
  check source domain .convex false (some { maxExpansionDepth := 1 })
  check source domain .convex true (some { maxExpansionDepth := 2 })
  check source domain .convex false (some { maxExpansionSteps := 2 })
  check source domain .convex true (some { maxExpansionSteps := 3 })
  check source domain .convex false (some { maxExpansionNodes := 100 })
  check source domain .convex true (some { maxExpansionNodes := 10000 })

-- Independent finite instances stay in scope around a decision-dependent alias.
run_elab do
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (ι : Type) (e : Fin 2 ≃ ι) (x : ι → ℝ) =>
      letI := Fintype.ofEquiv (Fin 2) e
      let y := ∑ i, (x i) ^ 2
      y + y))
  lambdaBoundedTelescope expression 2 fun _ source => do
    check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })

private theorem nonnegative {a : ℝ} (h : 0 ≤ a ∨ False) : 0 ≤ a :=
  h.elim id False.elim

private noncomputable def proofLetHelper (a : ℝ) (h : 0 ≤ a ∨ False) (x : ℝ) : ℝ :=
  let _ha : 0 ≤ a := nonnegative h
  a * x ^ 2

private noncomputable def scaledExp (a x : ℝ) : ℝ := a * Real.exp x

@[morew_dcp] private noncomputable def scaledExpAtom (a : ℝ) (ha : 0 ≤ a) :
    Morew.DCP.Atom Set.univ .convex (scaledExp a) where
  sound := Morew.DCP.Atoms.exp.sound.smul_nonneg a ha
  ranges := [{ target := Set.Ici 0, sound := fun x _ => mul_nonneg ha (Real.exp_pos x).le }]

private noncomputable def proofRangeHelper (a : ℝ) (h : 0 ≤ a ∨ False) (x : ℝ) : ℝ :=
  let _ha : 0 ≤ a := nonnegative h
  scaledExp a x

-- Independent proof lets remain available to discharge scalar-sign obligations.
run_elab do
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (a : ℝ) (h : 0 ≤ a ∨ False) (x : ℝ) =>
      let ha : 0 ≤ a := nonnegative h
      let y := x ^ 2
      a * y))
  lambdaBoundedTelescope expression 2 fun _ source => do
    check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })

-- Compiled proof lets and `have` bindings retain their values in certificates and range facts.
run_elab do
  for term in #[
      ← `(fun (a : ℝ) (h : 0 ≤ a ∨ False) (x : ℝ) => proofLetHelper a h x),
      ← `(fun (a : ℝ) (h : 0 ≤ a ∨ False) (x : ℝ) =>
        have _ha : 0 ≤ a := nonnegative h
        a * x ^ 2),
      ← `(fun (a : ℝ) (h : 0 ≤ a ∨ False) (x : ℝ) => (proofRangeHelper a h x) ^ 2)] do
    let expression ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope expression 2 fun _ source => do
      check source (← univDomain source) .convex true (some { maxExpansionDepth := 1 })

private meta def checkAuxiliary (success : Bool) : TermElabM Unit := do
  let term ← if success then
      `(fun (a : ℝ) (_h : 0 ≤ a ∨ False) (x : ℝ) => a * x ^ 2)
    else `(fun (a : ℝ) (_h : 0 ≤ a ∨ False) (x : ℝ) => a * x ^ 2 + Real.sin x)
  let expression ← MorewTest.Affine.elaborate term
  lambdaBoundedTelescope expression 2 fun parameters source => do
    let names ← IO.mkRef (#[] : Array Name)
    let provider : EvidenceProvider := { prove? := fun goal => do
      let proof ← mkAppM ``nonnegative #[parameters[1]!]
      unless ← isDefEq (← inferType proof) goal do return none
      let closed ← mkLambdaFVars parameters proof
      let name ← mkAuxLemma [] (← inferType closed) closed (cache := false)
      names.modify (·.push name)
      let scratch ← mkFreshExprMVar goal
      scratch.mvarId!.assign (mkAppN (Lean.mkConst name) parameters)
      return some (← instantiateMVars scratch) }
    let domain ← univDomain source
    let pending ← mkFreshExprMVar (Lean.mkConst ``Nat)
    let assigned ← mkFreshExprMVar (Lean.mkConst ``Nat)
    assigned.mvarId!.assign (mkNatLit 7)
    for _ in [:2] do
      names.set #[]
      check source domain .convex success none provider
      unless !(← names.get).isEmpty do throwError "the evidence callback was not exercised"
      let mut surviving := false
      for name in ← names.get do
        if (← getEnv).contains name then surviving := true
      unless surviving == success do
        throwError "auxiliary declarations did not follow certificate success/failure"
    if ← pending.mvarId!.isAssigned then throwError "caller metavariable was assigned"
    unless (← instantiateMVars assigned) == mkNatLit 7 do
      throwError "caller assignment was changed"

run_elab do
  checkAuxiliary false
  checkAuxiliary true
  let source ← MorewTest.elaborateUnchecked (← `(fun x : ℝ => (_ : ℝ) * x ^ 2))
  check source (← univDomain source) .convex false

private def rangeProbe (_x : ℝ) : ℝ := 1

private theorem rangeProbe_pos (x : ℝ) : 0 < rangeProbe x := zero_lt_one

@[morew_dcp] private def strictRange :
    Morew.DCP.Atom Set.univ .constant rangeProbe where
  sound := Morew.DCP.Curvature.Holds.const .constant convex_univ 1
  ranges := [{
    target := Set.Ioi 0
    sound := fun x _ => rangeProbe_pos x }]

section
attribute [local irreducible] rangeProbe

-- Standalone evidence search uses supplied proofs without opening registered ranges.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => 0 < rangeProbe x))
  let domain ← univDomain source
  lambdaTelescope source fun parameters goal => do
    let session ← AnalysisSession.create
    let before ← getMCtx
    let .error .unavailable ← session.proveWithReason domain goal
      | throwError "standalone evidence search opened a registered range"
    let supplied ← mkAppM ``rangeProbe_pos #[parameters[0]!]
    let some proof ← session.prove domain goal #[supplied]
      | throwError "the supplied proof did not close the goal"
    MorewTest.checkCompleteWithKernel proof "incomplete supplied range proof"
    unless ← isDefEq (← inferType proof) goal do throwError "incorrect supplied range proof"
    MorewTest.assertExprMVarStateUnchanged before "DCP evidence with a supplied range"

end

end MorewTest.DCP.StateLimits
