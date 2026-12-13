/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import MorewTest.DCP.CheckSupport
import MorewTest.DCP.Registry.Source
import Morew.Elab.DCP.Match
import Morew.DCP.Atoms

/-! Exact atom input reconstruction, parameter inference and typed operand matching. -/

namespace MorewTest.DCP.Match

open Lean Lean.Meta Lean.Elab.Term
open Morew Morew.DCP Morew.Elab.DCP MorewTest.DCP.Registry.Source

attribute [local morew_dcp] shortArity longArityOne longArityTwo

private meta def checkMatch (source expectedArgument : TSyntax `term) (name : Name)
    (success : Bool := true) : TermElabM Unit := do
  let source ← elaborateUnchecked source
  let expectedArgument ← elaborateUnchecked expectedArgument
  let .forallE _ inputType _ _ ← whnf (← inferType source)
    | throwError "expected a source function"
  withLocalDeclD `point inputType fun point => do
    let before ← getMCtx
    let result ← Match.declaration name point (mkApp source point)
    match result with
    | .error error =>
      if success then throwError "atom matching failed: {error.reason}"
    | .ok application =>
      unless success do throwError "atom matching unexpectedly succeeded"
      checkWithKernel application.atom
      checkWithKernel application.argument
      unless ← isDefEq application.argument (mkApp expectedArgument point) do
        throwError "unexpected extracted atom argument {application.argument}"
      unless ← isDefEq (mkApp application.function application.argument) (mkApp source point) do
        throwError "atom matching changed the source function"
    assertMVarCountersUnchanged before "atom matching changed caller metavariables"

-- Repeated inputs accept definitionally equal operands in either order.
run_elab do
  MorewTest.DCP.Check.assertDCP
    (← `(fun x : ℝ => (x + ∑ _i : Fin 0, x) + (x + 0))) .affine
    (selection? := some (.declaration ``repeated))
  let domain ← elaborateUnchecked (← `(Set.Ici (0 : ℝ)))
  let convexity ← elaborateUnchecked (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
  for term in #[← `(fun x : ℝ =>
      (![x, 0] : Fin 2 → ℝ) 0 * Real.log ((![x, 0] : Fin 2 → ℝ) 0 / 1)),
      ← `(fun x : ℝ => (![x, 0] : Fin 2 → ℝ) 0 * Real.log (x / 1)),
      ← `(fun x : ℝ => x * Real.log ((![x, 0] : Fin 2 → ℝ) 0 / 1)),
      ← `(fun x : ℝ => (x + 0) * Real.log ((x + ∑ _i : Fin 0, x) / 1)),
      ← `(fun x : ℝ => (![x, 0] : Fin 2 → ℝ) 0 *
        Real.log ((![x, 0] : Fin 2 → ℝ) 0 / 1) - (![x, 0] : Fin 2 → ℝ) 0 + 1),
      ← `(fun x : ℝ => (![x, 0] : Fin 2 → ℝ) 0 * Real.log (x / 1) - x + 1),
      ← `(fun x : ℝ => x * Real.log ((![x, 0] : Fin 2 → ℝ) 0 / 1) - (![x, 0] : Fin 2 → ℝ) 0 + 1)] do
    let source ← elaborateUnchecked term
    MorewTest.DCP.Check.check source { domain, convexity } .convex

private noncomputable def expSum : Problem ℝ ℝ := ⟨fun x => 1 + Real.exp x, fun _ => True⟩

private noncomputable def rise (x : ℝ) : ℝ := Real.exp x

@[morew_dcp] private noncomputable def riseAtom :
    Atom Set.univ .convex (fun x : ℝ => rise (id x)) := Atoms.exp

-- A reducible operand in a registered pattern can also occur in the source.
run_elab do
  for term in #[← `(fun x : ℝ => rise (id x)), ← `(fun x : ℝ => rise x)] do
    checkMatch term (← `(fun x : ℝ => x)) ``riseAtom
    MorewTest.DCP.Check.assertDCP term .convex
  checkMatch (← `(fun x : ℝ => Real.exp x)) (← `(fun x : ℝ => x)) ``riseAtom false
  MorewTest.DCP.Check.assertRejected (← `(fun x : ℝ =>
    letI : HAdd ℝ ℝ ℝ := ⟨fun a b => a - b⟩
    rise (id (x + x)))) .convex

-- Discovery and typed matching use the same source view under a fixed operand.
run_elab do
  let source ← elaborateUnchecked (← `(fun x : ℝ => Real.log (expSum.objective x)))
  withLocalDeclD `point (mkConst ``Real) fun point => do
    let body := mkApp source point
    let entries ← Registry.candidateEntries body (some point)
    unless entries.any (·.declaration == ``Atoms.softplusNative) do
      throwError "discovery lost the softplus atom under a problem projection"
    let .ok result ← Match.declaration ``Atoms.softplusNative point body
      | throwError "matching lost the softplus atom under a problem projection"
    checkWithKernel result.atom
    unless ← isDefEq result.argument point do
      throwError "matching a problem projection changed the input"

private def squareExponent : Nat := 2

private noncomputable def projectedSoftplus : Atom Set.univ .convex (fun x : ℝ =>
    (![Real.log ((![((0 : ℝ), (0 : ℝ)), ((1 + Real.exp x), 0)] : Fin 2 → ℝ × ℝ) 1).1,
      0] : Fin 2 → ℝ) 0) :=
  Atoms.softplusNative

section
attribute [local morew_dcp] projectedSoftplus

-- Literal coordinates beneath projections expose the same fixed operations on both sides.
run_elab do
  for term in #[← `(fun x : ℝ => Real.log (1 + Real.exp x)),
      ← `(fun x : ℝ =>
        Real.log ((![((0 : ℝ), (0 : ℝ)), (1 + Real.exp x, 0)] : Fin 2 → ℝ × ℝ) 1).1)] do
    checkMatch term (← `(fun x : ℝ => x)) ``projectedSoftplus
  let candidates ← checkCandidates (← `(Real.log (1 + Real.exp (2 : ℝ))))
    #[``Atoms.log, ``Atoms.softplusNative, ``projectedSoftplus]
  unless candidates.back!.operandHeads[0]?.any (·.name == ``HAdd.hAdd) do
    throwError "discovery lost the fixed operation in the atom's literal coordinate"
  discard <| checkCandidates (← `(Real.log (1 + |(2 : ℝ)|))) #[``Atoms.log]

end

run_elab do
  let source ← elaborateUnchecked (← `(fun x : ℝ =>
    Real.log ((![((0 : ℝ), (0 : ℝ)), (1 + Real.exp x, 0)] : Fin 2 → ℝ × ℝ) 1).1))
  MorewTest.DCP.Check.check source (← MorewTest.DCP.Check.univDomain source) .convex

-- A literal coordinate uses its own bound when the vector tail has symbolic length.
run_elab do
  let family ← elaborateUnchecked (← `(fun (n : ℕ) (hn : 1 < n) (x : Fin n → ℝ) =>
    Real.log ((Matrix.vecCons ((0, 0) : ℝ × ℝ)
      (fun i => (1 + Real.exp (x i), 0)) ⟨2, Nat.succ_lt_succ hn⟩).1)))
  lambdaBoundedTelescope family 2 fun _ source => do
    MorewTest.DCP.Check.check source (← MorewTest.DCP.Check.univDomain source) .convex

-- Literal coordinates identify their original vector only in the matching order.
run_elab do
  let original ← `(fun x : Fin 2 → ℝ => x)
  checkMatch (← `(fun x : Fin 2 → ℝ => x 0 + x 1)) original ``pairSum
  checkMatch (← `(fun x : Fin 2 → ℝ => x 0 + x 0)) original ``incompletePair
  checkMatch (← `(fun x : Fin 2 → ℝ => x 1 + x 0))
    (← `(fun x : Fin 2 → ℝ => ![x 1, x 0])) ``pairSum
  checkMatch (← `(fun x : Fin 2 → ℝ => x 0 + x 1)) original ``incompletePair false
  checkMatch (← `(fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) => x.1 0 + x.2 1))
    (← `(fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) => ![x.1 0, x.2 1])) ``pairSum

-- An abstract domain certifies the original vector, with no extensionality proof.
run_elab do
  let family ← elaborateUnchecked (← `(fun (s : Set (Fin 2 → ℝ)) (hs : Convex ℝ s) =>
    pairSum.restrict (Set.subset_univ s) hs))
  let source ← elaborateUnchecked (← `(fun x : Fin 2 → ℝ => x 0 + x 1))
  lambdaTelescope family fun args atom => do
    MorewTest.DCP.Check.check source { domain := args[0]!, convexity := args[1]! } .affine
      (selection? := some (.certificate atom))

private def repeatedCoordinateTotal :
    Atom Set.univ .affine (fun x : Fin 2 → ℝ => ∑ i, ∑ _j : Fin 2, x i) where
  sound := Curvature.Holds.sum .affine Finset.univ convex_univ (fun i _ =>
    Curvature.Holds.sum .affine Finset.univ convex_univ (fun _ _ =>
      Curvature.Holds.affineMap (AffineMap.proj i : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) convex_univ))

private abbrev CoordinateScalar := ℝ

private def uniformCoordinateTotal (x : Fin 2 → Fin 2 → ℝ) : ℝ := ∑ i, ∑ j, x i j

private def aliasedCoordinateTotal : Atom Set.univ .affine
    (fun x : Fin 2 → CoordinateScalar => uniformCoordinateTotal (fun i _ => x i)) :=
  repeatedCoordinateTotal

private def projectedCoordinateTotal : Atom Set.univ .affine
    (fun x : Fin 2 → CoordinateScalar => uniformCoordinateTotal (fun i _ => x (i, true).1)) :=
  repeatedCoordinateTotal

private def reconstructedCoordinateTotal : Atom Set.univ .affine
    (fun x : Fin 2 → CoordinateScalar => uniformCoordinateTotal (fun i _ => x ⟨i.val, i.isLt⟩)) :=
  repeatedCoordinateTotal

private def castCoordinateTotal : Atom Set.univ .affine
    (fun x : Fin 2 → CoordinateScalar => uniformCoordinateTotal (fun i _ => x (Fin.cast rfl i))) :=
  repeatedCoordinateTotal

section
attribute [local morew_dcp] castCoordinateTotal

-- Whole-input capture uses the opened index after projection, reconstruction, or casting.
run_elab do
  let term ← `(fun x : Fin 2 → ℝ => uniformCoordinateTotal (fun i _ => x i + 1))
  let argument ← `(fun (x : Fin 2 → ℝ) (i : Fin 2) => x i + 1)
  checkMatch term argument ``aliasedCoordinateTotal
  checkMatch term argument ``projectedCoordinateTotal
  checkMatch term argument ``reconstructedCoordinateTotal
  checkMatch term argument ``castCoordinateTotal
  let wrongBinder ← `(fun x : Fin 2 → ℝ => uniformCoordinateTotal (fun _ j => x j + 1))
  checkMatch wrongBinder argument ``reconstructedCoordinateTotal false
  checkMatch wrongBinder argument ``castCoordinateTotal false
  let source ← elaborateUnchecked term
  MorewTest.DCP.Check.check source (← MorewTest.DCP.Check.univDomain source) .affine

end

private def withIndexedInput (_ : Fin 2 → ℝ) (x : Fin 2 → ℝ) : ℝ := x 0

private def indexedAndBareAtom : Atom Set.univ .affine
    (fun x : Fin 2 → ℝ => withIndexedInput (fun i => x i) x) where
  sound := Curvature.Holds.affineMap (AffineMap.proj 0 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) convex_univ

private def shiftedCoordinates (x : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => x i + 1

section
attribute [local morew_dcp] indexedAndBareAtom

-- The bare input supplies affine coordinates without expanding the indexed helper.
run_elab do
  let source ← elaborateUnchecked (← `(fun x : Fin 2 → ℝ =>
    withIndexedInput (fun i => shiftedCoordinates x i) (fun i => x i + 1)))
  MorewTest.DCP.Check.check source (← MorewTest.DCP.Check.univDomain source) .affine
  checkMatch (← `(fun x : Fin 2 → ℝ =>
    withIndexedInput (fun i => shiftedCoordinates x i) (fun i => x i + 2)))
    (← `(fun (x : Fin 2 → ℝ) (i : Fin 2) => x i + 2)) ``indexedAndBareAtom false

end

private def mixedCoordinate (_ : ℝ) (_ : (Fin 2 → ℝ) × ℝ) (coordinate : ℝ) : ℝ :=
  coordinate

private def mixedCoordinateAtom : Atom Set.univ .affine
    (fun x : (Fin 2 → ℝ) × ℝ => mixedCoordinate (x.1 0) x x.2) where
  sound := Curvature.Holds.affineMap (AffineMap.snd : ((Fin 2 → ℝ) × ℝ) →ᵃ[ℝ] ℝ) convex_univ

private def projectedCoordinate (_ coordinate : ℝ) : ℝ := coordinate

private def projectedCoordinateAtom : Atom Set.univ .affine
    (fun p : ℝ × ℝ => projectedCoordinate p.1 p.2) where
  sound := Curvature.Holds.affineMap (AffineMap.snd : (ℝ × ℝ) →ᵃ[ℝ] ℝ) convex_univ

private def replaceSecond (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.1)

run_elab do
  checkMatch (← `(fun x : ℝ => shiftedExp 2 (x + 1)))
    (← `(fun x : ℝ => x + 1)) ``shifted
  -- Explicit selection also accepts unregistered definitions.
  checkMatch (← `(fun x : ℝ => shiftedExp 2 x)) (← `(fun x : ℝ => x)) ``alternate
  checkMatch (← `(fun x : ℝ => shiftedExp x x)) (← `(fun x : ℝ => x)) ``shifted false
  checkMatch (← `(fun x : ℝ => Real.exp x + 2)) (← `(fun x : ℝ => x)) ``shifted false
  checkMatch (← `(fun x : ℝ => x + x)) (← `(fun x : ℝ => x)) ``repeated
  checkMatch (← `(fun x : ℝ => x + 1)) (← `(fun x : ℝ => x)) ``repeated false
  checkMatch (← `(fun x : ℝ => x ^ 2 + Real.exp x))
    (← `(fun x : ℝ => ![x ^ 2, Real.exp x])) ``pairSum
  checkMatch (← `(fun x : ℝ => x + x))
    (← `(fun x : ℝ => ![x, x])) ``incompletePair false
  checkMatch (← `(fun x : ℝ => shiftedExp 2 x))
    (← `(fun x : ℝ => x)) ``withPremise
  checkMatch (← `(fun x : ℝ => shiftedExp (-2) x))
    (← `(fun x : ℝ => x)) ``withPremise false
  checkMatch (← `(fun x : ℝ => (x + 1) ^ 2))
    (← `(fun x : ℝ => x + 1)) ``Morew.DCP.Atoms.square
  checkMatch (← `(fun x : ℝ => (x + 1) ^ squareExponent))
    (← `(fun x : ℝ => x + 1)) ``Morew.DCP.Atoms.square
  checkMatch (← `(fun x : ℝ => (x + 1) ^ (1 + 1 : Nat)))
    (← `(fun x : ℝ => x + 1)) ``Morew.DCP.Atoms.square
  checkMatch (← `(fun x : ℝ => (x + 1) ^ (1 + 2 : Nat)))
    (← `(fun x : ℝ => x + 1)) ``Morew.DCP.Atoms.square false
  checkMatch (← `(fun x : ℝ => arityExp x (1 + 1) 2))
    (← `(fun x : ℝ => x)) ``longArityTwo
  checkMatch (← `(fun x : ℝ => arityExp x (@OfNat.ofNat Nat 1 ⟨2⟩) 2))
    (← `(fun x : ℝ => x)) ``longArityTwo
  checkMatch (← `(fun x : ℝ => max (x ^ 2) (Real.exp x)))
    (← `(fun x : ℝ => ![x ^ 2, Real.exp x])) ``Morew.DCP.Atoms.maximum
  checkMatch (← `(fun x : Fin 2 → ℝ => ∑ i, ∑ _j : Fin 2, (x i) ^ 2))
    (← `(fun (x : Fin 2 → ℝ) (i : Fin 2) => (x i) ^ 2)) ``repeatedCoordinateTotal
  -- The captured coordinate expression cannot refer to the other bound index.
  checkMatch (← `(fun x : Fin 2 → ℝ => ∑ _i : Fin 2, ∑ j : Fin 2, (x j) ^ 2))
    (← `(fun (x : Fin 2 → ℝ) (i : Fin 2) => (x i) ^ 2)) ``repeatedCoordinateTotal false
  -- Coordinate uses on both sides of the whole input must agree with the captured input.
  checkMatch (← `(fun x : (Fin 2 → ℝ) × ℝ => mixedCoordinate (x.1 0) x x.2))
    (← `(fun x : (Fin 2 → ℝ) × ℝ => x)) ``mixedCoordinateAtom
  checkMatch (← `(fun x : (Fin 2 → ℝ) × ℝ => mixedCoordinate (x.1 1) x x.2))
    (← `(fun x : (Fin 2 → ℝ) × ℝ => x)) ``mixedCoordinateAtom false
  checkMatch (← `(fun p : ℝ × ℝ => projectedCoordinate p.1 p.2))
    (← `(fun p : ℝ × ℝ => p)) ``projectedCoordinateAtom
  -- The root of the first projection cannot satisfy the second equation.
  checkMatch (← `(fun p : ℝ × ℝ => projectedCoordinate (replaceSecond p).1 p.2))
    (← `(fun p : ℝ × ℝ => p)) ``projectedCoordinateAtom
  checkMatch (← `(fun x : ℝ =>
    letI : HPow ℝ ℕ ℝ := ⟨fun _ _ => 0⟩
    x ^ (2 : ℕ))) (← `(fun x : ℝ => x)) ``Morew.DCP.Atoms.square false
  checkMatch (← `(fun x : ℝ =>
    letI : HPow ℝ ℕ ℝ := ⟨fun _ _ => 0⟩
    x ^ squareExponent)) (← `(fun x : ℝ => x)) ``Morew.DCP.Atoms.square false
  checkMatch (← `(fun x : ℝ => ‖x‖)) (← `(fun x : ℝ => x)) ``normAtom
  checkMatch (← `(fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖))
    (← `(fun x : EuclideanSpace ℝ (Fin 2) => x)) ``normAtom
  checkMatch (← `(fun x : ℝ =>
    letI : Norm ℝ := ⟨fun _ => 0⟩
    ‖x‖)) (← `(fun x : ℝ => x)) ``normAtom false

private noncomputable def fixedCoefficient : ℝ := 2

section
attribute [local irreducible] fixedCoefficient

run_elab do
  withLocalDeclD `point (mkConst ``Real) fun point => do
    let body ← mkAppM ``shiftedExp #[mkConst ``fixedCoefficient, point]
    let .error failure ← Match.declaration ``withPremise point body
      | throwError "matching filled an unproved premise"
    unless Match.isMissingPremise failure.reason do
      throwError "matching lost the independent premise obligation"
    let premise ← elaborateUnchecked (← `(0 ≤ fixedCoefficient))
    withLocalDeclD `nonneg premise fun _ => do
      let .ok result ← Match.declaration ``withPremise point body
        | throwError "independent atom premise was not accepted"
      checkWithKernel result.atom
    let certificate ← elaborateUnchecked (← `(alternate fixedCoefficient))
    let .ok explicit ← Match.certificate certificate point body
      | throwError "complete atom certificate was not accepted"
    checkWithKernel explicit.atom
    let .error _ ← Match.certificate (Lean.mkConst ``alternate) point body
      | throwError "a parameterized declaration was accepted as a complete atom certificate"

end

-- Whole-input matching preserves the actual operand for later analysis.
run_elab do
  let duplicated ← elaborateUnchecked (← `(fun y : ℝ => y + y))
  let coefficient ← elaborateUnchecked (← `((2 : ℝ)))
  withLocalDeclD `point (mkConst ``Real) fun point => do
    let operand := mkApp duplicated point
    let body ← mkAppM ``shiftedExp #[coefficient, operand]
    let .ok result ← Match.declaration ``shifted point body
      | throwError "matching did not preserve the source operand"
    unless result.argument == operand do
      throwError "matching reduced the captured operand"
    checkWithKernel result.atom
    checkWithKernel result.argument

run_elab do
  let source ← elaborateUnchecked (← `(fun x : ℝ => x ^ 2 + Real.exp x))
  withLocalDeclD `point (Lean.mkConst ``Real) fun point => do
    let before ← getMCtx
    let .error _ ← Match.declaration ``pairSum point (mkApp source point) { maxCoordinates := 1 }
      | throwError "coordinate extraction ignored its allocation bound"
    assertMVarCountersUnchanged before "bounded coordinate matching changed caller metavariables"

-- Failed matching must not fill a source metavariable, even through a local value.
run_elab do
  let real := Lean.mkConst ``Real
  let unknown ← mkFreshExprMVar real
  withLocalDeclD `point real fun point => do
    let body ← mkAppM ``shiftedExp #[unknown, point]
    let before ← getMCtx
    let .error _ ← Match.declaration ``shifted point body
      | throwError "an unresolved source parameter was accepted"
    unless !(← unknown.mvarId!.isAssigned) do
      throwError "matching assigned a caller metavariable"
    assertMVarCountersUnchanged before "failed matching changed caller metavariables"

end MorewTest.DCP.Match
