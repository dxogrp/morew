/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import MorewTest.DCP.CheckSupport
import MorewTest.DCP.Registry.Source
import Morew.Elab.DCP.Match
import Morew.DCP.Atoms

/-! Typed atom discovery, parameter inference, and exact operand matching. -/

namespace MorewTest.DCP.Registry

open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP Source

private meta def selectedFor (source : TSyntax `term) (expected : Array Name) :
    TermElabM Unit := do
  let source ← elaborateUnchecked source
  let actual ← Registry.candidates source
  unless actual == expected do throwError "unexpected atom candidates {actual}"
  let listed := (← Registry.entries).filterMap fun entry =>
    if source.getAppFn.constName? == some entry.head then some entry.declaration else none
  unless listed == expected do throwError "atom entries disagree with candidate discovery"

private meta def selected (expected : Array Name) : TermElabM Unit := do
  selectedFor (← `(shiftedExp 1 2)) expected

private meta def selectedAdd (expected : Array Name) : TermElabM Unit := do
  selectedFor (← `((1 : ℝ) + 2)) (#[``Morew.DCP.Atoms.klDivNative] ++ expected)

run_elab do
  selected #[``shifted]

section
attribute [local morew_dcp] alternate
attribute [local morew_dcp] alternate
run_elab do
  selected #[``alternate, ``shifted]
end

section
open scoped MorewTest.DCP.Registry.Source.Scoped
run_elab do
  selected #[``Scoped.shifted, ``shifted]
end

section
attribute [-morew_dcp] shifted
run_elab do
  selected #[]
end

run_elab do
  selected #[``shifted]

-- Updating one operation head preserves other heads and declaration-name ordering.
section
attribute [local morew_dcp] repeated pairSum
run_elab do
  selectedAdd #[``pairSum, ``repeated]
  selected #[``shifted]

section
attribute [-morew_dcp] repeated
run_elab do
  selectedAdd #[``pairSum]
  selected #[``shifted]

attribute [-morew_dcp] pairSum
run_elab do
  selectedAdd #[]
  selected #[``shifted]

attribute [local morew_dcp] repeated
attribute [local morew_dcp] repeated
run_elab do
  selectedAdd #[``repeated]
  selected #[``shifted]
end

run_elab do
  selectedAdd #[``pairSum, ``repeated]
  selected #[``shifted]
end

run_elab do
  selectedAdd #[]
  selected #[``shifted]

private noncomputable def arityExp (x : ℝ) (tag : Nat) : if tag = 0 then ℝ else ℝ → ℝ :=
  if h : tag = 0 then by simpa [h] using Real.exp x
  else by simpa [h] using (fun _ : ℝ => Real.exp x)

open Morew Morew.DCP

@[morew_dcp] private noncomputable def shortArity :
    Atom Set.univ .convex (fun x : ℝ => arityExp x 0) where
  sound := by simpa [Curvature.Holds, arityExp] using convexOn_exp

@[morew_dcp] private noncomputable def longArityOne (a : ℝ) :
    Atom Set.univ .convex (fun x : ℝ => arityExp x 1 a) where
  sound := by simpa [Curvature.Holds, arityExp] using convexOn_exp

@[morew_dcp] private noncomputable def longArityTwo (a : ℝ) :
    Atom Set.univ .convex (fun x : ℝ => arityExp x 2 a) where
  sound := by simpa [Curvature.Holds, arityExp] using convexOn_exp

private def flatAtomFunction (_x : ℝ) : ℝ := 0
private def varyingCurvature (b : Bool) : Curvature := if b then .convex else .concave

@[morew_dcp] private def parameterCurvature (b : Bool) :
    Atom Set.univ (varyingCurvature b) flatAtomFunction where
  sound := Curvature.Holds.const _ convex_univ 0

private meta def checkCandidates (source : TSyntax `term) (expected : Array Name) :
    TermElabM (Array Registry.Entry) := do
  let candidates ← Registry.candidateEntries (← elaborateUnchecked source)
  unless candidates.map (·.declaration) == expected do
    throwError "unexpected shape-indexed atom candidates {candidates.map (·.declaration)}"
  return candidates

-- Arity and canonical literals prune the head bucket without unfolding aliases.
run_elab do
  selectedFor (← `(arityExp 1 0)) #[``longArityOne, ``longArityTwo, ``shortArity]
  let short ← checkCandidates (← `(arityExp 1 0)) #[``shortArity]
  unless short[0]!.arity? == some 2 && short[0]!.curvature? == some .convex do
    throwError "the registry lost the fixed atom shape or curvature"
  discard <| checkCandidates (← `(arityExp 1 1 2)) #[``longArityOne]
  for source in #[← `(arityExp 1 (1 + 1) 2),
      ← `(arityExp 1 (@OfNat.ofNat Nat 1 ⟨2⟩) 2)] do
    discard <| checkCandidates source #[``longArityOne, ``longArityTwo]
  let varying ← checkCandidates (← `(flatAtomFunction 1)) #[``parameterCurvature]
  unless varying[0]!.curvature?.isNone do
    throwError "the registry fixed a parameter-dependent curvature"

-- Real power registrations leave natural powers and products of squares to their own rules.
run_elab do
  discard <| checkCandidates (← `((2 : ℝ) ^ (1 : ℕ))) #[]
  discard <| checkCandidates (← `((2 : ℝ) ^ (2 : ℕ)))
    #[``Atoms.square, ``Atoms.squareNonneg, ``Atoms.squareNonpos]
  discard <| checkCandidates (← `((2 : ℝ) ^ (2 : ℝ)))
    #[``Atoms.rpowAboveOneNotation, ``Atoms.rpowFractionalNotation, ``Atoms.rpowNegativeNotation,
      ``Atoms.rpowOneNotation, ``Atoms.rpowZeroNotation]
  let squares ← elaborateUnchecked (← `((2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (2 : ℕ)))
  unless !(← Registry.candidateEntries squares).any (·.declaration == ``Atoms.weightedGeoMeanNotation) do
    throwError "a product of natural powers kept a weighted geometric mean candidate"

-- Candidate discovery looks through structural syntax while preserving named operations.
run_elab do
  discard <| checkCandidates (← `(Real.exp (1 : ℝ) + 2)) #[]
  discard <| checkCandidates (← `(Real.log (1 + Real.exp (2 : ℝ))))
    #[``Atoms.log, ``Atoms.softplusNative]
  discard <| checkCandidates (← `(Real.log (1 : Matrix (Fin 2) (Fin 2) ℝ).det))
    #[``Atoms.log, ``Atoms.logDetNative]
  discard <| checkCandidates (← `((![Real.exp (1 : ℝ), 0] : Fin 2 → ℝ) 0)) #[``Atoms.exp]
  discard <| checkCandidates (← `((![Real.exp (1 : ℝ), 0] : Fin 2 → ℝ) 0 + 2)) #[]
  discard <| checkCandidates (← `(
    (![0, (1 : ℝ) * Real.log (1 / 2) - 1] : Fin 2 → ℝ) 1 + 2))
    #[``Atoms.klDivNative]
  discard <| checkCandidates (← `((((1 : ℝ) * Real.log (1 / 2), true).1 - 1) + 2))
    #[``Atoms.klDivNative]
  discard <| checkCandidates (← `(((let a := (1 : ℝ) * Real.log (1 / 2); a) - 1) + 2))
    #[``Atoms.klDivNative]

-- Repeated inputs accept definitionally equal operands in either order.
run_elab do
  let domain ← elaborateUnchecked (← `(Set.Ici (0 : ℝ)))
  let convexity ← elaborateUnchecked (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
  for term in #[← `(fun x : ℝ =>
      (![x, 0] : Fin 2 → ℝ) 0 * Real.log ((![x, 0] : Fin 2 → ℝ) 0 / 1)),
      ← `(fun x : ℝ => (![x, 0] : Fin 2 → ℝ) 0 * Real.log (x / 1)),
      ← `(fun x : ℝ => x * Real.log ((![x, 0] : Fin 2 → ℝ) 0 / 1)),
      ← `(fun x : ℝ => (![x, 0] : Fin 2 → ℝ) 0 *
        Real.log ((![x, 0] : Fin 2 → ℝ) 0 / 1) - (![x, 0] : Fin 2 → ℝ) 0 + 1),
      ← `(fun x : ℝ => (![x, 0] : Fin 2 → ℝ) 0 * Real.log (x / 1) - x + 1),
      ← `(fun x : ℝ => x * Real.log ((![x, 0] : Fin 2 → ℝ) 0 / 1) - (![x, 0] : Fin 2 → ℝ) 0 + 1)] do
    let source ← elaborateUnchecked term
    MorewTest.DCP.Check.check source { domain, convexity } .convex

private def overlap (x : ℝ) : ℝ := x

@[morew_dcp] private def overlapConvex (_premise : False) : Atom Set.univ .convex overlap where
  sound := convexOn_id convex_univ

@[morew_dcp] private def overlapAffine : Atom Set.univ .affine overlap where
  sound := Curvature.Holds.affineMap (AffineMap.id ℝ ℝ) convex_univ

section
attribute [local irreducible] overlap

-- A missing premise for one atom leaves a compatible affine declaration available.
run_elab do
  selectedFor (← `(overlap 0)) #[``overlapAffine, ``overlapConvex]
  MorewTest.DCP.Check.assertDCP (← `(fun x : ℝ => overlap x)) .affine

end

private noncomputable def delayedAtom : Nat → Atom Set.univ .convex Real.exp
  | 0 => Atoms.exp
  | n + 1 => delayedAtom n

private noncomputable def wrappedRanges : Atom Set.univ .convex Real.exp := delayedAtom 1000000

section

-- Registration must inspect the typed function without evaluating certificate wrappers.
set_option maxRecDepth 64 in
attribute [local morew_dcp] wrappedRanges

run_elab do
  unless (← Registry.entries).any (·.declaration == ``wrappedRanges) do
    throwError "registration did not retain the wrapped atom"

end

run_elab do
  -- The imported atom has no ranges but remains available for curvature analysis.
  let source ← elaborateUnchecked (← `(fun x : ℝ => shiftedExp 2 x))
  MorewTest.DCP.Check.check source (← MorewTest.DCP.Check.univDomain source) .convex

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

private noncomputable def expSum : Problem ℝ ℝ := ⟨fun x => 1 + Real.exp x, fun _ => True⟩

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

end MorewTest.DCP.Registry
