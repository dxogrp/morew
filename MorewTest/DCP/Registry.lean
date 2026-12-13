/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import MorewTest.DCP.CheckSupport
import MorewTest.DCP.Registry.Source
import Morew.Elab.DCP.Registry
import Morew.DCP.Atoms

/-! Scoped atom registration and candidate discovery by operation, arity and fixed operands. -/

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

open Morew Morew.DCP

attribute [local morew_dcp] shortArity longArityOne longArityTwo

private def flatAtomFunction (_x : ℝ) : ℝ := 0
private def varyingCurvature (b : Bool) : Curvature := if b then .convex else .concave

@[morew_dcp] private def parameterCurvature (b : Bool) :
    Atom Set.univ (varyingCurvature b) flatAtomFunction where
  sound := Curvature.Holds.const _ convex_univ 0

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

end MorewTest.DCP.Registry
