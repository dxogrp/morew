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

-- Candidate discovery looks through structural syntax while preserving named operations.
run_elab do
  discard <| checkCandidates (← `(Real.exp (1 : ℝ) + 2)) #[]
  discard <| checkCandidates (← `(Real.log (1 + Real.exp (2 : ℝ))))
    #[``Atoms.log, ``Atoms.softplusNative]
  discard <| checkCandidates (← `((![Real.exp (1 : ℝ), 0] : Fin 2 → ℝ) 0)) #[``Atoms.exp]
  discard <| checkCandidates (← `((![Real.exp (1 : ℝ), 0] : Fin 2 → ℝ) 0 + 2)) #[]
  discard <| checkCandidates (← `(
    (![0, (1 : ℝ) * Real.log (1 / 2) - 1] : Fin 2 → ℝ) 1 + 2))
    #[``Atoms.klDivNative]
  discard <| checkCandidates (← `((((1 : ℝ) * Real.log (1 / 2), true).1 - 1) + 2))
    #[``Atoms.klDivNative]
  discard <| checkCandidates (← `(((let a := (1 : ℝ) * Real.log (1 / 2); a) - 1) + 2))
    #[``Atoms.klDivNative]

private def identityModel : Morew.Problem ℝ ℝ := ⟨fun x => x, fun _ => True⟩

-- Unrelated additions leave the search allowance for the ordinary sum rule.
run_elab do
  for term in #[← `(fun x : ℝ => x), ← `(fun _ : ℝ => (1 : ℝ)),
      ← `(fun x : ℝ => max x 1), ← `(fun x : ℝ => |x|), ← `(fun x : ℝ => x ^ 2 - 1),
      ← `(fun x : ℝ => (![x, 0] : Fin 2 → ℝ) 0),
      ← `(fun x : ℝ => (x, true).1),
      ← `(fun x : ℝ => (let a := x; a)),
      ← `(fun x : ℝ => identityModel.objective x)] do
    let prefixFn ← elaborateUnchecked term
    let source ← withLocalDeclD `x (mkConst ``Real) fun x => do
      let left := prefixFn.beta #[x]
      let mut body := mkApp (mkConst ``Real.exp) x
      for _ in [:8] do body ← mkAppM ``HAdd.hAdd #[left, body]
      mkLambdaFVars #[x] body
    let domain ← MorewTest.DCP.Check.univDomain source
    MorewTest.DCP.Check.check source domain .convex true
      (some { maxExpansionDepth := 0, maxSearchSteps := 32 })

-- Projecting a product variable gives a rigid operand and leaves the same sum budget.
run_elab do
  let source ← elaborateUnchecked (← `(fun p : ℝ × ℝ =>
    p.1 + (p.1 + (p.1 + (p.1 + (p.1 + (p.1 + (p.1 + (p.1 + Real.exp p.2)))))))))
  let domain ← MorewTest.DCP.Check.univDomain source
  MorewTest.DCP.Check.check source domain .convex true
    (some { maxExpansionDepth := 0, maxSearchSteps := 32 })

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
    MorewTest.DCP.Check.check source { domain, convexity } .convex true
      (some { maxExpansionDepth := 0 })

private def budgetProbe (x : ℝ) : ℝ := x

@[morew_dcp] private def budgetConvex (_premise : False) : Atom Set.univ .convex budgetProbe where
  sound := convexOn_id convex_univ

@[morew_dcp] private def budgetExactAffine : Atom Set.univ .affine budgetProbe where
  sound := Curvature.Holds.affineMap (AffineMap.id ℝ ℝ) convex_univ

section
attribute [local irreducible] budgetProbe

-- An incompatible atom must leave the small shared budget available to the matching atom.
run_elab do
  selectedFor (← `(budgetProbe 0)) #[``budgetConvex, ``budgetExactAffine]
  let source ← elaborateUnchecked (← `(fun x : ℝ => budgetProbe x))
  let premiseRequests ← IO.mkRef (0 : Nat)
  let evidence : EvidenceProvider := { prove? := fun goal => do
    if goal.isConstOf ``False then premiseRequests.modify (· + 1)
    return none }
  let domain ← MorewTest.DCP.Check.univDomain source
  MorewTest.DCP.Check.check source domain .affine true (some { maxSearchSteps := 6 })
    (evidence := evidence)
  unless (← premiseRequests.get) == 0 do
    throwError "ordinary search requested a premise from an incompatible atom"

end

private noncomputable def rangeFunction (_count : Nat) (x : ℝ) : ℝ := Real.exp x

@[morew_dcp] private noncomputable def aEmptyRanges (count : Nat) (_premise : False) :
    Atom Set.univ .convex (rangeFunction count) where
  sound := convexOn_exp

@[morew_dcp] private noncomputable def zVariableRanges (count : Nat) :
    Atom Set.univ .convex (rangeFunction count) where
  sound := convexOn_exp
  ranges := List.replicate count { target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }

@[morew_dcp] private noncomputable opaque opaqueRanges (count : Nat) :
    Atom Set.univ .convex (rangeFunction count) := zVariableRanges count

private noncomputable def delayedAtom : Nat → Atom Set.univ .convex Real.exp
  | 0 => Atoms.exp
  | n + 1 => delayedAtom n

private noncomputable def wrappedRanges : Atom Set.univ .convex Real.exp := delayedAtom 1000000

section

-- Registration must inspect the typed function without evaluating certificate wrappers.
set_option maxRecDepth 64 in
attribute [local morew_dcp] wrappedRanges

run_elab do
  unless ((← Registry.entries).find? (·.declaration == ``wrappedRanges)).any (·.mayHaveRanges) do
    throwError "an unevaluated atom wrapper was treated as having no ranges"

end

run_elab do
  let entries ← Registry.entries
  for name in #[``zVariableRanges, ``opaqueRanges] do
    unless (entries.find? (·.declaration == name)).any (·.mayHaveRanges) do
      throwError "an unresolved atom range list was treated as empty"
  -- The imported atom has no ranges but remains available for curvature analysis.
  let source ← elaborateUnchecked (← `(fun x : ℝ => shiftedExp 2 x))
  MorewTest.DCP.Check.check source (← MorewTest.DCP.Check.univDomain source) .convex true
    (some { maxExpansionDepth := 0 })

section
attribute [local irreducible] rangeFunction

-- Empty range lists need no atom premises; parameter-dependent lists remain available.
run_elab do
  for count in #[0, 1] do
    let source ← withLocalDeclD `x (mkConst ``Real) fun x => do
      let value ← mkAppM ``rangeFunction #[mkNatLit count, x]
      let zero ← elaborateUnchecked (← `((0 : ℝ)))
      mkLambdaFVars #[x] (← mkAppM ``LT.lt #[zero, value])
    let domain ← MorewTest.DCP.Check.univDomain source
    lambdaTelescope source fun _ goal => do
      let premiseRequests ← IO.mkRef (0 : Nat)
      let evidence : EvidenceProvider := { prove? := fun condition => do
        if condition.isConstOf ``False then premiseRequests.modify (· + 1)
        return none }
      let session ← AnalysisSession.create (evidence := evidence)
      match ← session.prove domain goal with
      | some proof =>
        unless count == 1 do throwError "an empty range list supplied evidence"
        checkCompleteWithKernel proof "range discovery returned an incomplete proof"
        unless ← isDefEq (← inferType proof) goal do
          throwError "range discovery changed the requested proposition"
      | none =>
        unless count == 0 do throwError "parameter-dependent ranges were filtered out"
      unless (← premiseRequests.get) == 0 do
        throwError "range discovery requested a premise from an atom without ranges"

end

private meta def checkMatch (source expectedArgument : TSyntax `term) (name : Name)
    (success : Bool := true) : TermElabM Unit := do
  let source ← elaborateUnchecked source
  let expectedArgument ← elaborateUnchecked expectedArgument
  let .forallE _ inputType _ _ ← whnf (← inferType source)
    | throwError "expected a source function"
  withLocalDeclD `point inputType fun point => do
    let before ← getMCtx
    let result ← Match.declaration name point (mkApp source point) (fun _ => pure none)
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

private def squareExponent : Nat := 2

private noncomputable def projectedSoftplusSource (x : ℝ) : ℝ :=
  Real.log ((![((0 : ℝ), (0 : ℝ)), (1 + Real.exp x, 0)] : Fin 2 → ℝ × ℝ) 1).1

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
  MorewTest.DCP.Check.check source (← MorewTest.DCP.Check.univDomain source) .convex true
    (some { maxExpansionDepth := 0 })
  let helper ← elaborateUnchecked (← `(fun x : ℝ => projectedSoftplusSource x))
  MorewTest.DCP.Check.check helper (← MorewTest.DCP.Check.univDomain helper) .convex true
    (some { maxExpansionDepth := 1 })

-- A literal coordinate uses its own bound when the vector tail has symbolic length.
run_elab do
  let family ← elaborateUnchecked (← `(fun (n : ℕ) (hn : 1 < n) (x : Fin n → ℝ) =>
    Real.log ((Matrix.vecCons ((0, 0) : ℝ × ℝ)
      (fun i => (1 + Real.exp (x i), 0)) ⟨2, Nat.succ_lt_succ hn⟩).1)))
  lambdaBoundedTelescope family 2 fun _ source => do
    MorewTest.DCP.Check.check source (← MorewTest.DCP.Check.univDomain source) .convex true
      (some { maxExpansionDepth := 0 })

-- Traversing equal fixed heads can exhaust the local probe allowance before a mismatch.
run_elab do
  withoutModifyingState do
    let declaration := `deepOperandProbe
    let mut operand : Registry.OperandHead :=
      { position := 0, name := ``HAdd.hAdd, operands := #[] }
    let mut source := Lean.mkConst ``Real.pi
    for _ in [:2000] do
      operand := { position := 0, name := ``Real.exp, operands := #[operand] }
      source := mkApp (Lean.mkConst ``Real.exp) source
    source := mkApp (Lean.mkConst ``Real.exp) source
    Registry.extension.add {
      declaration
      head := ``Real.exp
      arity? := some 1
      operandHeads := #[operand] }
    let complete ← Registry.candidateEntries source
    if complete.any (·.declaration == declaration) then
      throwError "the complete probe missed the final operation mismatch"
    let initHeartbeats ← IO.getNumHeartbeats
    let bounded ← withTheReader Core.Context
      (fun ctx => { ctx with initHeartbeats, maxHeartbeats := 3200 }) <|
        Registry.candidateEntries source
    unless bounded.any (·.declaration == declaration) do
      throwError "an exhausted operand probe pruned a candidate"

-- Sharing a stable operand reduction preserves candidate selection.
run_elab do
  withoutModifyingState do
    for (declaration, name) in #[(`sumOperand, ``HAdd.hAdd), (`differenceOperand, ``HSub.hSub)] do
      Registry.extension.add {
        declaration
        head := ``Real.exp
        arity? := some 1
        operandHeads := #[{ position := 0, name, operands := #[] }] }
    let identity ← elaborateUnchecked (← `(fun x : ℝ => x))
    let argument ← elaborateUnchecked (← `((1 : ℝ) + 2))
    let source := mkApp (Lean.mkConst ``Real.exp) (mkApp identity argument)
    let calls ← IO.mkRef (0 : Nat)
    let cached ← Registry.candidateEntries source (fun operand => do
      calls.modify (· + 1)
      Morew.Elab.DCP.Reduction.structural operand) (cacheReductions := true)
    let ordinary ← Registry.candidateEntries source
    unless cached == ordinary && (← calls.get) == 1 do
      throwError "shared operand reduction changed registry discovery"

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
  MorewTest.DCP.Check.check source (← MorewTest.DCP.Check.univDomain source) .affine true
    (some { maxExpansionDepth := 0 })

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
  MorewTest.DCP.Check.check source (← MorewTest.DCP.Check.univDomain source) .affine true
    (some { maxExpansionDepth := 0 })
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

run_elab do
  withLocalDeclD `point (mkConst ``Real) fun point => do
    let body ← mkAppM ``shiftedExp #[← elaborateUnchecked (← `((2 : ℝ))), point]
    let proof ← elaborateUnchecked (← `(show (0 : ℝ) ≤ 2 by norm_num))
    let .ok result ← Match.declaration ``withPremise point body (fun _ => pure (some proof))
      | throwError "independent atom premise was not accepted"
    checkWithKernel result.atom
    let certificate ← elaborateUnchecked (← `(alternate 2))
    let .ok explicit ← Match.certificate certificate point body (fun _ => pure none)
      | throwError "complete atom certificate was not accepted"
    checkWithKernel explicit.atom
    let .error _ ← Match.certificate (Lean.mkConst ``alternate) point body (fun _ => pure none)
      | throwError "a parameterized declaration was accepted as a complete atom certificate"

-- Captured operands stay available for the caller's reduction policy.
run_elab do
  let duplicated ← elaborateUnchecked (← `(fun y : ℝ => y + y))
  let coefficient ← elaborateUnchecked (← `((2 : ℝ)))
  let certificate ← elaborateUnchecked (← `(alternate 2))
  withLocalDeclD `point (mkConst ``Real) fun point => do
    let operand := mkApp duplicated point
    let body ← mkAppM ``shiftedExp #[coefficient, operand]
    let visited ← IO.mkRef false
    let reduceSource := fun actual => do
      visited.set true
      if actual == operand then throwError "the captured operand was reduced during matching"
      Morew.Elab.Rewrite.Registry.structural actual
    let .ok result ← Match.declaration ``shifted point body (fun _ => pure none) 4096 reduceSource
      | throwError "matching did not preserve the source operand"
    unless (← visited.get) && result.argument == operand do
      throwError "matching did not use the source reduction policy or retain its operand"
    checkWithKernel result.atom
    checkWithKernel result.argument
    let failReduction : Expr → MetaM Expr := fun _ => throwError "source reduction stopped"
    let .error _ ← Match.declaration ``shifted point body (fun _ => pure none) 4096 failReduction
      | throwError "declaration matching ignored source reduction failure"
    let .error _ ← Match.certificate certificate point body (fun _ => pure none) 4096 failReduction
      | throwError "certificate matching ignored source reduction failure"

run_elab do
  let source ← elaborateUnchecked (← `(fun x : ℝ => x ^ 2 + Real.exp x))
  withLocalDeclD `point (Lean.mkConst ``Real) fun point => do
    let before ← getMCtx
    let .error _ ← Match.declaration ``pairSum point (mkApp source point) (fun _ => pure none) 1
      | throwError "coordinate extraction ignored its allocation bound"
    assertMVarCountersUnchanged before "bounded coordinate matching changed caller metavariables"

-- Failed matching must not fill a source metavariable, even through a local value.
run_elab do
  let real := Lean.mkConst ``Real
  let unknown ← mkFreshExprMVar real
  withLocalDeclD `point real fun point => do
    let body ← mkAppM ``shiftedExp #[unknown, point]
    let before ← getMCtx
    let .error _ ← Match.declaration ``shifted point body (fun _ => pure none)
      | throwError "an unresolved source parameter was accepted"
    unless !(← unknown.mvarId!.isAssigned) do
      throwError "matching assigned a caller metavariable"
    assertMVarCountersUnchanged before "failed matching changed caller metavariables"

end MorewTest.DCP.Registry
