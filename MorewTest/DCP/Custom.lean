/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import MorewTest.DCP.CheckSupport
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith

/-! End-to-end regressions for custom typed DCP atoms. -/

namespace MorewTest.DCP.Custom

open Morew Morew.DCP
open Lean Lean.Meta Lean.Elab.Term
open MorewTest.DCP.Check
open scoped Matrix.Norms.Frobenius

noncomputable section

private def rise (x : ℝ) : ℝ := Real.exp x

@[morew_dcp] private def riseAtom : Atom Set.univ .convex rise where
  sound := convexOn_exp
  monotonicity := .increasing (Real.exp_monotone.monotoneOn Set.univ)
  ranges := [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]

private def fall (x : ℝ) : ℝ := Real.exp (-x)

@[morew_dcp] private def fallAtom : Atom Set.univ .convex fall where
  sound := convexOn_exp.comp_affineMap (-AffineMap.id ℝ ℝ)
  monotonicity := .decreasing (fun _ _ _ _ hxy => Real.exp_le_exp.mpr (neg_le_neg hxy))

private def reverse (x : ℝ) : ℝ := -x

@[morew_dcp] private def reverseAtom : Atom Set.univ .affine reverse where
  sound := ⟨(concaveOn_id convex_univ).neg, (convexOn_id convex_univ).neg⟩
  monotonicity := .decreasing (fun _ _ _ _ hxy => neg_le_neg hxy)

private def one (_ : ℝ) : ℝ := 1

@[morew_dcp] private def oneAtom : Atom Set.univ .constant one where
  sound := Curvature.Holds.const .constant convex_univ 1
  monotonicity := .increasing (fun _ _ _ _ _ => le_rfl)
  ranges := [{ target := Set.Ioi 0, sound := fun _ _ => zero_lt_one }]

private def twice (x : ℝ) : ℝ := x + x

@[morew_dcp] private def twiceAtom : Atom Set.univ .affine twice where
  sound := (Curvature.Holds.affineMap (AffineMap.id ℝ ℝ) convex_univ).add
    (Curvature.Holds.affineMap (AffineMap.id ℝ ℝ) convex_univ)

private def clipped (x : ℝ) : ℝ := max x 0

@[morew_dcp] private def clippedAtom : Atom (Set.Ici 0) .affine clipped where
  sound := by
    have affine := Curvature.Holds.affineMap (AffineMap.id ℝ ℝ) (convex_Ici (0 : ℝ))
    exact ⟨affine.1.congr (fun _ hx => (max_eq_left hx).symm),
      affine.2.congr (fun _ hx => (max_eq_left hx).symm)⟩
  ranges := [{ target := Set.Ici 0, sound := fun _ _ => le_max_right _ _ }]

private meta def withoutExpansion (term : TSyntax `term) (required : Curvature)
    (success : Bool := true)
    (selection? : Option Morew.Elab.DCP.AtomSelection := none) : TermElabM Unit := do
  let source ← MorewTest.Affine.elaborate term
  check source (← univDomain source) required success
    (some { maxExpansionDepth := 0 }) (selection? := selection?)

private meta def onWithoutExpansion (term domain convexity : TSyntax `term)
    (required : Curvature) (success : Bool := true)
    (selection? : Option Morew.Elab.DCP.AtomSelection := none) : TermElabM Unit := do
  let source ← MorewTest.Affine.elaborate term
  let domain ← MorewTest.Affine.elaborate domain
  let convexity ← MorewTest.Affine.elaborate convexity
  check source { domain, convexity } required success
    (some { maxExpansionDepth := 0 }) (selection? := selection?)

private def zeroAbove (x : ℝ) : ℝ := min x 0

@[morew_dcp] private def zeroAboveAtom : Atom (Set.Ici 0) .constant zeroAbove where
  sound := ⟨convex_Ici 0, 0, fun _ hx => min_eq_right hx⟩

private def wrappedOne (x : ℝ) : ℝ := one x

section

attribute [local irreducible] one zeroAbove

-- Constant scalar and coordinate inputs preserve constancy through registered atoms.
run_elab do
  for term in #[
      ← `(fun x : ℝ => Real.exp (one x)),
      ← `(fun x : ℝ => max (one x) (one (-x)))] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    for required in #[Curvature.constant, .affine, .convex, .concave] do
      check source domain required
      check source domain required true (some { maxExpansionDepth := 0 })
  for term in #[
      ← `(fun x : ℝ => |one x|),
      ← `(fun x : ℝ => dotProduct ![(-1 : ℝ), 2] ![one x, one (-x)]),
      ← `(fun x : ℝ => Real.log (Real.exp (one x))),
      ← `(fun x : ℝ => Real.log (one (Real.sin x)))] do
    assertDCP term .constant
    withoutExpansion term .constant
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => Real.exp (one x)))
  for selection in #[Morew.Elab.DCP.AtomSelection.declaration ``Morew.DCP.Atoms.exp,
      .certificate (mkConst ``Morew.DCP.Atoms.exp)] do
    check source (← univDomain source) .constant true (some { maxExpansionDepth := 0 })
      (selection? := some selection)

-- A compatible outer atom may still need a stronger curvature proof for its child.
run_elab do
  for term in #[
      ← `(fun x : ℝ => |Real.exp (one x)|),
      ← `(fun x : ℝ => |Real.exp (wrappedOne x)|)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .convex true (some { maxExpansionSteps := 1 })
    check source domain .convex true (some { maxExpansionSteps := 1 })
      (selection? := some (.declaration ``Morew.DCP.Atoms.abs))
  withoutExpansion (← `(fun x : ℝ => |Real.exp (one x)|)) .convex true
    (some (.declaration ``Morew.DCP.Atoms.abs))
  -- Native arithmetic also retries children with constant-input composition enabled.
  withoutExpansion (← `(fun x : ℝ => Real.exp (one x) + x)) .affine

-- A constant outer atom needs only domain evidence, even without monotonicity metadata.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => one (Real.sin x)))
  let atom ← MorewTest.Affine.elaborate
    (← `(show Atom Set.univ .constant one from { sound := oneAtom.sound }))
  check source (← univDomain source) .constant (selection? := some (.certificate atom))
  check source (← univDomain source) .constant true (some { maxExpansionDepth := 0 })
    (selection? := some (.certificate atom))
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => zeroAbove ((Real.sin x) ^ 2)))
  for required in #[Curvature.constant, .affine, .convex, .concave] do
    check source (← univDomain source) required
    check source (← univDomain source) required true (some { maxExpansionDepth := 0 })
  withoutExpansion (← `(fun x : ℝ => zeroAbove (Real.exp x))) .constant
  withoutExpansion (← `(fun x : ℝ => zeroAbove (-(Real.exp x)))) .constant false

-- Constancy is relative to the supplied domain; composition must retain that premise.
run_elab do
  let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
  for term in #[
      ← `(fun x : ℝ => Real.exp (zeroAbove x)),
      ← `(fun x : ℝ => dotProduct ![(-1 : ℝ), 2] ![zeroAbove x, one x])] do
    let source ← MorewTest.Affine.elaborate term
    check source { domain, convexity } .constant
    check source { domain, convexity } .constant true (some { maxExpansionDepth := 0 })
    check source (← univDomain source) .constant false
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => |-(one x)|))
  check source (← univDomain source) .constant true (some { maxExpansionDepth := 0 })
  check source (← univDomain source) .constant false
    (selection? := some (.declaration ``Morew.DCP.Atoms.absNonneg))
  for term in #[
      ← `(fun x : ℝ => Real.exp x),
      ← `(fun x : ℝ => max (one x) x),
      ← `(fun x : ℝ => dotProduct ![(-1 : ℝ), 2] ![one x, x]),
      ← `(fun x : ℝ =>
        letI : Mul ℝ := ⟨fun _ _ => x⟩
        dotProduct ![(1 : ℝ), 2] ![one x, one x])] do
    assertRejected term .constant
    withoutExpansion term .constant false

-- Helpers exposing constant children and their ranges use the enclosing expansion budget.
run_elab do
  for term in #[
      ← `(fun x : ℝ => Real.exp (wrappedOne x)),
      ← `(fun x : ℝ => zeroAbove (wrappedOne x))] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .constant
    check source domain .constant false (some { maxExpansionDepth := 0 })
    check source domain .constant false (some { maxExpansionSteps := 0 })
    check source domain .constant true (some { maxExpansionDepth := 1, maxExpansionSteps := 1 })

end

private def aTwiceConvexAtom : Atom Set.univ .convex twice where
  sound := twiceAtom.sound.1

private def affineChild (x : ℝ) : ℝ := x + x

section

attribute [local morew_dcp] aTwiceConvexAtom
attribute [local irreducible] twice

-- Speculative constancy must not consume the helper budget of a compatible atom.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => twice (affineChild x)))
  check source (← univDomain source) .affine true (some { maxExpansionSteps := 1 })

end

private def lowerBoundedScale (a x : ℝ) : ℝ := a * x ^ 2

@[morew_dcp] private def lowerBoundedScaleAtom (a : ℝ) (ha : 1 ≤ a) :
    Atom Set.univ .convex (lowerBoundedScale a) where
  sound := Atoms.square.sound.smul_nonneg a (zero_le_one.trans ha)

-- Numeric atom premises treat independent local lets like their values.
run_elab do
  for term in #[
      ← `(fun x : ℝ => lowerBoundedScale 2 x),
      ← `(fun x : ℝ => let a : ℝ := 2; lowerBoundedScale a x),
      ← `(fun x : ℝ => let a : ℝ := 2; let b := a + 1; lowerBoundedScale b x)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .convex
      (selection? := some (.declaration ``lowerBoundedScaleAtom))
    check source domain .convex true (some { maxExpansionDepth := 0 })
  for (term, parameterCount, success) in #[
      (← `(fun x : ℝ => let a : ℝ := 0; lowerBoundedScale a x), 0, false),
      (← `(fun a x : ℝ => let b := a; lowerBoundedScale b x), 1, false),
      (← `(fun (a : ℝ) (_ : 1 ≤ a) (x : ℝ) =>
        let b := a; lowerBoundedScale b x), 2, true)] do
    let expression ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope expression parameterCount fun _ source => do
      let domain ← univDomain source
      check source domain .convex success
        (selection? := some (.declaration ``lowerBoundedScaleAtom))
      check source domain .convex success (some { maxExpansionDepth := 0 })

-- Retrying with constant inputs reuses the already matched atom and its premise.
run_elab do
  let term ← MorewTest.Affine.elaborate (←
    `(fun (a : ℝ) (_ : PLift (1 ≤ a)) => fun _ : ℝ => lowerBoundedScale a 3))
  lambdaBoundedTelescope term 2 fun parameters source => do
    let witness ← mkProjection parameters[1]! `down
    let premise ← inferType witness
    let requests ← IO.mkRef (0 : Nat)
    let evidence : Morew.Elab.DCP.EvidenceProvider := { prove? := fun goal => do
      unless ← isDefEq goal premise do return none
      requests.modify (· + 1)
      return some witness }
    check source (← univDomain source) .constant (evidence := evidence)
      (selection? := some (.declaration ``lowerBoundedScaleAtom))
    unless (← requests.get) == 1 do
      throwError "constant-input search repeated the atom premise"

run_elab do
  withoutExpansion (← `(fun x : ℝ => rise (x ^ 2))) .convex
  withoutExpansion (← `(fun x : ℝ => fall (-(x ^ 2)))) .convex
  withoutExpansion (← `(fun x : ℝ => fall (x ^ 2))) .convex false
  -- The registered affine and constant curvatures must weaken before nonlinear composition.
  withoutExpansion (← `(fun x : ℝ => reverse (-(x ^ 2)))) .convex
  withoutExpansion (← `(fun x : ℝ => reverse (x ^ 2))) .concave
  withoutExpansion (← `(fun x : ℝ => one (x ^ 2))) .convex
  withoutExpansion (← `(fun x : ℝ => one (-(x ^ 2)))) .concave

-- Registered affine arguments compose without unfolding or monotonicity evidence.
run_elab do
  withoutExpansion (← `(fun x : ℝ => (twice x) ^ 2)) .convex
  withoutExpansion (← `(fun x : ℝ => |twice x|)) .convex
  withoutExpansion (← `(fun x : ℝ => twice (twice x))) .affine
  withoutExpansion (← `(fun x : ℝ => one (twice x))) .constant
  let domain ← `(Set.Ici (0 : ℝ))
  let convexity ← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))
  onWithoutExpansion (← `(fun x : ℝ => (clipped x) ^ 2)) domain convexity .convex
  onWithoutExpansion (← `(fun x : ℝ => clipped (clipped x))) domain convexity .affine
  withoutExpansion (← `(fun x : ℝ => clipped (clipped x))) .affine false

-- Fixed linear operators compose atoms affine only on the supplied domain.
run_elab do
  let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
  for term in #[
      ← `(fun x : ℝ => dotProduct ![(-1 : ℝ), 2] ![clipped x, x]),
      ← `(fun x : ℝ => dotProduct ![clipped x, x] ![(-1 : ℝ), 2]),
      ← `(fun x : ℝ => Matrix.mulVec !![(-1 : ℝ), 2] ![clipped x, x] 0),
      ← `(fun x : ℝ => Matrix.vecMul ![clipped x, x] !![(-1 : ℝ); 2] 0)] do
    let source ← MorewTest.Affine.elaborate term
    check source { domain, convexity } .affine
    check source { domain, convexity } .affine true (some { maxExpansionDepth := 0 })
    check source (← univDomain source) .affine false
  onWithoutExpansion (← `(fun x : ℝ => Real.exp (dotProduct ![(-1 : ℝ), 2] ![clipped x, x])))
    (← `(Set.Ici (0 : ℝ))) (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))) .convex

section

attribute [local irreducible] twice

-- Registered child proofs remain usable when their implementations cannot unfold.
run_elab do
  for term in #[
      ← `(fun x : ℝ => dotProduct ![(-1 : ℝ), 2] ![twice x, x]),
      ← `(fun x : ℝ => dotProduct ![twice x, x] ![(-1 : ℝ), 2]),
      ← `(fun x : ℝ => Matrix.mulVec !![(-1 : ℝ), 2] ![twice x, x] 0),
      ← `(fun x : ℝ => Matrix.vecMul ![twice x, x] !![(-1 : ℝ); 2] 0)] do
    assertDCP term .affine
    withoutExpansion term .affine
  withoutExpansion (← `(fun x : ℝ => Real.exp (Matrix.vecMul ![twice x, x] !![(-1 : ℝ); 2] 0)))
    .convex

end

-- Linear-operator atoms require fixed coefficients and the actual standard operations.
run_elab do
  for term in #[
      ← `(fun x : ℝ => dotProduct ![twice x, x] ![x, x]),
      ← `(fun x : ℝ => Matrix.mulVec !![x, x] ![twice x, x] 0),
      ← `(fun x : ℝ => Matrix.vecMul ![twice x, x] !![x; x] 0),
      ← `(fun x : ℝ =>
        letI : Mul ℝ := ⟨fun a b => a ^ 2 + b ^ 2⟩
        dotProduct ![(1 : ℝ), 2] ![twice x, x])] do
    assertRejected term .affine

private meta def withScalarParameter (term : TSyntax `term) (required : Curvature)
    (success : Bool := true) : TermElabM Unit := do
  let expression ← MorewTest.Affine.elaborate term
  lambdaBoundedTelescope expression 1 fun _ source => do
    let domain ← univDomain source
    check source domain required success
    check source domain required success (some { maxExpansionDepth := 0 })

-- Fixed scalars of unknown sign preserve registered affine and constant operands.
run_elab do
  for term in #[
      ← `(fun (a : ℝ) (x : ℝ) => a * twice x),
      ← `(fun (a : ℝ) (x : ℝ) => twice x * a),
      ← `(fun (a : ℝ) (x : ℝ) => a • twice x),
      ← `(fun (a : ℝ) (x : ℝ) => twice x • a),
      ← `(fun (a : ℝ) (x : ℝ) => twice x / a)] do
    for required in #[Curvature.affine, .convex, .concave] do
      withScalarParameter term required
  for term in #[
      ← `(fun (a : ℝ) (x : ℝ) => a * one x),
      ← `(fun (a : ℝ) (x : ℝ) => one x * a),
      ← `(fun (a : ℝ) (x : ℝ) => a • one x),
      ← `(fun (a : ℝ) (x : ℝ) => one x • a),
      ← `(fun (a : ℝ) (x : ℝ) => one x / a)] do
    withScalarParameter term .constant
  withScalarParameter (← `(fun (a : ℝ) (x : ℝ) => (a * twice x) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => twice x / 0)) .affine
  assertDCP (← `(fun x : ℝ => one x / 0)) .constant
  withoutExpansion (← `(fun x : ℝ => twice x / 0)) .affine
  withoutExpansion (← `(fun x : ℝ => one x / 0)) .constant
  for term in #[
      ← `(fun (a : ℝ) (x : ℝ) => a * rise x),
      ← `(fun (a : ℝ) (x : ℝ) => rise x * a),
      ← `(fun (a : ℝ) (x : ℝ) => a • rise x),
      ← `(fun (a : ℝ) (x : ℝ) => rise x / a)] do
    withScalarParameter term .convex false

-- Scaling preserves domain-relative affine certificates and actual operations.
run_elab do
  let expression ← MorewTest.Affine.elaborate (← `(fun (a : ℝ) (x : ℝ) => a * clipped x))
  lambdaBoundedTelescope expression 1 fun _ source => do
    let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
    let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
    check source { domain, convexity } .affine true (some { maxExpansionDepth := 0 })
  withScalarParameter (← `(fun (a : ℝ) (x : ℝ) =>
    letI : HMul ℝ ℝ ℝ := ⟨fun _ b => b ^ 2⟩
    a * twice x)) .affine false
  withScalarParameter (← `(fun (a : ℝ) (x : ℝ) =>
    letI : HSMul ℝ ℝ ℝ := ⟨fun _ b => b ^ 2⟩
    a • twice x)) .affine false
  withScalarParameter (← `(fun (a : ℝ) (x : ℝ) =>
    letI : HDiv ℝ ℝ ℝ := ⟨fun b _ => b ^ 2⟩
    twice x / a)) .affine false

private def mixed (x : Fin 3 → ℝ) : ℝ := x 0 - x 1 + (x 2) ^ 2

private def directions : Fin 3 → Monotonicity := ![.increasing, .decreasing, .unspecified]

@[morew_dcp] private def mixedAtom : Atom Set.univ .convex mixed where
  sound := by
    have affine (i : Fin 3) : Curvature.affine.Holds Set.univ (fun x : Fin 3 → ℝ => x i) :=
      Curvature.Holds.affineMap (AffineMap.proj i : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) convex_univ
    have square : ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ => (x 2) ^ 2) :=
      (show ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) from Atoms.square.sound).comp_affineMap
        (AffineMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ)
    exact ((affine 0).1.sub (affine 1).2).add square
  monotonicity := .args directions (by
    intro x _ y _ hxy
    have h₀ : x 0 ≤ y 0 := hxy 0
    have h₁ : y 1 ≤ x 1 := hxy 1
    have h₂ : x 2 = y 2 := hxy 2
    change x 0 - x 1 + (x 2) ^ 2 ≤ y 0 - y 1 + (y 2) ^ 2
    rw [h₂]
    exact add_le_add (sub_le_sub h₀ h₁) le_rfl)

private def mixedCurried (x y z : ℝ) : ℝ := x - y + z ^ 2

@[morew_dcp] private def mixedTemplate :
    Atom Set.univ .convex (fun x : Fin 3 → ℝ => mixedCurried (x 0) (x 1) (x 2)) :=
  mixedAtom

run_elab do
  withoutExpansion (← `(fun x : ℝ => mixed ![x ^ 2, -(x ^ 2), x])) .convex

run_elab do
  withoutExpansion (← `(fun x : ℝ => mixedCurried (x ^ 2) (-(x ^ 2)) x)) .convex

run_elab do
  withoutExpansion (← `(fun x : ℝ => mixed ![x ^ 2, -(x ^ 2), x ^ 2])) .convex false

-- Summation retains custom child ranges under its index and membership binders.
run_elab do
  for term in #[
      ← `(fun (n : Nat) (s : Finset (Fin n)) (x : Fin n → ℝ) => (∑ i ∈ s, rise (x i)) ^ 2),
      ← `(fun (n : Nat) (s : Finset (Fin n)) (x : Fin n → ℝ) => (1 + ∑ i ∈ s, rise (x i)) ^ 2)] do
    let family ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope family 2 fun _ source => do
      check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })

private def uniformSum {n : Nat} (x : Fin n → ℝ) : ℝ := ∑ i, x i

@[morew_dcp] private def uniformSumAtom (n : Nat) :
    Atom (Set.pi Set.univ (fun _ : Fin n => Set.Ici 0)) .convex (uniformSum (n := n)) where
  sound := by
    have domain : Convex ℝ (Set.pi Set.univ (fun _ : Fin n => Set.Ici (0 : ℝ))) :=
      convex_pi (fun _ _ => convex_Ici 0)
    exact Curvature.Holds.sum .convex Finset.univ domain (fun i _ =>
      (Curvature.Holds.affineMap (AffineMap.proj i : (Fin n → ℝ) →ᵃ[ℝ] ℝ) domain).1)
  monotonicity := .args (fun _ => .increasing) (by
    intro x _ y _ hxy
    exact Finset.sum_le_sum (fun i _ => hxy i))
  ranges := [{
    target := Set.Ici 0
    sound := fun _ hx => Finset.sum_nonneg (fun i _ => hx i (Set.mem_univ i)) }]

-- A symbolic family uses uniform directions and child ranges to meet a product domain.
run_elab do
  for term in #[
      ← `(fun (n : Nat) (x : Fin n → ℝ) => (uniformSum (fun i => rise (x i))) ^ 2),
      ← `(fun (n : Nat) (x : Fin n → ℝ) => uniformSum (fun i =>
        Real.cosh (x i) + Real.cosh (x i + 1) + Real.cosh (x i + 2) +
          Real.cosh (x i + 3) - 4)),
      ← `(fun (n : Nat) (x : ℝ) => uniformSum (n := n) (fun _i =>
        Real.cosh x + Real.cosh (x + 1) + Real.cosh (x + 2) + Real.cosh (x + 3) - 4))] do
    let family ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope family 1 fun _ source => do
      check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })

-- Constant-coordinate composition retains child ranges for a symbolic product domain.
section
attribute [local irreducible] one
run_elab do
  let family ← MorewTest.Affine.elaborate (←
    `(fun (n : Nat) (x : Fin n → ℝ) => uniformSum (fun i => one (x i))))
  lambdaBoundedTelescope family 1 fun _ source => do
    check source (← univDomain source) .constant
    check source (← univDomain source) .constant true (some { maxExpansionDepth := 0 })
end

-- A sum's scoped child ranges remain usable when the summand omits the index.
run_elab do
  for term in #[
      ← `(fun (s : Finset ℕ) (x : ℝ) => (∑ _i ∈ s, rise x) ^ 2),
      ← `(fun (s : Finset ℕ) (x : ℝ) => (∑ _i ∈ s, 2 * rise x) ^ 2)] do
    let expression ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope expression 1 fun _ source => do
      check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (s : Finset ℕ) (t : ℕ → Finset ℕ) (x : ℝ) =>
      (∑ i ∈ s, ∑ _j ∈ t i, rise x) ^ 2))
  lambdaBoundedTelescope expression 2 fun _ source => do
    check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })

-- Norm certificates retain the actual vector, Euclidean, and matrix norm instances.
@[morew_dcp] private def vectorNormAtom :
    Atom Set.univ .convex (norm : (Fin 3 → ℝ) → ℝ) where
  sound := convexOn_univ_norm

@[morew_dcp] private def euclideanNormAtom :
    Atom Set.univ .convex (norm : EuclideanSpace ℝ (Fin 3) → ℝ) where
  sound := convexOn_univ_norm

@[morew_dcp] private def matrixNormAtom :
    Atom Set.univ .convex (norm : Matrix (Fin 2) (Fin 2) ℝ → ℝ) where
  sound := convexOn_univ_norm

run_elab do
  withoutExpansion (← `(fun x : Fin 3 → ℝ => ‖(2 : ℝ) • x + 1‖)) .convex
    (selection? := some (.declaration ``vectorNormAtom))
  withoutExpansion (← `(fun x : Fin 3 → ℝ => ‖WithLp.toLp 2 (x + x)‖)) .convex
    (selection? := some (.declaration ``euclideanNormAtom))
  withoutExpansion
    (← `(fun x : Matrix (Fin 2) (Fin 2) ℝ => ‖x.transpose + x‖)) .convex
  withoutExpansion (← `(fun x : ℝ => ‖![x ^ 2, (0 : ℝ), 0]‖)) .convex false
    (selection? := some (.declaration ``vectorNormAtom))
  withoutExpansion (← `(fun x : ℝ => ‖![twice x, -(twice x), (0 : ℝ)]‖)) .convex
  onWithoutExpansion (← `(fun x : ℝ => ‖![clipped x, -(clipped x), (0 : ℝ)]‖))
    (← `(Set.Ici (0 : ℝ))) (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))) .convex

private def positiveCap (_strictFirst : Bool) (x : ℝ) : ℝ := 2 - x ^ 2

@[morew_dcp] private def positiveCapAtom (strictFirst : Bool) :
    Atom (Set.Icc (-1) 1) .concave (positiveCap strictFirst) where
  sound := by
    have square : ConvexOn ℝ (Set.Icc (-1) 1) (fun x : ℝ => x ^ 2) :=
      (show ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) from Atoms.square.sound).subset
        (fun _ _ => Set.mem_univ _) (convex_Icc (-1) 1)
    exact (concaveOn_const 2 (convex_Icc (-1) 1)).sub square
  ranges := by
    let positive : RangeFact (Set.Icc (-1) 1) (positiveCap strictFirst) := {
      target := Set.Ioi 0
      sound := by
        intro x hx
        change 0 < 2 - x ^ 2
        have bound := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)
        nlinarith }
    let upper : RangeFact (Set.Icc (-1) 1) (positiveCap strictFirst) := {
      target := Set.Iic 2
      sound := fun x _ => sub_le_self _ (sq_nonneg x) }
    exact if strictFirst then [positive, upper] else [upper, positive]

section
attribute [local irreducible] positiveCap

-- A whole-domain obligation can use a range in either order, including weakening strictness.
run_elab do
  let domain ← `(Set.Icc (-1 : ℝ) 1)
  let convexity ← `(convex_Icc (𝕜 := ℝ) (-1 : ℝ) 1)
  for order in #[← `(false), ← `(true)] do
    onWithoutExpansion (← `(fun x : ℝ => Real.log (positiveCap $order x))) domain convexity .concave
    onWithoutExpansion (← `(fun x : ℝ => Real.sqrt (positiveCap $order x))) domain convexity .concave
    -- Positivity of the weighted argument uses the range at its evaluation point.
    onWithoutExpansion (← `(fun x : ℝ => Real.log (2 * positiveCap $order x)))
      domain convexity .concave
    onWithoutExpansion (← `(fun x : ℝ => Real.log (positiveCap $order x * 2)))
      domain convexity .concave
  -- Output ranges cannot establish their own missing input-domain premise.
  withoutExpansion (← `(fun x : ℝ => Real.log (positiveCap false x))) .concave false
  withoutExpansion (← `(fun x : ℝ => Real.sqrt (positiveCap false x))) .concave false

end

private def weightedMean (x y : ℝ) : ℝ := x ^ (1 / 3 : ℝ) * y ^ (1 - 1 / 3 : ℝ)

@[morew_dcp] private def weightedMeanAtom :
    Atom {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} .concave (fun x => weightedMean (x 0) (x 1)) :=
  Atoms.weightedGeoMeanNotation (1 / 3) (by norm_num)

-- The range for a coordinate atom must remain visible in arithmetic on its original application.
run_elab do
  onWithoutExpansion (← `(fun p : ℝ × ℝ => Real.log (1 + weightedMean p.1 p.2)))
    (← `(Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)))
    (← `((convex_Ici (𝕜 := ℝ) (0 : ℝ)).prod (convex_Ici (𝕜 := ℝ) (0 : ℝ)))) .concave

private def expWithRanges (count : Nat) : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  ranges := List.replicate count { target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }

-- A standalone certificate has no consumer for its optional output ranges.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => Real.exp x))
  let domain ← univDomain source
  let atom ← mkAppM ``expWithRanges #[mkNatLit 128]
  check source domain .convex true (some { maxSearchSteps := 24 })
    (selection? := some (.certificate atom))

-- Repeated native subexpressions share their successful curvature check.
run_elab do
  let source ← withLocalDeclD `x (mkConst ``Real) fun x => do
    let term := mkApp (mkConst ``Real.exp) x
    let mut body := term
    for _ in [:7] do body ← mkAppM ``HAdd.hAdd #[body, term]
    mkLambdaFVars #[x] body
  check source (← univDomain source) .convex true
    (some { maxExpansionDepth := 0, maxSearchSteps := 32 })

-- A strict range that does not match the domain leaves the budget for sign reasoning.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (Real.exp x) ^ 2))
  check source (← univDomain source) .convex true
    (some { maxExpansionDepth := 0, maxSearchSteps := 14 })

private def deferredExp (x : ℝ) : ℝ := Real.exp x

private def shiftedCosh (_strongFirst : Bool) (x : ℝ) : ℝ := Real.cosh x

@[morew_dcp] private def shiftedCoshAtom (strongFirst : Bool) :
    Atom Set.univ .convex (shiftedCosh strongFirst) where
  sound := Morew.DCP.Atoms.cosh.sound
  ranges := by
    let strong : RangeFact Set.univ (shiftedCosh strongFirst) :=
      { target := Set.Ici 1, sound := fun x _ => Real.one_le_cosh x }
    let weak : RangeFact Set.univ (shiftedCosh strongFirst) :=
      { target := Set.Ici 0, sound := fun x _ => (Real.cosh_pos x).le }
    exact if strongFirst then strong :: List.replicate 256 weak else [weak, strong]

-- A usable checked bound closes arithmetic without visiting the remaining ranges.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (shiftedCosh true x - 1) ^ 2))
  check source (← univDomain source) .convex true
    (some { maxExpansionDepth := 0, maxSearchSteps := 96 })
  let family ← MorewTest.Affine.elaborate (←
    `(fun (y : ℝ) (_hy : 0 ≤ y) (x : ℝ) => (shiftedCosh true x + y - 1) ^ 2))
  lambdaBoundedTelescope family 2 fun _ source => do
    check source (← univDomain source) .convex true
      (some { maxExpansionDepth := 0, maxSearchSteps := 96 })

section
attribute [local irreducible] shiftedCosh rise

-- Affine arithmetic can use a later, stronger interval in either summand order.
run_elab do
  withoutExpansion (← `(fun x : ℝ => (rise x + shiftedCosh false x - 1) ^ 2)) .convex
  withoutExpansion (← `(fun x : ℝ => (shiftedCosh false x + rise x - 1) ^ 2)) .convex
  withoutExpansion (← `(fun x : ℝ => (max (rise x) (shiftedCosh false x)) ^ 2)) .convex
  withoutExpansion (← `(fun x : ℝ => (max (shiftedCosh false x) (rise x)) ^ 2)) .convex
  -- The lower bound of 1 for the hyperbolic cosine does not apply to the exponential.
  withoutExpansion (← `(fun x : ℝ => (rise x + shiftedCosh false x - 2) ^ 2)) .convex false

end

private def deferredExpRanges : Nat → List (RangeFact Set.univ deferredExp)
  | 0 => [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]
  | n + 1 => deferredExpRanges n

@[morew_dcp] private def deferredExpAtom : Atom Set.univ .convex deferredExp where
  sound := convexOn_exp
  ranges := deferredExpRanges 512

-- An expensive optional range must leave available local domain evidence usable.
run_elab do
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (_h : Set.MapsTo deferredExp Set.univ (Set.Ici (0 : ℝ))) (x : ℝ) => (deferredExp x) ^ 2))
  lambdaBoundedTelescope expression 1 fun _ source => do
    check source (← univDomain source) .convex true (some { maxExpansionDepth := 0 })

private def nativeExpRangeDelay : Nat → List (RangeFact Set.univ Real.exp)
  | 0 => []
  | n + 1 => nativeExpRangeDelay n

private def expWithDelayedRanges : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  ranges := nativeExpRangeDelay 100000

private def expWithDelayedTail : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  ranges := { target := Set.univ, sound := fun _ _ => Set.mem_univ _ } :: nativeExpRangeDelay 100000

private def expWithTrivialRanges : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  ranges := List.replicate 128 { target := Set.univ, sound := fun _ _ => Set.mem_univ _ }

-- Intrinsic sign rules remain available when optional ranges add no usable facts.
section
attribute [-morew_dcp] Morew.DCP.Atoms.exp

section
attribute [local morew_dcp] expWithDelayedRanges
run_elab withoutExpansion (← `(fun x : ℝ => (1 + Real.exp x) ^ 2)) .convex
end

section
attribute [local morew_dcp] expWithDelayedTail
run_elab withoutExpansion (← `(fun x : ℝ => (1 + Real.exp x) ^ 2)) .convex
end

section
attribute [local morew_dcp] expWithTrivialRanges
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (1 + Real.exp x) ^ 2))
  let domain ← univDomain source
  for config in #[{ maxExpansionDepth := 0 }, { maxExpansionDepth := 0, maxSearchSteps := 96 }] do
    check source domain .convex (config? := some config)
      (selection? := some (.declaration ``Morew.DCP.Atoms.squareNonneg))
end

end

-- Successful monotone composition does not retry each nested child as affine.
run_elab do
  let source ← withLocalDeclD `x (mkConst ``Real) fun x => do
    let mut body := x
    for _ in [:12] do body := mkApp (mkConst ``Real.exp) body
    mkLambdaFVars #[x] body
  check source (← univDomain source) .convex true
    (some { maxExpansionDepth := 0, maxSearchSteps := 64 })

-- Failed affine probes do not repeatedly traverse every nonlinear suffix.
-- The heartbeat limit leaves room for certificate checking and both prefix forms.
set_option maxHeartbeats 10000 in
run_elab do
  for constantPrefix in #[false, true] do
    let source ← withLocalDeclD `x (mkConst ``Real) fun x => do
      let term ← if constantPrefix then
          MorewTest.Affine.elaborate (← `((1 : ℝ)))
        else pure x
      let mut body := mkApp (mkConst ``Real.exp) x
      for _ in [:64] do body ← mkAppM ``HAdd.hAdd #[term, body]
      mkLambdaFVars #[x] body
    check source (← univDomain source) .convex true
      (some { maxExpansionDepth := 0 })

@[instance_reducible] private def exponentialNeg : Neg ℝ := ⟨Real.exp⟩

private def exponentialNegAtom : Atom Set.univ .convex (@Neg.neg ℝ exponentialNeg) where
  sound := convexOn_exp

private def cancellationAtom : Atom Set.univ .constant (fun x : ℝ => x - x) where
  sound := ⟨convex_univ, 0, fun x _ => sub_self x⟩

section

attribute [local morew_dcp] exponentialNegAtom cancellationAtom

-- Unsupported native instances leave the budget for constant-input atom composition.
run_elab do
  let source ← withLocalDeclD `x (mkConst ``Real) fun x => do
    let zero ← MorewTest.Affine.elaborate (← `((0 : ℝ)))
    let mut body ← mkAppM ``HSub.hSub #[x, x]
    for _ in [:64] do body ← mkAppM ``HAdd.hAdd #[zero, body]
    body ← mkAppOptM ``Neg.neg
      #[some (mkConst ``Real), some (mkConst ``exponentialNeg), some body]
    mkLambdaFVars #[x] body
  check source (← univDomain source) .affine true
    (some { maxExpansionDepth := 0, maxSearchSteps := 192 })

end

-- Without new range facts, changing the composition rule cannot prove the same
-- missing domain obligation, including when a child's range list is empty.
run_elab do
  for (term, goal) in #[
      (← `(fun x : ℝ => Real.log x), ← `(Set.MapsTo (fun x : ℝ => x) Set.univ (Set.Ioi 0))),
      (← `(fun x : ℝ => Real.log (twice x)), ← `(Set.MapsTo twice Set.univ (Set.Ioi 0)))] do
    let expression ← MorewTest.Affine.elaborate term
    let mapsTo ← MorewTest.Affine.elaborate goal
    let requests ← IO.mkRef (0 : Nat)
    let evidence : Morew.Elab.DCP.EvidenceProvider := { prove? := fun goal => do
      if goal.isAppOf ``Set.MapsTo && (← isDefEq goal mapsTo) then requests.modify (· + 1)
      return none }
    check expression (← univDomain expression) .concave false
      (some { maxExpansionDepth := 0 }) evidence
    unless (← requests.get) == 1 do
      throwError "domain search repeated the same obligation without new range facts"

private def boundaryEntropy (x : ℝ) : ℝ := Real.negMulLog x

@[morew_dcp] private def boundaryEntropyAtom :
    Atom (Set.Ici 0) .concave boundaryEntropy where
  sound := Real.concaveOn_negMulLog

@[morew_dcp] private def boundaryEntropyPositive :
    Atom (Set.Ioi 0) .concave boundaryEntropy where
  sound := Real.concaveOn_negMulLog.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)

example : boundaryEntropy 0 = 0 := by simp [boundaryEntropy]

run_elab do
  let domain ← `(Set.Ici (0 : ℝ))
  let convexity ← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))
  -- The named registered atom works at zero without exposing the unsupported body.
  onWithoutExpansion (← `(fun x : ℝ => boundaryEntropy x)) domain convexity .concave
  onWithoutExpansion (← `(fun x : ℝ => Real.negMulLog x)) domain convexity .concave
  -- Explicit selection must reject the narrower domain, even though automatic selection succeeds.
  onWithoutExpansion (← `(fun x : ℝ => boundaryEntropy x)) domain convexity .concave false
    (some (.declaration ``boundaryEntropyPositive))
  onWithoutExpansion (← `(fun x : ℝ => boundaryEntropy x)) domain convexity .concave false
    (some (.certificate (mkConst ``boundaryEntropyPositive)))

end

end MorewTest.DCP.Custom
