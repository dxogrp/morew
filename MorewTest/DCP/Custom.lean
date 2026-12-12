/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import MorewTest.DCP.CheckSupport
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed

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

private def zeroAbove (x : ℝ) : ℝ := min x 0

@[morew_dcp] private def zeroAboveAtom : Atom (Set.Ici 0) .constant zeroAbove where
  sound := ⟨convex_Ici 0, 0, fun _ hx => min_eq_right hx⟩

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
  for term in #[
      ← `(fun x : ℝ => |one x|),
      ← `(fun x : ℝ => dotProduct ![(-1 : ℝ), 2] ![one x, one (-x)]),
      ← `(fun x : ℝ => Real.log (Real.exp (one x))),
      ← `(fun x : ℝ => Real.log (one (Real.sin x)))] do
    assertDCP term .constant
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => Real.exp (one x)))
  for selection in #[Morew.Elab.DCP.AtomSelection.declaration ``Morew.DCP.Atoms.exp,
      .certificate (mkConst ``Morew.DCP.Atoms.exp)] do
    check source (← univDomain source) .constant
      (selection? := some selection)

-- Stronger child curvature can discharge a nonmonotone outer atom.
run_elab do
  let term ← `(fun x : ℝ => |Real.exp (one x)|)
  assertDCP term .convex
  assertDCP term .convex (selection? := some (.declaration ``Morew.DCP.Atoms.abs))
  assertDCP (← `(fun x : ℝ => Real.exp (one x) + x)) .affine

-- A constant outer atom needs only domain evidence, even without monotonicity metadata.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => one (Real.sin x)))
  let atom ← MorewTest.Affine.elaborate
    (← `(show Atom Set.univ .constant one from { sound := oneAtom.sound }))
  check source (← univDomain source) .constant (selection? := some (.certificate atom))
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => zeroAbove ((Real.sin x) ^ 2)))
  for required in #[Curvature.constant, .affine, .convex, .concave] do
    check source (← univDomain source) required
  assertDCP (← `(fun x : ℝ => zeroAbove (Real.exp x))) .constant
  assertRejected (← `(fun x : ℝ => zeroAbove (-(Real.exp x)))) .constant

-- Constancy is relative to the supplied domain; composition must retain that premise.
run_elab do
  let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
  for term in #[
      ← `(fun x : ℝ => Real.exp (zeroAbove x)),
      ← `(fun x : ℝ => dotProduct ![(-1 : ℝ), 2] ![zeroAbove x, one x])] do
    let source ← MorewTest.Affine.elaborate term
    check source { domain, convexity } .constant
    check source (← univDomain source) .constant false
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => |-(one x)|))
  check source (← univDomain source) .constant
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

-- The registered child supplies its positive range.
run_elab do
  assertDCP (← `(fun x : ℝ => zeroAbove (one x))) .constant

end

private def aTwiceConvexAtom : Atom Set.univ .convex twice where
  sound := twiceAtom.sound.1

section

attribute [local morew_dcp] aTwiceConvexAtom
attribute [local irreducible] twice

-- A convex registration for the same function cannot hide its affine registration.
run_elab do
  assertDCP (← `(fun x : ℝ => twice (x + x))) .affine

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
    check source domain .convex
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
      check source domain .convex success

-- Explicit selection retains the atom premise even for a constant input.
run_elab do
  let selection := some (Morew.Elab.DCP.AtomSelection.declaration ``lowerBoundedScaleAtom)
  assertDCP (← `(fun (a : ℝ) (_ : 1 ≤ a) (_ : ℝ) => lowerBoundedScale a 3)) .constant 2 selection
  assertRejected (← `(fun (a : ℝ) (_ : ℝ) => lowerBoundedScale a 3)) .constant 1 selection

run_elab do
  assertDCP (← `(fun x : ℝ => rise (x ^ 2))) .convex
  assertDCP (← `(fun x : ℝ => fall (-(x ^ 2)))) .convex
  assertRejected (← `(fun x : ℝ => fall (x ^ 2))) .convex
  -- The registered affine and constant curvatures must weaken before nonlinear composition.
  assertDCP (← `(fun x : ℝ => reverse (-(x ^ 2)))) .convex
  assertDCP (← `(fun x : ℝ => reverse (x ^ 2))) .concave
  assertDCP (← `(fun x : ℝ => one (x ^ 2))) .convex
  assertDCP (← `(fun x : ℝ => one (-(x ^ 2)))) .concave

-- Registered affine arguments compose without unfolding or monotonicity evidence.
run_elab do
  assertDCP (← `(fun x : ℝ => (twice x) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => |twice x|)) .convex
  assertDCP (← `(fun x : ℝ => twice (twice x))) .affine
  assertDCP (← `(fun x : ℝ => one (twice x))) .constant
  let domain ← `(Set.Ici (0 : ℝ))
  let convexity ← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))
  assertDCPOn (← `(fun x : ℝ => (clipped x) ^ 2)) domain convexity .convex
  assertDCPOn (← `(fun x : ℝ => clipped (clipped x))) domain convexity .affine
  assertRejected (← `(fun x : ℝ => clipped (clipped x))) .affine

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
    check source (← univDomain source) .affine false
  assertDCPOn (← `(fun x : ℝ => Real.exp (dotProduct ![(-1 : ℝ), 2] ![clipped x, x])))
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
  assertDCP (← `(fun x : ℝ => Real.exp (Matrix.vecMul ![twice x, x] !![(-1 : ℝ); 2] 0)))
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

-- Fixed scalars of unknown sign preserve registered affine and constant operands.
run_elab do
  for term in #[
      ← `(fun (a : ℝ) (x : ℝ) => a * twice x),
      ← `(fun (a : ℝ) (x : ℝ) => twice x * a),
      ← `(fun (a : ℝ) (x : ℝ) => a • twice x),
      ← `(fun (a : ℝ) (x : ℝ) => twice x • a),
      ← `(fun (a : ℝ) (x : ℝ) => twice x / a)] do
    for required in #[Curvature.affine, .convex, .concave] do
      assertDCP term required 1
  for term in #[
      ← `(fun (a : ℝ) (x : ℝ) => a * one x),
      ← `(fun (a : ℝ) (x : ℝ) => one x * a),
      ← `(fun (a : ℝ) (x : ℝ) => a • one x),
      ← `(fun (a : ℝ) (x : ℝ) => one x • a),
      ← `(fun (a : ℝ) (x : ℝ) => one x / a)] do
    assertDCP term .constant 1
  assertDCP (← `(fun (a : ℝ) (x : ℝ) => (a * twice x) ^ 2)) .convex 1
  assertDCP (← `(fun x : ℝ => twice x / 0)) .affine
  assertDCP (← `(fun x : ℝ => one x / 0)) .constant
  for term in #[
      ← `(fun (a : ℝ) (x : ℝ) => a * rise x),
      ← `(fun (a : ℝ) (x : ℝ) => rise x * a),
      ← `(fun (a : ℝ) (x : ℝ) => a • rise x),
      ← `(fun (a : ℝ) (x : ℝ) => rise x / a)] do
    assertRejected term .convex 1

-- Scaling preserves domain-relative affine certificates and actual operations.
run_elab do
  let expression ← MorewTest.Affine.elaborate (← `(fun (a : ℝ) (x : ℝ) => a * clipped x))
  lambdaBoundedTelescope expression 1 fun _ source => do
    let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
    let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
    check source { domain, convexity } .affine
  assertRejected (← `(fun (a : ℝ) (x : ℝ) =>
    letI : HMul ℝ ℝ ℝ := ⟨fun _ b => b ^ 2⟩
    a * twice x)) .affine 1
  assertRejected (← `(fun (a : ℝ) (x : ℝ) =>
    letI : HSMul ℝ ℝ ℝ := ⟨fun _ b => b ^ 2⟩
    a • twice x)) .affine 1
  assertRejected (← `(fun (a : ℝ) (x : ℝ) =>
    letI : HDiv ℝ ℝ ℝ := ⟨fun b _ => b ^ 2⟩
    twice x / a)) .affine 1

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
  assertDCP (← `(fun x : ℝ => mixed ![x ^ 2, -(x ^ 2), x])) .convex

run_elab do
  assertDCP (← `(fun x : ℝ => mixedCurried (x ^ 2) (-(x ^ 2)) x)) .convex

run_elab do
  assertRejected (← `(fun x : ℝ => mixed ![x ^ 2, -(x ^ 2), x ^ 2])) .convex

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
  assertDCP (← `(fun x : Fin 3 → ℝ => ‖(2 : ℝ) • x + 1‖)) .convex
    (selection? := some (.declaration ``vectorNormAtom))
  assertDCP (← `(fun x : Fin 3 → ℝ => ‖WithLp.toLp 2 (x + x)‖)) .convex
    (selection? := some (.declaration ``euclideanNormAtom))
  assertDCP (← `(fun x : Matrix (Fin 2) (Fin 2) ℝ => ‖x.transpose + x‖)) .convex
  assertRejected (← `(fun x : ℝ => ‖![x ^ 2, (0 : ℝ), 0]‖)) .convex
    (selection? := some (.declaration ``vectorNormAtom))
  assertDCP (← `(fun x : ℝ => ‖![twice x, -(twice x), (0 : ℝ)]‖)) .convex
  assertDCPOn (← `(fun x : ℝ => ‖![clipped x, -(clipped x), (0 : ℝ)]‖))
    (← `(Set.Ici (0 : ℝ))) (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))) .convex

-- Repeated and nested expressions fit the default work limit.
run_elab do
  let source ← withLocalDeclD `x (mkConst ``Real) fun x => do
    let mut term := x
    for _ in [:12] do term := mkApp (mkConst ``Real.exp) term
    let mut body := term
    for _ in [:7] do body ← mkAppM ``HAdd.hAdd #[body, term]
    mkLambdaFVars #[x] body
  check source (← univDomain source) .convex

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
    check source (← univDomain source) .convex

@[instance_reducible] private def exponentialNeg : Neg ℝ := ⟨Real.exp⟩

private def exponentialNegAtom : Atom Set.univ .convex (@Neg.neg ℝ exponentialNeg) where
  sound := convexOn_exp

private def cancellationAtom : Atom Set.univ .constant (fun x : ℝ => x - x) where
  sound := ⟨convex_univ, 0, fun x _ => sub_self x⟩

section

attribute [local morew_dcp] exponentialNegAtom cancellationAtom

-- A nonstandard negation can compose with a constant through its own typed registration.
run_elab do
  let source ← withLocalDeclD `x (mkConst ``Real) fun x => do
    let difference ← mkAppM ``HSub.hSub #[x, x]
    let body ← mkAppOptM ``Neg.neg
      #[some (mkConst ``Real), some (mkConst ``exponentialNeg), some difference]
    mkLambdaFVars #[x] body
  check source (← univDomain source) .affine

end

-- An affine child with no registered lower bound cannot supply strict positivity.
run_elab do
  assertRejected (← `(fun x : ℝ => Real.log (twice x))) .concave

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
  assertDCPOn (← `(fun x : ℝ => boundaryEntropy x)) domain convexity .concave
  assertDCPOn (← `(fun x : ℝ => Real.negMulLog x)) domain convexity .concave
  -- Explicit selection must reject the narrower domain, even though automatic selection succeeds.
  assertDCPOn (← `(fun x : ℝ => boundaryEntropy x)) domain convexity .concave false
    (some (.declaration ``boundaryEntropyPositive))
  assertDCPOn (← `(fun x : ℝ => boundaryEntropy x)) domain convexity .concave false
    (some (.certificate (mkConst ``boundaryEntropyPositive)))

end

end MorewTest.DCP.Custom
