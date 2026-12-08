/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import MorewTest.DCP.CheckSupport

/-! DCP expression analysis for scalar atoms, arithmetic, domains, and finite sums. -/

namespace MorewTest.DCP.Expressions

open Lean Lean.Meta Lean.Elab.Term
open MorewTest.DCP.Check

run_elab do
  assertDCP (← `(fun _ : ℝ => (3 : ℝ))) .constant
  assertDCP (← `(fun x : ℝ => 2 * x + 3)) .affine
  assertDCP (← `(fun x : ℝ => x ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => Real.exp x)) .convex
  assertDCP (← `(fun x : ℝ => |x|)) .convex
  assertDCP (← `(fun x : ℝ => x⁺)) .convex
  assertDCP (← `(fun x : ℝ => Real.exp (x ^ 2))) .convex
  assertDCP (← `(fun x : ℝ => (x ^ 2) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (-(x ^ 2)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => |x ^ 2|)) .convex
  assertDCP (← `(fun x : ℝ => max (x ^ 2) (Real.exp x))) .convex
  assertDCP (← `(fun x : ℝ => min (-(x ^ 2)) (-Real.exp x))) .concave
  assertDCP (← `(fun x : ℝ => (max (x ^ 2) (Real.exp x)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (max (Real.exp x) (x ^ 2)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (max x 0) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (min (-(x ^ 2)) (-Real.exp x)) ^ 2)) .convex
  assertRejected (← `(fun x : ℝ => (max x (-1)) ^ 2)) .convex

run_elab do
  assertDCP (← `(fun x : ℝ => -(x ^ 2))) .concave
  assertDCP (← `(fun x : ℝ => x ^ 2 + Real.exp x)) .convex
  assertDCP (← `(fun x : ℝ => x ^ 2 - (-Real.exp x))) .convex
  assertDCP (← `(fun x : ℝ => 2 * (x ^ 2))) .convex
  assertDCP (← `(fun x : ℝ => (x ^ 2) * 2)) .convex
  assertDCP (← `(fun x : ℝ => (-2) * (x ^ 2))) .concave
  assertDCP (← `(fun x : ℝ => ((2 : ℝ) • (x ^ 2)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => ((-2 : ℝ) • (x ^ 2)) ^ 2)) .convex
  assertDCP (← `(fun x : ℝ => (x ^ 2) / 2)) .convex
  assertDCP (← `(fun x : ℝ => (x ^ 2) / (-2))) .concave
  assertDCP (← `(fun x : ℝ => (x ^ 2) / 0)) .convex
  assertDCP (← `(fun (a : ℝ) (_ha : 0 ≤ a) (x : ℝ) => a * (x ^ 2))) .convex 2
  assertRejected (← `(fun (a : ℝ) (x : ℝ) => a * (x ^ 2))) .convex 1

-- Zero scaling can use either sign rule according to the operand's curvature.
run_elab do
  for term in #[
      ← `(fun x : ℝ => (0 : ℝ) * (x ^ 2)),
      ← `(fun x : ℝ => (x ^ 2) * (0 : ℝ)),
      ← `(fun x : ℝ => (0 : ℝ) • (x ^ 2)),
      ← `(fun x : ℝ => (x ^ 2) / (0 : ℝ))] do
    assertDCP term .concave
  for term in #[
      ← `(fun x : ℝ => (0 : ℝ) * (-(x ^ 2))),
      ← `(fun x : ℝ => (-(x ^ 2)) * (0 : ℝ)),
      ← `(fun x : ℝ => (0 : ℝ) • (-(x ^ 2))),
      ← `(fun x : ℝ => (-(x ^ 2)) / (0 : ℝ))] do
    assertDCP term .convex
  assertDCP (← `(fun (a : ℝ) (_ha : 0 ≤ a) (_ha' : a ≤ 0) (x : ℝ) =>
    a * (x ^ 2))) .concave 3
  assertRejected (← `(fun (a : ℝ) (_ha : 0 ≤ a) (x : ℝ) => a * (x ^ 2))) .concave 2

-- Unrelated local order instances do not alter canonical real arithmetic evidence.
run_elab do
  assertDCP (← `(fun [LE ℝ] [LT ℝ] [Preorder ℝ] (x : ℝ) => (2 : ℝ) * x ^ 2)) .convex 3
  let expression ← MorewTest.Affine.elaborate (← `(fun [LT ℝ] (x : ℝ) => Real.log (x + 2)))
  lambdaBoundedTelescope expression 1 fun _ source => do
    let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
    let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
    check source { domain, convexity } .concave

-- Canonical source operations and domains retain their order under unrelated instances.
run_elab do
  for term in #[
      ← `(fun x : ℝ => Real.exp (x ^ 2)),
      ← `(fun x : ℝ => (-(x ^ 2)) ^ 2),
      ← `(fun x : ℝ => max (x ^ 2) (Real.exp x)),
      ← `(fun x : ℝ => 2 * (x ^ 2) + (x ^ 2) / 2),
      ← `(fun x : ℝ => ∑ _i : Fin 2, x ^ 2)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    for order in #[← `(LE ℝ), ← `(LT ℝ), ← `(Preorder ℝ),
        ← `(PartialOrder ℝ), ← `(LinearOrder ℝ)] do
      let type ← MorewTest.Affine.elaborate order
      withLocalDecl `ambientOrder .instImplicit type fun _ => do
        check source domain .convex

-- Supplied canonical domains fix the algebra independently of unrelated local instances.
run_elab do
  for term in #[
      ← `(fun x : ℝ => Real.exp x),
      ← `(fun x : ℝ × ℝ => Real.exp (x.1 + x.2)),
      ← `(fun x : Fin 2 → ℝ => ∑ i, Real.exp (x i))] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    let expected ← mkAppM ``Morew.DCP.Derivation
      #[domain.domain, mkConst ``Morew.DCP.Curvature.convex, source]
    let .forallE _ input _ _ ← whnf (← inferType source)
      | throwError "expected a source function"
    let (group, module) ← Morew.Elab.Affine.Space.canonicalSpace input
    let verify := fun (unrelated : Array Expr) => do
      let before ← getMCtx
      let result ← Morew.Elab.DCP.derive source domain .convex
      assertExprMVarStateUnchanged before "DCP algebra selection"
      let certificate ← match result with
        | .ok certificate => pure certificate
        | .error error => throwError "canonical DCP source failed under unrelated algebra: {error.reason}"
      checkCompleteWithKernel certificate "DCP algebra selection returned incomplete evidence"
      unless ← isDefEq (← inferType certificate) expected do
        throwError "DCP algebra selection changed the supplied structure"
      for inst in unrelated do
        if certificate.containsFVar inst.fvarId! then
          throwError "DCP certification captured an unrelated algebraic instance"
    withLocalDecl `ambientGroup .instImplicit (← inferType group) fun ambientGroup => do
      verify #[ambientGroup]
      let monoid ← mkAppOptM ``AddCommGroup.toAddCommMonoid #[some input, some ambientGroup]
      let moduleType ← inferType module
      let ambientModuleType := mkAppN moduleType.getAppFn (moduleType.getAppArgs.set! 3 monoid)
      withLocalDecl `ambientModule .instImplicit ambientModuleType fun ambientModule =>
        verify #[ambientGroup, ambientModule]
    withLocalDecl `ambientModule .instImplicit (← inferType module) fun ambientModule =>
      verify #[ambientModule]

run_elab do
  assertDCP (← `(fun x : Fin 3 → ℝ => ∑ i, (x i) ^ 2)) .convex
  assertDCP (← `(fun x : Fin 0 → ℝ => ∑ i, (x i) ^ 2)) .convex
  assertDCP (← `(fun (n : ℕ) (x : Fin n → ℝ) => ∑ i, Real.exp (x i))) .convex 1
  assertDCP (← `(fun (s : Finset ℕ) (x : ℝ) => ∑ _i ∈ s, x ^ 2)) .convex 1

run_elab do
  assertDCPOn (← `(fun x : ℝ => Real.log x)) (← `(Set.Ioi (0 : ℝ)))
    (← `(convex_Ioi (𝕜 := ℝ) (0 : ℝ))) .concave
  assertDCPOn (← `(fun x : ℝ => Real.sqrt x)) (← `(Set.Ici (0 : ℝ)))
    (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))) .concave
  assertDCPOn (← `(fun x : ℝ => Real.sqrt (min x (2 * x)))) (← `(Set.Ici (0 : ℝ)))
    (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))) .concave
  assertDCPOn (← `(fun x : ℝ => Real.log (min x (2 * x)))) (← `(Set.Ioi (0 : ℝ)))
    (← `(convex_Ioi (𝕜 := ℝ) (0 : ℝ))) .concave
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => Real.sqrt (min x (-1))))
  let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
  MorewTest.DCP.Check.check source { domain, convexity } .concave false
  assertRejected (← `(fun x : ℝ => Real.log x)) .concave
  assertRejected (← `(fun x : ℝ => Real.sqrt x)) .concave
  assertRejected (← `(fun x : ℝ => Real.exp x)) .concave
  assertRejected (← `(fun x : ℝ => Real.sin x)) .convex
  assertRejected (← `(fun x : ℝ × ℝ => x.1 * x.2)) .convex
  assertRejected (← `(fun x : ℝ => (x ^ 2) / x)) .convex

-- Intersection membership retains the coordinate evidence of a product domain.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : Fin 2 → ℝ => Real.log (x 0)))
  let domain ← MorewTest.Affine.elaborate
    (← `(Set.pi Set.univ (fun _ : Fin 2 => Set.Ioi (0 : ℝ)) ∩ Set.univ))
  let convexity ← MorewTest.Affine.elaborate (← `(show Convex ℝ
      (Set.pi Set.univ (fun _ : Fin 2 => Set.Ioi (0 : ℝ)) ∩ Set.univ) from
    (convex_pi (fun _ _ => convex_Ioi (0 : ℝ))).inter convex_univ))
  check source { domain, convexity } .concave
  let domain ← MorewTest.Affine.elaborate
    (← `(Set.pi Set.univ (fun _ : Fin 2 => Set.Ici (0 : ℝ)) ∩ Set.univ))
  let convexity ← MorewTest.Affine.elaborate (← `(show Convex ℝ
      (Set.pi Set.univ (fun _ : Fin 2 => Set.Ici (0 : ℝ)) ∩ Set.univ) from
    (convex_pi (fun _ _ => convex_Ici (0 : ℝ))).inter convex_univ))
  check source { domain, convexity } .concave false

-- Typed operation instances are part of the source expression.
run_elab do
  assertRejected (← `(fun x : ℝ =>
    letI : HPow ℝ ℕ ℝ := ⟨fun _ _ => 0⟩
    x ^ (2 : ℕ))) .convex
  assertRejected (← `(fun x : ℝ =>
    letI : Max ℝ := ⟨fun a b => a - b⟩
    max (x ^ 2) (Real.exp x))) .convex
  assertRejected (← `(fun x : ℝ =>
    letI : HMul ℝ ℝ ℝ := ⟨fun a b => a - b⟩
    (2 : ℝ) * (x ^ 2))) .convex
  assertRejected (← `(fun x : ℝ =>
    letI : HSMul ℝ ℝ ℝ := ⟨fun a b => a - b⟩
    (2 : ℝ) • (x ^ 2))) .convex

noncomputable section

open Morew.DCP

private def abstractValue {X : Type*} (_ : X) : ℝ := 1

private def abstractAtom {X : Type*} [AddCommGroup X] [Module ℝ X] :
    Atom Set.univ .constant (abstractValue : X → ℝ) where
  sound := Curvature.Holds.const .constant convex_univ 1

-- Abstract decision spaces use their supplied algebra without affine-space recognition.
run_elab do
  let expression ← MorewTest.Affine.elaborate (←
    `(fun (X : Type) [AddCommGroup X] [Module ℝ X] => (abstractValue : X → ℝ)))
  lambdaBoundedTelescope expression 3 fun parameters source => do
    let domain ← univDomain source
    let expected ← mkAppM ``Morew.DCP.Derivation
      #[domain.domain, mkConst ``Morew.DCP.Curvature.constant, source]
    let verify := fun (unrelated : Array Expr) => do
      let before ← getMCtx
      let result ← Morew.Elab.DCP.derive source domain .constant
        (some { maxExpansionDepth := 0 }) (selection? := some (.declaration ``abstractAtom))
      assertExprMVarStateUnchanged before "DCP abstract algebra selection"
      let .ok certificate := result
        | throwError "DCP analysis lost the supplied abstract algebra"
      checkCompleteWithKernel certificate "DCP abstract algebra selection returned incomplete evidence"
      unless ← isDefEq (← inferType certificate) expected do
        throwError "DCP abstract algebra selection changed the supplied structure"
      for inst in unrelated do
        if certificate.containsFVar inst.fvarId! then
          throwError "DCP abstract certification captured an unrelated algebraic instance"
    verify #[]
    withLocalDecl `unrelatedModule .instImplicit (← inferType parameters[2]!) fun unrelated =>
      verify #[unrelated]
    withLocalDecl `unrelatedGroup .instImplicit (← inferType parameters[1]!) fun unrelatedGroup => do
      let monoid ← mkAppOptM ``AddCommGroup.toAddCommMonoid
        #[some parameters[0]!, some unrelatedGroup]
      let moduleType ← inferType parameters[2]!
      let unrelatedModuleType := mkAppN moduleType.getAppFn (moduleType.getAppArgs.set! 3 monoid)
      withLocalDecl `unrelatedModule .instImplicit unrelatedModuleType fun unrelatedModule =>
        verify #[unrelatedGroup, unrelatedModule]

-- An explicitly supplied nonstandard algebra is retained and cannot justify standard atoms.
run_elab do
  let constantSource ← MorewTest.Affine.elaborate (← `(fun _ : ℝ => (1 : ℝ)))
  let customSource ← MorewTest.Affine.elaborate (← `((abstractValue : ℝ → ℝ)))
  let exponentialSource ← MorewTest.Affine.elaborate (← `(fun x : ℝ => Real.exp x))
  let (group, module) ← Morew.Elab.Affine.Space.canonicalSpace (mkConst ``Real)
  let monoid ← mkAppOptM ``AddCommGroup.toAddCommMonoid #[some (mkConst ``Real), some group]
  withLocalDecl `actualModule .instImplicit (← inferType module) fun actualModule => do
    let domain ← mkAppOptM ``Set.univ #[some (mkConst ``Real)]
    let convexity ← mkAppOptM ``convex_univ #[some (mkConst ``Real), some (mkConst ``Real),
      none, none, some monoid, some (← mkProjection actualModule `toSMul)]
    let domain : Morew.Elab.DCP.DomainContext := { domain, convexity }
    let verify := fun (unrelated : Array Expr) => do
      for source in #[constantSource, customSource] do
        let expected ← mkAppOptM ``Morew.DCP.Derivation #[some (mkConst ``Real), some group,
          some actualModule, some domain.domain, some (mkConst ``Morew.DCP.Curvature.constant),
          some source]
        let before ← getMCtx
        let selection? := if source == customSource then some (.declaration ``abstractAtom) else none
        let result ← Morew.Elab.DCP.derive source domain .constant
          (some { maxExpansionDepth := 0 }) (selection? := selection?)
        assertExprMVarStateUnchanged before "DCP nonstandard algebra selection"
        let .ok certificate := result
          | throwError "DCP analysis lost the supplied nonstandard algebra"
        checkCompleteWithKernel certificate "DCP nonstandard algebra selection returned incomplete evidence"
        unless ← isDefEq (← inferType certificate) expected do
          throwError "DCP nonstandard algebra selection changed the supplied structure"
        for inst in unrelated do
          if certificate.containsFVar inst.fvarId! then
            throwError "DCP nonstandard certification captured an unrelated algebraic instance"
      check exponentialSource domain .convex false
    verify #[]
    withLocalDecl `unrelatedModule .instImplicit (← inferType module) fun unrelated =>
      verify #[unrelated]

-- Domain preparation rejects mismatched sets, input types, and scalar actions.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun _ : ℝ => (1 : ℝ)))
  let domain ← MorewTest.Affine.elaborate (← `(Set.Ici (0 : ℝ)))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_Ici (𝕜 := ℝ) (1 : ℝ)))
  check source { domain, convexity } .constant false
  let productSource ← MorewTest.Affine.elaborate (← `(fun _ : ℝ × ℝ => (1 : ℝ)))
  check source (← univDomain productSource) .constant false
  let domain ← univDomain source
  let (group, _) ← Morew.Elab.Affine.Space.canonicalSpace (mkConst ``Real)
  let monoid ← mkAppOptM ``AddCommGroup.toAddCommMonoid #[some (mkConst ``Real), some group]
  let actionType ← mkAppM ``SMul #[mkConst ``Real, mkConst ``Real]
  withLocalDecl `unrelatedAction .instImplicit actionType fun action => do
    let convexity ← mkAppOptM ``convex_univ #[some (mkConst ``Real), some (mkConst ``Real),
      none, none, some monoid, some action]
    check source { domain with convexity } .constant false

private def rangeRise (x : ℝ) : ℝ := Real.exp x

@[morew_dcp] private def zRangeRise : Atom Set.univ .convex rangeRise where
  sound := convexOn_exp
  ranges := [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]

private def aRangeRise : Atom Set.univ .convex rangeRise where
  sound := convexOn_exp

-- Range metadata works before and after an earlier-sorting curvature atom is registered.
run_elab do
  let source ← MorewTest.Affine.elaborate (← `(fun x : ℝ => (rangeRise x) ^ 2))
  let domain ← univDomain source
  check source domain .convex
  check source domain .convex true (some { maxExpansionDepth := 0 })

attribute [morew_dcp] aRangeRise

run_elab do
  for term in #[
      ← `(fun x : ℝ => (rangeRise x) ^ 2),
      ← `(fun x : ℝ => (2 * rangeRise x + rangeRise (-x)) ^ 2),
      ← `(fun x : Fin 2 → ℝ => (∑ i, rangeRise (x i)) ^ 2)] do
    let source ← MorewTest.Affine.elaborate term
    let domain ← univDomain source
    check source domain .convex
    check source domain .convex true (some { maxExpansionDepth := 0 })

private def guardedRise (_a x : ℝ) : ℝ := Real.exp x

@[morew_dcp] private def aGuardedRise (a : ℝ) :
    Atom Set.univ .convex (guardedRise a) where
  sound := convexOn_exp

@[morew_dcp] private def zGuardedRise (a : ℝ) (_ha : 0 < a) :
    Atom (Set.Iic 0) .convex (guardedRise a) where
  sound := convexOn_exp.subset (fun _ _ => Set.mem_univ _) (convex_Iic (0 : ℝ))
  ranges := [{
    target := Set.Ioc 0 1 ∩ Set.univ
    sound := fun x hx => ⟨⟨Real.exp_pos x, Real.exp_le_one_iff.mpr hx⟩, Set.mem_univ _⟩ }]

-- Range facts retain interval bounds and conjunctions, and require every premise.
run_elab do
  let domain ← MorewTest.Affine.elaborate (← `(Set.Iic (0 : ℝ)))
  let convexity ← MorewTest.Affine.elaborate (← `(convex_Iic (𝕜 := ℝ) (0 : ℝ)))
  for (term, parameterCount, success) in #[
      (← `(fun (a : ℝ) (_ha : 0 < a) (x : ℝ) => (guardedRise a x) ^ 2), 2, true),
      (← `(fun (a : ℝ) (x : ℝ) => (guardedRise a x) ^ 2), 1, false)] do
    let expression ← MorewTest.Affine.elaborate term
    lambdaBoundedTelescope expression parameterCount fun _ source => do
      check source { domain, convexity } .convex success (some { maxExpansionDepth := 0 })
      check source (← univDomain source) .convex false (some { maxExpansionDepth := 0 })

end

end MorewTest.DCP.Expressions
