/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Elab.DCP.Constraint
import MorewTest.DCP.CheckSupport

/-! Exact constraint derivations, finite scopes, and work limits. -/

namespace MorewTest.DCP.Constraints

open Morew Morew.DCP
open Lean Lean.Meta Lean.Elab.Term
open Morew.Elab.DCP
open MorewTest
open MorewTest.DCP.Check (univDomain)

private meta def check (predicate : Expr) (domain : DomainContext)
    (success : Bool := true) (config? : Option Elab.DCP.Config := none) : MetaM Unit := do
  let before ← getMCtx
  let result ← deriveConstraint predicate domain config?
  assertExprMVarStateUnchanged before "DCP constraint analysis"
  match result with
  | .error error =>
    if success then throwError "expected DCP constraint certificate for {predicate}\n{error.reason}"
    if (← error.reason.toString).isEmpty then throwError "constraint rejection has no explanation"
  | .ok certificate =>
    unless success do throwError "unsupported DCP constraint was certified: {predicate}"
    checkCompleteWithKernel certificate "incomplete DCP constraint certificate"
    let expected ← mkAppM ``ConstraintDerivation #[domain.domain, predicate]
    unless ← isDefEq (← inferType certificate) expected do
      throwError "constraint certification changed the original predicate or evaluation domain"

private meta def assertConstraint (term : TSyntax `term) (parameters : Nat := 0)
    (success : Bool := true) : TermElabM Unit := do
  let expression ← Affine.elaborate term
  lambdaBoundedTelescope expression parameters fun _ predicate => do
    check predicate (← univDomain predicate) success

private meta def assertOn (term domain convexity : TSyntax `term)
    (success : Bool := true) : TermElabM Unit := do
  check (← Affine.elaborate term)
    { domain := ← Affine.elaborate domain, convexity := ← Affine.elaborate convexity } success

private def Proposition := Prop

private noncomputable abbrev axes (x : ℝ) := (x + 1, Real.exp x)

-- General analysis and independent admission agree on the projected affine operand.
run_elab do
  let predicate ← Affine.elaborate (← `(fun x : ℝ => (axes x).1 ≤ 3))
  let domain ← univDomain predicate
  check predicate domain
  let session ← AnalysisContext.create
  let .ok proof ← session.deriveConstraint predicate domain (affineOnly := true)
    | throwError "could not admit a projected affine guard"
  checkCompleteWithKernel proof "incomplete affine guard certificate"
  assertConstraint (← `(fun x : ℝ => (axes x + axes x).1 ≤ 3))
  assertConstraint (← `(fun x : ℝ => 3 ≤ (axes x).2)) 0 false
  assertConstraint (← `(fun x : ℝ =>
    letI : HAdd (ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) := ⟨fun a b => (a.1 - b.1, a.2)⟩
    (axes x + axes x).1 ≤ 3)) 0 false

run_elab do
  assertConstraint (← `(let predicate : ℝ → Proposition := fun x => x ≤ 1; predicate))
  for term in #[
      ← `(fun _ : ℝ => True),
      ← `(fun x : ℝ => x ^ 2 ≤ 1),
      ← `(fun x : ℝ => 1 ≥ x ^ 2),
      ← `(fun x : ℝ => Real.exp x < 2),
      ← `(fun x : ℝ => 2 > Real.exp x),
      ← `(fun x : ℝ => x + x = 2 * x),
      ← `(fun x : ℝ => x ∈ Set.Ici (0 : ℝ)),
      ← `(fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1),
      ← `(fun x : ℝ => x ∈ Set.Ioo (0 : ℝ) 1),
      ← `(fun x : ℝ => Real.exp x ∈ Set.Iic (2 : ℝ)),
      ← `(fun x : ℝ => True ∧ (x ^ 2 ≤ 4 ∧ -1 < x))] do
    assertConstraint term
  for term in #[
      ← `(fun x : ℝ => 1 ≤ x ^ 2),
      ← `(fun x : ℝ => x ^ 2 = 1),
      ← `(fun x : ℝ => x ≠ 0),
      ← `(fun x : ℝ => x ≤ 0 ∨ 1 ≤ x)] do
    assertConstraint term 0 false

run_elab do
  assertOn (← `(fun x : ℝ => 0 ≤ Real.log x))
    (← `(Set.Ioi (0 : ℝ))) (← `(convex_Ioi (𝕜 := ℝ) (0 : ℝ)))
  assertOn (← `(fun x : ℝ => 0 ≤ Real.sqrt x))
    (← `(Set.Ici (0 : ℝ))) (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ)))
  assertConstraint (← `(fun x : ℝ => 0 ≤ Real.log x)) 0 false
  assertOn (← `(fun x : ℝ => Real.log x ≤ 2))
    (← `(Set.Ioi (0 : ℝ))) (← `(convex_Ioi (𝕜 := ℝ) (0 : ℝ))) false

-- Quantified families remain symbolic, including empty and nested finite scopes.
run_elab do
  assertConstraint (← `(fun (n : Nat) (x : Fin n → ℝ) =>
    ∀ i, 0 ≤ x i ∧ x i < 1)) 1
  assertConstraint (← `(fun (n m : Nat) (x : Fin n → Fin m → ℝ) =>
    ∀ i j, x i j + x i j = 2 * x i j)) 2
  assertConstraint (← `(fun (ι : Type) [Fintype ι] (x : ι → ℝ) => ∀ i, x i ≤ 1)) 2
  assertConstraint (← `(fun (ι : Type) [Finite ι] (x : ι → ℝ) => ∀ i, x i ≤ 1)) 2
  assertConstraint (← `(fun (s : Finset ℕ) (a : ℕ → ℝ) (x : ℝ) =>
    ∀ i ∈ s, a i * x ≤ 1)) 2
  assertConstraint (← `(fun (s : Finset ℕ) (x : ℝ) =>
    ∀ i : ℕ, let support := s; i ∈ support → x ≤ 1)) 1
  assertConstraint (← `(fun (s : Finset ℕ) (x : ℝ) =>
    ∀ i : ℕ, (let support := s; i ∈ support) → x ≤ 1)) 1
  assertConstraint (← `(fun x : Fin 0 → ℝ => ∀ i, x i < 0))
  assertConstraint (← `(fun x : ℝ => ∀ i : Fin 0, Real.log x ≤ (i : ℕ)))
  assertConstraint (← `(fun x : ℝ => ∀ i ∈ (∅ : Finset ℕ), Real.log x ≤ (i : ℝ)))
  assertConstraint (← `(fun x : ℝ =>
    ∀ i ∈ (Finset.univ : Finset (Fin 0)), Real.log x ≤ (i : ℕ)))
  assertConstraint (← `(fun x : Fin 10000 → ℝ =>
    ∀ i ∈ (Finset.univ : Finset (Fin 10000)), 0 ≤ x i))
  for term in #[
      ← `(fun (n : Nat) (x : Fin n → ℝ) => x ≤ fun _ => 1),
      ← `(fun (n : Nat) (x : Fin n → ℝ) => x ≥ fun _ => 0),
      ← `(fun (n : Nat) (x : Fin n → ℝ) => x = fun _ => 1)] do
    assertConstraint term 1
  assertConstraint (← `(fun (n m : Nat) (x : Fin n → Fin m → ℝ) =>
    x ∈ Set.Icc (fun _ _ => 0) (fun _ _ => 1))) 2
  assertConstraint (← `(fun (n : Nat) (x : Fin n → ℝ) => x < fun _ => 1)) 1 false
  assertConstraint (← `(fun x : ℝ => ∀ i : ℕ, x ≤ (i : ℝ))) 0 false

private def hiddenBound (x : ℝ) : Prop := x ≤ 1

private meta def checkGuards (source : Expr) (expected : Array Expr) : MetaM Unit := do
  let before ← getMCtx
  let result ← (← AnalysisContext.create).decomposeConstraint source
  assertExprMVarStateUnchanged before "DCP guard decomposition"
  let .ok guards := result | do
    let .error error := result | unreachable!
    throwError "expected exact constraint guards: {error.reason}"
  checkCompleteWithKernel guards.equivalence "incomplete guard equivalence"
  unless guards.predicates.size == expected.size do throwError "guard count changed"
  for (actual, expected) in guards.predicates.zip expected do
    unless ← isDefEq actual expected do throwError "guard predicate or order changed"
  let .forallE _ input _ _ ← whnf (← inferType source)
    | throwError "expected a source predicate"
  withLocalDeclD `point input fun point => do
    let target ← mkForallFVars #[point] (mkApp2 (mkConst ``Iff) (mkApp source point)
      (mkAndN (expected.toList.map (mkApp · point))))
    unless ← isDefEq (← inferType guards.equivalence) target do
      throwError "guard equivalence changed the original predicate or its ordered conjunction"

run_elab do
  let source ← Affine.elaborate (← `(fun x : Fin 2 → ℝ =>
    ∀ i, 0 ≤ Real.log (x i) ∧ 1 ≤ x i))
  checkGuards source #[
    ← Affine.elaborate (← `(fun x : Fin 2 → ℝ => ∀ i, 0 ≤ Real.log (x i))),
    ← Affine.elaborate (← `(fun x : Fin 2 → ℝ => ∀ i, 1 ≤ x i))]
  let sources ← #[
    ← `(fun (s : Finset ℕ) (x : ℝ) =>
      let support := s; ∀ i ∈ support, (i : ℝ) ≤ x ∧ 0 ≤ Real.log x),
    ← `(fun (s : Finset ℕ) (x : ℝ) => ∀ i ∈ s, (i : ℝ) ≤ x),
    ← `(fun (s : Finset ℕ) (x : ℝ) => ∀ _i ∈ s, 0 ≤ Real.log x)].mapM Affine.elaborate
  lambdaBoundedTelescope sources[0]! 1 fun bindings source => do
    checkGuards source ((sources.extract 1 sources.size).map (mkAppN · bindings))
  let interval ← Affine.elaborate (← `(fun x : ℝ => (0 : ℝ) ∈ Set.Icc (1 - x) (Real.log x)))
  checkGuards interval #[
    ← Affine.elaborate (← `(fun x : ℝ => 1 - x ≤ 0)),
    ← Affine.elaborate (← `(fun x : ℝ => 0 ≤ Real.log x))]
  let pointwise ← Affine.elaborate (← `(fun x : Fin 2 → ℝ => x = fun _ => 1))
  checkGuards pointwise #[← Affine.elaborate (← `(fun x : Fin 2 → ℝ => ∀ i, x i = 1))]
  let customMembership ← Affine.elaborate (← `(fun x : ℝ =>
    @Membership.mem ℝ (Set ℝ) ⟨fun _ _ => True⟩ (Set.Ici 0) x))
  checkGuards customMembership #[customMembership]

run_elab do
  let source ← Affine.elaborate (← `(fun x : ℝ => x))
  let fullDomain ← univDomain source
  let left ← Affine.elaborate (← `(Set.ofPred fun _ : ℝ =>
    let _finite := (inferInstance : Finite (Fin 2)); True))
  let right ← Affine.elaborate (← `(Set.ofPred fun _ : ℝ =>
    let _finite := (inferInstance : Finite (Fin 3)); True))
  let original : DomainContext := ⟨left, fullDomain.convexity⟩
  let inventory ← DomainFiniteInventory.create
  let combined ← inventory.intersect original.domain right
  let scanned ← Elab.Expr.sourceFiniteInstancesSyntax combined
  unless !scanned.isEmpty && (← inventory.finiteInstances combined) == scanned do
    throwError "incremental domain inventory changed finite evidence or its order"
  let rightEvidence ← Elab.Expr.sourceFiniteInstancesSyntax right
  let pending ← mkFreshExprMVar (← inferType right)
  unless (← inventory.finiteInstances pending).isEmpty do
    throwError "an unresolved domain supplied finite evidence"
  pending.mvarId!.assign right
  unless rightEvidence != scanned && (← inventory.finiteInstances pending) == rightEvidence do
    throwError "instantiating the domain retained stale finite evidence"
  let pendingType ← mkFreshExprMVar (mkSort .zero)
  withLocalDeclD `evidence pendingType fun evidence => do
    unless (← inventory.finiteInstances evidence).isEmpty do
      throwError "a local with an unresolved type supplied finite evidence"
    let saved ← saveState
    pendingType.mvarId!.assign (← mkAppM ``Finite #[← mkAppM ``Fin #[mkNatLit 5]])
    withLCtx' (← instantiateLCtxMVars (← getLCtx)) do
      unless (← inventory.finiteInstances evidence) == #[evidence] do
        throwError "a resolved local finite proof was not recognized"
    saved.restore
    unless (← inventory.finiteInstances evidence).isEmpty do
      throwError "the inventory retained finite evidence from a rolled-back local type"

-- Relation and finite-support instances are checked before definitional reduction.
run_elab do
  for term in #[
      ← `(fun x : ℝ => hiddenBound x),
      ← `(fun x : ℝ => letI : LE ℝ := ⟨fun _ _ => True⟩; x ≤ 1),
      ← `(fun x : ℝ => letI : LT ℝ := ⟨fun _ _ => True⟩; x < 1),
      ← `(fun x : ℝ =>
        @Membership.mem ℝ (Set ℝ) ⟨fun _ _ => True⟩ (Set.Ici 0) x),
      ← `(fun x : Fin 2 → ℝ =>
        letI : LE (Fin 2 → ℝ) := ⟨fun _ _ => True⟩
        x ≤ fun _ => 1)] do
    assertConstraint term 0 false
  assertConstraint (← `(fun (s : Finset ℕ) (x : ℝ) =>
    ∀ i, @Membership.mem ℕ (Finset ℕ) ⟨fun _ _ => True⟩ s i → x ≤ (i : ℝ))) 1 false
  assertConstraint (← `(fun (s : ℝ → Finset ℕ) (x : ℝ) =>
    ∀ i ∈ s x, x ≤ (i : ℝ))) 1 false

-- A zero work budget cannot certify even a scalar bound.
run_elab do
  let predicate ← Affine.elaborate (← `(fun x : ℝ => x ≤ 1))
  check predicate (← univDomain predicate) false (some { maxWork := 0 })

run_elab do
  let unknown ← mkFreshExprMVar (mkConst ``Real)
  let predicate ← withLocalDeclD `x (mkConst ``Real) fun x => do
    mkLambdaFVars #[x] (← mkAppM ``LE.le #[x, unknown])
  check predicate (← univDomain predicate) false
  unless !(← unknown.mvarId!.isAssigned) do
    throwError "constraint analysis assigned an unresolved source value"

end MorewTest.DCP.Constraints
