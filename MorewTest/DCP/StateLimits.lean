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
private noncomputable def nestedHelper (x : ℝ) : ℝ := squareHelper x
private noncomputable def repeatedHelper (x : ℝ) : ℝ := squareHelper x + squareHelper x
private noncomputable def duplicate (x : ℝ) : ℝ := x + x + x + x
@[irreducible] private noncomputable def sealedHelper (x : ℝ) : ℝ := x ^ 2
private opaque opaqueHelper (x : ℝ) : ℝ := x ^ 2
private noncomputable def affineHelper (x : ℝ) : ℝ := x + x
private noncomputable def nestedAffineHelper (x : ℝ) : ℝ := affineHelper x

private noncomputable def finiteHelper {ι : Type} (e : Fin 2 ≃ ι) (x : ι → ℝ) : ℝ :=
  letI := Fintype.ofEquiv (Fin 2) e
  ∑ i, (x i) ^ 2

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

run_elab do
  let source ← MorewTest.Affine.elaborate
    (← `(fun x : ℝ => duplicate (x ^ 2 + x ^ 2 + x ^ 2 + x ^ 2)))
  let domain ← univDomain source
  check source domain .convex false (some { maxExpansionNodes := 100 })
  check source domain .convex true (some { maxExpansionNodes := 10000 })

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

private theorem nonnegative {a : ℝ} (h : 0 ≤ a ∨ False) : 0 ≤ a :=
  h.elim id False.elim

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

end MorewTest.DCP.StateLimits
