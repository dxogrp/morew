/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lean.Meta.Basic

/-! Scope temporary instances and isolate caller metavariables while retaining
successful certificates' auxiliary declarations. -/

public section

namespace Morew.Elab.State

open Lean Lean.Meta

/-- Install instances in order, then substitute their values into the result.
Instantiate assigned metavariables before leaving the temporary local context. -/
def withInstances {m : Type → Type} [Monad m] [MonadControlT MetaM m]
    [MonadLiftT MetaM m] (name : Name) (instances : List Expr) (action : m Expr) :
    m Expr := do
  match instances with
  | [] => do
      let result ← action
      liftM (m := MetaM) <| instantiateMVars result
  | inst :: rest =>
      mapLetDeclZeta name (← inferType inst) inst fun _ =>
        withInstances name rest action

/-- Install instances once for a pair of expressions and close both over the same values. -/
def withInstancesPair (name : Name) (instances : List Expr)
    (action : MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
  match instances with
  | [] =>
      let (value, proof) ← action
      return (← instantiateMVars value, ← instantiateMVars proof)
  | inst :: rest =>
      withLetDecl name (← inferType inst) inst fun binding => do
        let (value, proof) ← withInstancesPair name rest action
        return (← value.replaceFVarsM #[binding] #[inst],
          ← proof.replaceFVarsM #[binding] #[inst])

/-- Run recognition with fixed caller metavariables and retain declarations only on success.
Keep name generators advanced to avoid collisions. Instantiate assigned metavariables
in temporary local types for kernel checking. Restore failed environments through
`setEnv` to clear core and meta caches. -/
def withIsolatedMVars {ε α : Type} (action : MetaM (Except ε α)) :
    MetaM (Except ε α) := do
  let saved ← saveState
  let result ← try
    let context ← instantiateLCtxMVars (← getLCtx)
    withLCtx' context <| withNewMCtxDepth action
  catch error =>
    saved.restore
    setEnv saved.core.env
    throw error
  let environment ← match result with
    | .ok _ => getEnv
    | .error _ => pure saved.core.env
  saved.restore
  setEnv environment
  return result

end Morew.Elab.State
