/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.Evidence

/-! Fixed inputs and resource accounting for domain evidence. -/

public meta section

namespace Morew.Elab.DCP.Evidence

open Lean Lean.Meta

/-- Why a bounded evidence search ended without a proof. -/
inductive Failure where
  /-- No applicable proof was found. -/
  | unavailable
  /-- The available step allowance prevented a branch from completing. -/
  | steps
  /-- An obligation or Lean recursion depth limit was reached. -/
  | depth
  deriving Inhabited, BEq

namespace Search

/-- Proven obligations and resource failures within a single search. -/
structure SearchState where
  /-- Exact proofs available at the current binder depth. -/
  proven : ExprMap Expr := {}
  /-- Unavailable obligations under the current hypotheses. -/
  unavailable : ExprSet := {}
  /-- A cycle makes a failure depend on the active path. -/
  cycles : Nat := 0
  /-- A step request was refused during this search. -/
  exhausted : Bool := false
  /-- A finite split would exceed the available work. Other rules may still succeed. -/
  splitSkipped : Bool := false
  /-- A nested obligation reached the depth limit. -/
  depthLimited : Bool := false

/-- Close a proof over its scope before retaining it for specialization. -/
structure ScopedTemplate where
  /-- The proof closed over its scoped arguments. -/
  proof : Expr
  /-- The number of leading arguments to open for specialization. -/
  arity : Nat
  deriving Inhabited

/-- Discovery keys for a comparison or a conjunction of guards. -/
structure Operands where
  /-- Complete terms that connect comparisons. -/
  terms : Array Expr := #[]
  /-- Heads of terms depending on quantified indices. -/
  families : Array Expr := #[]
  /-- All varying terms use the same tuple of coordinates. -/
  sameIndices : Bool := false
  deriving Inhabited

/-- Shared selection of local proofs and projections from the evaluation domain. -/
structure OperandIndex (α : Type) where
  /-- Rows in their original order, with their proof or projection information. -/
  rows : Array (Operands × α) := #[]
  /-- Comparisons by fixed term. -/
  occurrences : ExprMap (Array Nat) := {}
  /-- Quantified comparisons by the head of a varying term. -/
  families : ExprMap (Array Nat) := {}

/-- Indexed propositions in one scope. Templates have only coordinate and support binders. -/
structure Facts where
  /-- Ground facts keyed by their exact proposition. -/
  exact : ExprMap Expr := {}
  /-- Closed families grouped by the head of the conclusion. -/
  templates : Std.HashMap Name (Array ScopedTemplate) := {}
  /-- Ground and quantified comparisons, indexed together before specialization. -/
  comparisons : OperandIndex ScopedTemplate := {}
  /-- Available finite support memberships. -/
  memberships : Array Expr := #[]

/-- An index for one left-associated intersection. Positions describe projections,
so no proof or local hypothesis has to survive a change of search scope. -/
structure DomainFacts where
  /-- The exact domain for which these projections are valid. -/
  domain : Expr
  /-- A pre-existing domain outside the chain of admitted guards. -/
  hasBase : Bool := false
  /-- Guard projections, with the abstracted comparison for a single scalar bound. -/
  guards : OperandIndex (Option Expr) := {}
  /-- Predicate to guard position and projections within a joint guard. -/
  positions : ExprMap (Nat × Array Nat) := {}
  /-- Membership families indexed by the target set or its fixed head. -/
  bySet : ExprMap (Array Nat) := {}
  /-- Matrix guards, including positive margins. -/
  matrices : Array Nat := #[]

/-- The source and domain of a checked range remain in its proof type.
Leading binders are closed by the enclosing sum or coordinate family. -/
structure Range where
  /-- A range inclusion or independent membership, closed over all enclosing indices. -/
  proof : Expr
  /-- Number of leading index or membership binders. -/
  arity : Nat := 0
  /-- Membership proved from parameters alone, without a decision point. -/
  independent : Bool := false

/-- Domain and hypotheses are fixed throughout an evaluation. Only a binder
can introduce another local fact. -/
structure Context where
  /-- Additional hypotheses admitted by the caller. -/
  facts : Array Expr := #[]
  /-- Reserve one unit of work. -/
  charge : MetaM Bool := pure true
  /-- Available work before finite decomposition. -/
  remaining? : Option (MetaM Nat) := none
  /-- Try the remaining symbolic range proofs before enumerating finite coordinates. -/
  deferSplits : Bool := false
  /-- Range inclusions from the current children. -/
  ranges : Array Range := #[]
  /-- Decision point and evaluation domain of the current obligation. -/
  evaluation? : Option (Expr × Expr) := none
  /-- Projections for the fixed evaluation domain. -/
  domainFacts? : Option DomainFacts := none
  /-- Proof that the evaluation point belongs to the domain. -/
  membership? : Option Expr := none
  /-- Facts collected before entering the current rule. -/
  index : Facts := {}
  /-- Active obligations used for cycle detection. -/
  active : ExprSet := {}

/-- Evidence search with a scoped context and resource-failure state. -/
abbrev SearchM := ReaderT Context (StateRefT SearchState MetaM)

/-- Check that an expression uses the expected operation and instances. -/
def canonical (source expected : Expr) (operands : Nat) : MetaM Bool := do
  return (← Expr.operationPrefixMismatch? source expected operands).isNone

/-- Charge one step and record a refusal from the caller. -/
def spend : SearchM Bool := do
  if ← (← read).charge then return true
  modify fun state => { state with exhausted := true }
  return false

/-- Check the nested-obligation limit and record a refusal. -/
def withinDepth (depth : Nat) : SearchM Bool := do
  if depth < 64 then return true
  modify fun state => { state with depthLimited := true }
  return false

/-- Restore failed unification and auxiliary declarations without restoring the search budget. -/
def attemptProof (goal? : Option Expr) (action : SearchM (Option Expr)) :
    SearchM (Option Expr) := do
  let saved ← (saveState : MetaM SavedState)
  let proven := (← get).proven
  -- A proof obtained during a failed attempt may use auxiliary declarations
  -- that disappear when its environment is restored.
  let restore : SearchM Unit := do
    saved.restore
    setEnv saved.core.env
    modify fun state => { state with proven }
  let result ← try
    let some proof ← action | pure none
    let proof ← instantiateMVars proof
    if ← Morew.Elab.Evidence.complete proof then
      let type ← inferType proof
      let valid ← match goal? with
        | some goal => isDefEq type goal
        | none => isProp type
      pure (if valid then some proof else none)
    else pure none
  catch exception =>
    if exception.isInterrupt || exception.isMaxRecDepth || exception.isMaxHeartbeat then
      restore
      throw exception
    pure none
  if result.isNone then restore
  return result

/-- Attempt a proof of the exact goal, restoring failed metavariable and environment changes. -/
def attempt (goal : Expr) (action : SearchM (Option Expr)) : SearchM (Option Expr) :=
  attemptProof (some goal) action

/-- An opened proof template with its arguments awaiting specialization. -/
structure ScopedFact where
  /-- The proof after applying its scoped arguments. -/
  proof : Expr
  /-- Arguments that must be completely instantiated before accepting the proof. -/
  pending : Array Expr := #[]

/-- Extend a scoped fact with a bound argument. -/
def ScopedFact.apply (fact : ScopedFact) (argument : Expr) : ScopedFact :=
  { proof := mkApp fact.proof argument, pending := fact.pending.push argument }

end Search
end Morew.Elab.DCP.Evidence
