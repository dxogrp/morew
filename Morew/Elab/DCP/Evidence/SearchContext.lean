/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.Evidence

/-! Scoped search context, proof-attempt rollback, and resource accounting for DCP evidence. -/

public meta section

namespace Morew.Elab.DCP.Evidence

open Lean Lean.Meta

/-- Additional proof rules using the current search. `prove` discharges premises;
`useFact` specializes a complete fact to the requested goal. -/
abbrev RuleProvider := (goal : Expr) → (prove : Expr → MetaM (Option Expr)) →
  (useFact : Expr → MetaM (Option Expr)) → MetaM (Option Expr)

/-- Supply proved ranges of expressions occurring in the requested sources.
Premises use the current search. To combine comparisons across calls to `useFact`,
their proofs must use only the caller's local variables and declarations. -/
abbrev RangeProvider := (sources : Array Expr) → (prove : Expr → MetaM (Option Expr)) →
  (useFact : Expr → MetaM (Option Expr)) → MetaM (Option Expr)

/-- Select arguments for each checked function and source domain before opening
its ranges. The same arguments specialize the domain and certificates in the
caller's scope, where they remain usable after the callback returns. -/
abbrev CheckedRanges := (proceed : MetaM Bool) →
  (specialize : Expr → Expr → MetaM (Array (Array Expr))) →
  (useFact : Array (Array Expr) → Expr → MetaM (Option Expr)) → MetaM (Option Expr)

/-- Why a bounded evidence search ended without a proof. A limit records that
some branch reached it; successful alternatives still take precedence. -/
inductive Failure where
  /-- No applicable proof was found. -/
  | unavailable
  /-- The available step allowance prevented a branch from completing. -/
  | steps
  /-- An obligation or Lean recursion depth limit was reached. -/
  | depth
  /-- The evidence search reached its internal heartbeat limit. -/
  | heartbeats
  deriving Inhabited, BEq

namespace Search

/-- Resource failures observed by the current search. -/
structure SearchState where
  /-- A step request was refused during this search. -/
  exhausted : Bool := false
  /-- A nested obligation reached the depth limit. -/
  depthLimited : Bool := false

/-- The comparison searches permitted while proving a premise. -/
inductive ComparisonSearch where
  | disabled | direct | full
  deriving BEq

/-- Close a proof over its scope before retaining it for specialization. -/
structure ScopedTemplate where
  /-- The proof closed over its scoped arguments. -/
  proof : Expr
  /-- The number of leading arguments to open for specialization. -/
  arity : Nat

/-- The proposition head used to index scoped exact proofs. -/
inductive ScopedProofHead where
  | const (name : Name)
  | fvar (id : FVarId)
  deriving BEq, Hashable

/-- Exact proofs and scoped templates indexed within one local context. -/
structure ExactProofs where
  /-- Complete proofs indexed by their exact proposition. -/
  byType : ExprMap Expr := {}
  /-- Scoped templates indexed by their proposition head. -/
  byHead : Std.HashMap ScopedProofHead (Array ScopedTemplate) := {}

/-- Use canonical keys for connectivity and keep typed terms for specialization. -/
structure ComparisonTerm where
  /-- The typed term retained for matching. -/
  expr : Expr
  /-- Its canonical key for comparison connectivity. -/
  key : Expr

/-- A comparison index valid for a particular reduction view. -/
structure ComparisonGraph where
  /-- Reduction configuration and export visibility of the cached index. -/
  view? : Option (UInt64 × Bool) := none
  /-- Typed terms for each comparison, in proof order. -/
  terms : Array (Array ComparisonTerm) := #[]
  /-- Comparison positions containing each canonical term key. -/
  occurrences : ExprMap (Array Nat) := {}

/-- Bounds by direction and endpoint. Local entries are proofs, while
admitted guards store positions relative to a particular domain. -/
abbrev BoundIndex (α : Type) := Std.HashMap (Bool × Expr) (Array α)

/-- These complete proofs and templates belong to this goal's local scope. -/
structure LinearFacts where
  /-- Complete comparison proofs in insertion order. -/
  proofs : Array Expr := #[]
  /-- Comparison proofs indexed by exact proposition. -/
  byType : ExprMap Expr := {}
  /-- Directional bounds for structural premises in this scope. -/
  bounds : BoundIndex Expr := {}
  /-- Connectivity index for the retained comparisons. -/
  graph : ComparisonGraph := {}
  /-- Exact proofs and scoped templates available to premise matching. -/
  exactProofs : ExactProofs := {}
  /-- Source proposition types already inspected for facts. -/
  sourceTypes : ExprSet := {}
  /-- Scoped comparison templates grouped by source proof. -/
  families : Array (Array ScopedTemplate) := #[]
  /-- Expressions whose indices may specialize scoped bounds. -/
  indexSources : Array Expr := #[]
  /-- Non-proof local values available when the collection was prepared. -/
  localValues : Array Expr := #[]
  /-- The goal and connected proofs most recently tried by linear arithmetic. -/
  focusedArithmetic? : Option (Expr × Array Expr) := none

/-- The structural or comparison phase of an intrinsic proof attempt. -/
inductive IntrinsicPass where
  | structural | comparison
  deriving BEq

/-- Local facts and arithmetic allowance for an intrinsic proof attempt. -/
structure IntrinsicEvidence where
  /-- The fixed collection of facts available to this attempt. -/
  linear : LinearFacts
  /-- Whether connected arithmetic may use the reserved allowance. -/
  connectedArithmetic : IO.Ref Bool
  /-- The current intrinsic proof phase. -/
  pass : IntrinsicPass := .comparison

/-- The terms of an admitted guard, abstracted over the evaluation point. -/
structure DomainGuard where
  /-- Complete comparison terms that can connect this guard to another one. -/
  terms : Array Expr := #[]
  /-- Heads of terms depending on quantified indices. -/
  families : Array Expr := #[]
  /-- A single comparison, when the guard itself proves one. -/
  comparison? : Option Expr := none
  deriving Inhabited

/-- An index for one left-associated intersection. Positions describe projections,
so no proof or local hypothesis has to survive a change of search scope. -/
structure DomainFacts where
  /-- The exact domain for which these projections are valid. -/
  domain : Expr
  /-- A pre-existing domain outside the chain of admitted guards. -/
  hasBase : Bool := false
  /-- Admitted guards in intersection order. -/
  guards : Array DomainGuard := #[]
  /-- Raw and canonical predicates for exact lookup. -/
  positions : ExprMap Nat := {}
  /-- Single-sided bounds by direction and endpoint. -/
  bounds : BoundIndex Nat := {}
  /-- Ground comparisons by term. -/
  occurrences : ExprMap (Array Nat) := {}
  /-- Quantified guards by the head of a varying term. -/
  families : ExprMap (Array Nat) := {}
  /-- Matrix guards, including positive margins. -/
  matrices : Array Nat := #[]

/-- Evidence providers, local facts, and limits shared by recursive search. -/
structure Context where
  /-- Supplied proofs available to the current search. -/
  facts : Array Expr
  /-- The caller's provider for exact obligations. -/
  extra : Expr → MetaM (Option Expr)
  /-- The caller's authority to spend another search step. -/
  charge : MetaM Bool
  /-- The remaining allowance, when the caller exposes it. -/
  remaining? : Option (MetaM Nat)
  /-- Additional rules sharing recursive proof search. -/
  rules : RuleProvider
  /-- Optional proved ranges offered to comparison search. -/
  ranges : Option RangeProvider
  /-- Ranges from expressions already checked on the evaluation domain. -/
  checkedRanges : Option CheckedRanges
  /-- Evaluation point and source domain of the current `MapsTo` obligation. -/
  evaluation? : Option (Expr × Expr) := none
  /-- Independently admitted guards for an assembled domain. -/
  domainFacts? : Option DomainFacts := none
  /-- Membership introduced under the current indexed MapsTo binder. -/
  membership? : Option Expr := none
  /-- Permitted comparison searches for the current premise. -/
  comparisonSearch : ComparisonSearch := .full
  /-- The active intrinsic attempt and its local proof collection. -/
  intrinsic? : Option IntrinsicEvidence := none
  /-- Goals on the current recursive path, used to reject cycles. -/
  active : ExprSet := {}

/-- Evidence search with a scoped context and resource-failure state. -/
abbrev SearchM := ReaderT Context (StateRefT SearchState MetaM)

/-- Check that an expression uses the expected operation and instances. -/
def canonical (source expected : Expr) (operands : Nat) : MetaM Bool := do
  return (← Expr.operationPrefixMismatch? source expected operands).isNone

/-- Restrict comparison search without disabling structural rules or supplied proofs. -/
def withComparisonSearch (mode : ComparisonSearch) (action : SearchM α) : SearchM α :=
  withReader (fun context => { context with comparisonSearch := mode }) action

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
      saved.restore
      setEnv saved.core.env
      throw exception
    pure none
  if result.isNone then
    saved.restore
    setEnv saved.core.env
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

/-- Whether fact matching specializes scoped binders or requires complete arguments. -/
inductive FactMode where
  | scoped
  | complete
  deriving BEq

/-- Reserve most of the caller's allowance for whole-expression bounds.
Independent sign requests share this reservation, including failed attempts. -/
structure IntrinsicBudget where
  /-- Steps still available across all requests. -/
  steps : IO.Ref Nat
  /-- Heartbeats for an individual structural attempt. -/
  structuralSlice : Nat
  /-- Deadline including a selected arithmetic proof. -/
  arithmeticLimit : Nat

/-- Each distinct term can request a structural proof, subject to the same
aggregate fraction of the caller's step and heartbeat allowances. -/
def reserveIntrinsic (terms : Nat := 1) : SearchM IntrinsicBudget := do
  let cap := 32 * terms
  let steps ← match (← read).remaining? with
    | some remaining => pure (min cap ((← remaining) / 4))
    | none => pure cap
  let core ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - core.initHeartbeats
  let heartbeats := core.maxHeartbeats - elapsed
  return {
    steps := ← IO.mkRef steps
    structuralSlice := heartbeats / 8
    arithmeticLimit := elapsed + heartbeats / 4 }

/-- Isolate a speculative attempt without refunding its shared charges.
Local slice exhaustion is not a failure of the overall evidence search. -/
def withIntrinsicBudget (linear : LinearFacts) (search : SearchM (Option α))
    (pass : IntrinsicPass := .comparison) (budget? : Option IntrinsicBudget := none) :
    SearchM (Option α) := do
  let context ← read
  let budget ← match budget? with
    | some budget => pure budget
    | none => reserveIntrinsic
  let core ← readThe Core.Context
  let allowance := min 32 (← budget.steps.get)
  let elapsed := (← IO.getNumHeartbeats) - core.initHeartbeats
  if allowance == 0 || elapsed ≥ budget.arithmeticLimit then
    budget.steps.set 0
    return none
  let structuralLimit := min budget.arithmeticLimit (elapsed + budget.structuralSlice)
  let remaining ← IO.mkRef allowance
  let connectedArithmetic ← IO.mkRef false
  let charge : MetaM Bool := do
    -- Reserve the extra time for a selected comparison and its proof.
    unless ← connectedArithmetic.get do
      if (← IO.getNumHeartbeats) - core.initHeartbeats ≥ structuralLimit then return false
    let steps ← remaining.get
    if steps == 0 then return false
    remaining.set (steps - 1)
    budget.steps.modify (· - 1)
    if ← context.charge then return true
    budget.steps.set 0
    return false
  let action : MetaM (Option α) :=
    (search.run { context with
      intrinsic? := some { linear, connectedArithmetic, pass }
      facts := context.facts ++ linear.proofs
      charge := charge
      remaining? := some remaining.get }).run' {}
  let saved ← (saveState : MetaM SavedState)
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun core => { core with maxHeartbeats := budget.arithmeticLimit })
      (liftM (m := MetaM) action))
    fun exception => do
      saved.restore
      setEnv saved.core.env
      if exception.isMaxRecDepth then return none
      unless exception.isMaxHeartbeat do throw exception
      Core.checkMaxHeartbeats "DCP intrinsic evidence"
      return none

end Search

end Morew.Elab.DCP.Evidence
