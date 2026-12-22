/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.Expr
public import Morew.Elab.NLP.Space
public import Morew.NLP.Domain
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Lean.Meta.Check
public meta import Morew.Elab.State

/-! Domain evidence from standard real equalities and non-strict inequalities,
conjunctions, `True`, established operand domains, and independent hypotheses.
Hide other proofs from tactics. -/

public meta section

namespace Morew.Elab.NLP.Domain.Evidence

open Lean Lean.Meta Qq

/-- A rejected feasibility conjunct, numbered from zero in traversal order. -/
structure AdmissionError where
  /-- The unsupported conjunct's position. -/
  rowIndex : Nat
  /-- The unsupported, structurally reduced proposition. -/
  expression : Expr
  /-- Its type, captured before temporary decision binders leave scope. -/
  type : Expr
  /-- Explanation carrying the conjunct's local pretty-printing context. -/
  reason : MessageData

private partial def hasPlaceholders (expression : Expr) : StateT FVarIdSet MetaM Bool := do
  let expression ← instantiateMVars expression
  if expression.hasSorry then return true
  for id in (collectFVars {} expression).fvarIds do
    unless (← get).contains id do
      modify (·.insert id)
      if let some declaration := (← getLCtx).find? id then
        if ← hasPlaceholders declaration.type then return true
        if let some value := declaration.value? (allowNondep := true) then
          if ← hasPlaceholders value then return true
  return false

/-- Detect unresolved terms and placeholders through referenced local types and values. -/
def complete (expression : Expr) : MetaM Bool := do
  return !(← Expr.hasUnresolved expression) &&
    !(← (hasPlaceholders expression).run' {})

/-- Project feasibility facts, specializing finite families at indices in the obligation. -/
abbrev FactsProvider := (point feasibleProof obligation : Expr) → MetaM (Array Expr)

private def admissionFailure (index : Nat) (expression : Expr) (reason : MessageData) :
    MetaM AdmissionError := do
  return {
    rowIndex := index
    expression := expression
    type := ← inferType expression
    reason := ← addMessageContext
      m!"unsupported feasibility row {index}: {expression}; {reason}" }

private partial def admitBody (point expression : Expr) (index : Nat) :
    MetaM (Except AdmissionError Nat) := do
  let expression ← Expr.reduceStructure expression
    (opaqueProblemDependencies? := some point)
  if expression.isAppOfArity ``And 2 then
    let args := expression.getAppArgs
    match ← admitBody point args[0]! index with
    | .error error => return .error error
    | .ok next => return ← admitBody point args[1]! next
  if expression.isConstOf ``True then return .ok (index + 1)
  let args := expression.getAppArgs
  if expression.isAppOfArity ``Eq 3 then
    if ← isDefEq args[0]! q(ℝ) then return .ok (index + 1)
  if expression.isAppOfArity ``LE.le 4 || expression.isAppOfArity ``GE.ge 4 then
    if ← isDefEq args[0]! q(ℝ) then
      let left : Q(ℝ) := args[2]!
      let right : Q(ℝ) := args[3]!
      let expected : Expr := if expression.isAppOf ``GE.ge then q($left ≥ $right)
        else q($left ≤ $right)
      if ← isDefEq args[1]! expected.getAppArgs[1]! then
        return .ok (index + 1)
  return .error (← admissionFailure index expression
    "expected canonical closed real ≤, ≥, or = comparisons joined by And, or True")

/-- Validate feasibility as standard real equalities and non-strict inequalities,
conjunctions, or `True`. Keep named predicates unexpanded. -/
def admit (feasible : Expr) : MetaM (Except AdmissionError Unit) :=
  State.withIsolatedMVars do
    try
      unless ← complete feasible do
        return .error (← admissionFailure 0 feasible
          "unresolved metavariables or placeholders are not supported")
      let type ← whnf (← inferType feasible)
      let .forallE _ decision result _ := type
        | return .error (← admissionFailure 0 feasible "expected a predicate X → Prop")
      withLocalDeclD `point decision fun point => do
        unless ← isDefEq (result.instantiate1 point) q(Prop) do
          return .error (← admissionFailure 0 feasible "expected a predicate X → Prop")
        match ← admitBody point (mkApp feasible point) 0 with
        | .ok _ => return .ok ()
        | .error error => return .error error
    catch exception =>
      return .error (← admissionFailure 0 feasible exception.toMessageData)

/-- Extract all conjuncts from an admitted source-feasibility proof.
Local structural lets are reduced without unfolding named predicates.
-/
partial def rowFacts (point feasibleProof : Expr) : MetaM (Array Expr) := do
  let type ← Expr.reduceStructure (← inferType feasibleProof)
    (opaqueProblemDependencies? := some point)
  if type.isAppOfArity ``And 2 then
    let left ← rowFacts point (← mkAppM ``And.left #[feasibleProof])
    let right ← rowFacts point (← mkAppM ``And.right #[feasibleProof])
    return left ++ right
  if type.isConstOf ``True then return #[]
  -- Expose admitted structure to tactics.
  return #[← mkAppOptM ``id #[some type, some feasibleProof]]

-- Unfold proved domain-membership facts into conjunctions.
private partial def splitFacts (proof : Expr) : MetaM (Array Expr) := do
  let type ← whnf (← inferType proof)
  if type.isAppOfArity ``And 2 then
    return (← splitFacts (← mkAppM ``And.left #[proof])) ++
      (← splitFacts (← mkAppM ``And.right #[proof]))
  if type.isConstOf ``True then return #[]
  return #[proof]

private def attempt? (action : MetaM Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let proof ← instantiateMVars (← action)
    unless ← complete proof do throwError "incomplete domain evidence"
    return some proof
  catch _ =>
    saved.restore
    setEnv saved.core.env
    return none

private def simpContext (facts : Array Expr := #[]) : MetaM Simp.Context := do
  let mut theorems : SimpTheorems := {}
  for name in [``Real.exp_pos, ``Real.exp_ne_zero, ``Real.log_exp, ``Real.log_one,
      ``Finset.notMem_empty, ``Set.mem_ofPred_eq, ``Set.mem_univ,
      ``zero_add, ``add_zero, ``zero_mul, ``mul_zero,
      ``one_mul, ``mul_one, ``neg_zero, ``and_true, ``true_and] do
    theorems ← theorems.addConst name
  let mut sets : SimpTheoremsArray := #[theorems]
  for fact in facts do
    sets ← sets.addTheorem (.other (← mkFreshUserName `domainFact)) fact
  Simp.mkContext (config := { contextual := false }) (simpTheorems := sets)

private def simplifiedFact (context : Simp.Context) (fact : Expr) : MetaM Expr := do
  let (result, _) ← simp (← inferType fact) context
  match result.proof? with
  | some equality => mkEqMP equality fact
  | none => mkAppOptM ``id #[some result.expr, some fact]

-- Specialize independent parameter families at independent locals using approved premises.
private def specialize (candidates pool : Array Expr) (proof : Expr) :
    Nat → MetaM (Array Expr)
  | 0 => pure #[]
  | fuel + 1 => do
    let type ← whnf (← inferType proof)
    let .forallE _ argument _ _ := type | return #[]
    let choices := if ← isProp argument then pool else candidates
    let mut result := #[]
    for choice in choices do
      if result.size ≥ 32 then break
      if ← isDefEq (← inferType choice) argument then
        let application := mkApp proof choice
        let leaves ← splitFacts application
        result := result ++ leaves
        for leaf in leaves do
          result := result ++ (← specialize candidates pool leaf fuel)
    return result

private def arithmetic (target : Expr) (facts : Array Expr) : MetaM Expr := do
  let goal ← mkFreshExprMVar target
  let linarithConfig : Mathlib.Tactic.Linarith.LinarithConfig := {}
  Mathlib.Tactic.Linarith.linarith true facts.toList
    { linarithConfig with
      preprocessors := linarithConfig.preprocessors.concat
        Mathlib.Tactic.Linarith.nlinarithExtras } goal.mvarId!
  instantiateMVars goal

private def search (target : Expr) (facts : Array Expr) : MetaM Expr := do
  for fact in facts do
    if ← isDefEq (← inferType fact) target then return fact
    if (← whnf (← inferType fact)).isConstOf ``False then
      return ← mkFalseElim target fact
  if let some proof ← attempt? do
      let ⟨true, proof⟩ ← Mathlib.Meta.NormNum.deriveBool target
        | throwError "numerical domain condition is false"
      pure proof then
    return proof
  if let some proof ← attempt? (Mathlib.Meta.Positivity.solve target) then return proof
  if let some proof ← attempt? do
      let goal ← mkFreshExprMVar target
      let (remaining, _) ← simpTarget goal.mvarId! (← simpContext facts)
      if let some remaining := remaining then
        remaining.assign (← arithmetic (← remaining.getType) facts)
      instantiateMVars goal then
    return proof
  if let some proof ← attempt? do
      let goal ← mkFreshExprMVar target
      let [condition] ← goal.mvarId!.apply (← mkConst' ``Real.log_pos)
        | throwError "not positivity of a logarithm"
      condition.assign (← arithmetic (← condition.getType) facts)
      instantiateMVars goal then
    return proof
  arithmetic target facts

private def withFacts (remaining : List Expr) (facts : Array Expr)
    (action : Array Expr → MetaM Expr) : MetaM Expr := do
  match remaining with
  | [] => action facts
  | proof :: rest =>
    mapLetDeclZeta (← mkFreshUserName `domainEvidence) (← inferType proof) proof fun binding =>
      withFacts rest (facts.push binding) action

private def canonicalInstances : List Expr :=
  [q((inferInstance : Field ℝ)), q((inferInstance : LinearOrder ℝ)),
   q((inferInstance : IsStrictOrderedRing ℝ)), q((inferInstance : LE ℝ)),
   q((inferInstance : LT ℝ)), q((inferInstance : HAdd ℝ ℝ ℝ)),
   q((inferInstance : HSub ℝ ℝ ℝ)), q((inferInstance : HMul ℝ ℝ ℝ)),
   q((inferInstance : HDiv ℝ ℝ ℝ)), q((inferInstance : Neg ℝ)),
   q((inferInstance : Inv ℝ)), q((inferInstance : HPow ℝ ℕ ℝ)),
   q((inferInstance : HPow ℝ ℝ ℝ))]

private def proveCore (point target : Expr) (facts : Array Expr) : MetaM Expr := do
  unless ← complete target do throwError "incomplete domain target"
  let mut approved := #[]
  for fact in facts do
    unless ← complete fact do throwError "incomplete supplied domain evidence"
    approved := approved ++ (← splitFacts fact)
  let original ← getLCtx
  let mut context := original
  let mut candidates := #[]
  for declaration in original do
    if ← isProp declaration.type then
      context := context.setKind declaration.fvarId .implDetail
      if !declaration.isImplementationDetail &&
          !(← Expr.depends point declaration.toExpr) && (← complete declaration.toExpr) then
        approved := approved ++ (← splitFacts declaration.toExpr)
    else if !declaration.isImplementationDetail &&
        !(← Expr.depends point declaration.toExpr) && (← complete declaration.toExpr) then
      candidates := candidates.push declaration.toExpr
  let parameterPool := approved
  for candidate in candidates do
    let type ← whnf (← inferType candidate)
    if type.isAppOfArity ``Fin 1 then
      if ← isDefEq type.getAppArgs[0]! q((0 : ℕ)) then
        return ← mkAppOptM ``Fin.elim0 #[some target, some candidate]
  for fact in parameterPool do
    approved := approved ++ (← specialize candidates parameterPool fact 4)
  -- Hide unapproved proofs and ambient instance registrations; retain dependency declarations.
  withLCtx context #[] do
    withFacts canonicalInstances #[] fun _ => do
      Space.withCanonicalSpaces #[← inferType point] do
        let simple ← simpContext
        let simplified ← approved.mapM (simplifiedFact simple)
        -- Retain strict margins even when their propositions simplify to `True`.
        withFacts (approved ++ simplified).toList #[] fun facts => search target facts

/-- Search approved source, operand-domain, independent parameter, and finite-index facts.
Kernel-check results and restore state on failure. Limit search to 2,000,000 internal
heartbeats or the tighter caller limit. -/
def prove? (point target : Expr) (facts : Array Expr := #[]) : MetaM (Option Expr) := do
  let saved ← saveState
  let result : Except Unit Expr ← tryCatchRuntimeEx
    (State.withIsolatedMVars do
      try
        let context ← readThe Core.Context
        let localLimit := (← IO.getNumHeartbeats) - context.initHeartbeats + 2_000_000
        let limit := if context.maxHeartbeats == 0 then localLimit
          else min context.maxHeartbeats localLimit
        return ← withTheReader Core.Context
            (fun context => { context with maxHeartbeats := limit }) do
          let proof ← instantiateMVars (← proveCore point target facts)
          unless (← complete proof) && (← isDefEq (← inferType proof) target) do
            return .error ()
          checkWithKernel proof
          return .ok proof
      catch _ => return .error ())
    fun exception => do
      -- Restore state on local search exhaustion; propagate caller resource limits.
      saved.restore
      setEnv saved.core.env
      if exception.isMaxHeartbeat then
        Core.checkMaxHeartbeats "NLP domain evidence"
        return .error ()
      throw exception
  return result.toOption

end Morew.Elab.NLP.Domain.Evidence
