/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Evidence.Rules
public import Morew.Elab.Evidence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith

public meta import Morew.Elab.DCP.Evidence.Comparison
public meta import Morew.Elab.Finite
public meta import Morew.Elab.RealOrder

/-! Bounded proof search for supplied DCP domains and elementary signs.
Only local or supplied facts, structural domain membership, and explicit real
arithmetic rules are used. The caller supplies already justified atom ranges. -/

public meta section

namespace Morew.Elab.DCP.Evidence

open Lean Lean.Meta Qq Comparison

/-- Additional proof rules using the current search. `prove` discharges premises;
`useFact` specializes a complete fact to the requested goal. -/
abbrev RuleProvider := (goal : Expr) → (prove : Expr → MetaM (Option Expr)) →
  (useFact : Expr → MetaM (Option Expr)) → MetaM (Option Expr)

/-- Supply proved ranges of expressions occurring in the requested sources.
Premises use the current search; a fact is retained only when its continuation succeeds. -/
abbrev RangeProvider := (sources : Array Expr) → (prove : Expr → MetaM (Option Expr)) →
  (useFact : Expr → MetaM (Option Expr)) → MetaM (Option Expr)

private inductive ComparisonSearch where
  | disabled | direct | full
  deriving BEq

private structure Context where
  facts : Array Expr
  extra : Expr → MetaM (Option Expr)
  spend? : Option (MetaM Bool)
  rules : RuleProvider
  ranges : Option RangeProvider
  comparisonSearch : ComparisonSearch := .full
  active : ExprSet := {}

private abbrev SearchM := ReaderT Context (StateRefT Nat MetaM)

-- Restrict comparison search without disabling structural rules or supplied proofs.
private def withComparisonSearch (mode : ComparisonSearch) (action : SearchM α) : SearchM α :=
  withReader (fun context => { context with comparisonSearch := mode }) action

private def spend : SearchM Bool := do
  let remaining ← get
  if remaining == 0 then return false
  if let some charge := (← read).spend? then
    unless ← charge do return false
  set (remaining - 1)
  return true

-- Restore failed unification and auxiliary declarations without restoring the search budget.
private def attemptProof (goal? : Option Expr) (action : SearchM (Option Expr)) :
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
    saved.restore
    setEnv saved.core.env
    if exception.isInterrupt || exception.isMaxRecDepth || exception.isMaxHeartbeat then
      throw exception
    pure none
  if result.isNone then
    saved.restore
    setEnv saved.core.env
  return result

private def attempt (goal : Expr) (action : SearchM (Option Expr)) : SearchM (Option Expr) :=
  attemptProof (some goal) action

private def canonical (source expected : Expr) (operands : Nat) : MetaM Bool := do
  return (← Expr.operationPrefixMismatch? source expected operands).isNone

private def membershipContext : MetaM Simp.Context := do
  let mut theorems : SimpTheorems := {}
  for name in #[``Set.mem_univ, ``Set.mem_setOf_eq, ``Set.mem_inter_iff,
      ``Set.mem_Ioi, ``Set.mem_Iio, ``Set.mem_Ici, ``Set.mem_Iic,
      ``Set.mem_Icc, ``Set.mem_Ico, ``Set.mem_Ioc, ``Set.mem_Ioo, ``Set.mem_pi] do
    theorems ← theorems.addConst name
  Simp.mkContext (config := { zeta := false, contextual := false })
    (simpTheorems := #[theorems])

-- Projected certificate domains may not match the membership simp rules.
-- Expose their predicates without reducing the instances of real comparisons.
private def reduceMembership (expression : Expr) : MetaM Expr :=
  whnfHeadPred expression fun expression =>
    pure (!(expression.isForall || #[``And, ``Or, ``Not, ``Eq, ``Ne, ``LE.le, ``LT.lt,
      ``True, ``False].any expression.isAppOf))

private def exposeMembership? (proof type : Expr) : MetaM (Option Expr) := do
  unless type.isAppOf ``Membership.mem do return none
  let simplified ← simp type (← membershipContext)
  if simplified.1.expr != type then return some (← simplified.1.mkEqMP proof)
  let reduced ← reduceMembership type
  if reduced != type then return some (← mkAppOptM ``id #[some reduced, some proof])
  return none

private def availableFacts : SearchM (Array Expr) := do
  let mut facts := (← read).facts
  for declaration in ← getLCtx do
    if !declaration.isImplementationDetail && (← isProp declaration.type) &&
        (← Morew.Elab.Evidence.complete declaration.toExpr) then
      facts := facts.push declaration.toExpr
  return facts

private structure ScopedFact where
  proof : Expr
  pending : Array Expr := #[]

private def ScopedFact.apply (fact : ScopedFact) (argument : Expr) : ScopedFact :=
  { proof := mkApp fact.proof argument, pending := fact.pending.push argument }

private inductive FactMode where
  | scoped
  | complete
  deriving BEq

-- Open comparison templates use local binders while discovering the leaves.
-- Close each leaf before retaining it for reuse across specialization rounds.
private structure LinearTemplate where
  proof : Expr
  arity : Nat

private partial def linearTemplates (proof : Expr) (parameters : Array Expr := #[]) :
    SearchM (Array LinearTemplate) := do
  unless ← spend do return #[]
  let type ← inferType proof
  if let some comparison ← realComparison? type then
    let proof ← if type == comparison then pure proof
      else mkAppOptM ``id #[some comparison, some proof]
    return #[{ proof := ← mkLambdaFVars parameters proof, arity := parameters.size }]
  if let some exposed ← exposeMembership? proof type then
    return ← linearTemplates exposed parameters
  let type ← whnf type
  if let .forallE name domain _ info := type then
    return ← withLocalDecl name info domain fun argument =>
      linearTemplates (mkApp proof argument) (parameters.push argument)
  if type.isAppOfArity ``And 2 then
    let left ← linearTemplates (← mkAppM ``And.left #[proof]) parameters
    let right ← linearTemplates (← mkAppM ``And.right #[proof]) parameters
    return left ++ right
  return #[]

private def LinearTemplate.openFact (template : LinearTemplate) : MetaM ScopedFact := do
  let (pending, _, _) ← lambdaMetaTelescope template.proof (some template.arity)
  return { proof := template.proof.beta pending, pending }

-- These complete proofs belong to the current goal's local scope.
private structure LinearFacts where
  proofs : Array Expr := #[]
  types : ExprSet := {}
  families : Array (Array LinearTemplate) := #[]
  structuralSeen : ExprSet := {}
  structuralCursor : Nat := 0
  suppliedSeen : ExprSet := {}
  suppliedCursor : Nat := 0

private def LinearFacts.add (facts : LinearFacts) (proof : Expr) : MetaM LinearFacts := do
  let type ← inferType proof
  return { facts with proofs := facts.proofs.push proof, types := facts.types.insert type }

-- Relevant source indices and indices already in scope may instantiate quantified
-- evidence. Arbitrary real expressions are never enumerated as quantified arguments.
private def linearArguments (sources : Array Expr) (seen : ExprSet) (arguments : Array Expr) :
    SearchM (ExprSet × Array Expr) := do
  let mut pending := sources.toList
  let mut seen := seen
  let mut arguments := arguments
  while let expression :: rest := pending do
    pending := rest
    if seen.contains expression || expression.hasLooseBVars then continue
    seen := seen.insert expression
    unless ← spend do break
    let type ← inferType expression
    unless expression.isSort || (← isProp type) || (← isType expression) ||
        (← isDefEq type q(ℝ)) || !(← Morew.Elab.Evidence.complete expression) do
      arguments := arguments.push expression
    -- A real coefficient's representation does not provide an index.
    if expression.isAppOfArity ``OfNat.ofNat 3 && (← isDefEq type q(ℝ)) then continue
    match expression with
    | .app function argument => pending := function :: argument :: pending
    | .proj _ _ value | .mdata _ value => pending := value :: pending
    | _ => pure ()
  return (seen, arguments)

private def linearArithmetic (goal : Expr) (facts : Array Expr) : MetaM Expr :=
  State.withInstances `_dcpLinear
    [q(inferInstance : Field ℝ), q(inferInstance : LinearOrder ℝ),
      q(inferInstance : IsStrictOrderedRing ℝ), q(inferInstance : LE ℝ),
      q(inferInstance : LT ℝ), q(inferInstance : HAdd ℝ ℝ ℝ),
      q(inferInstance : HSub ℝ ℝ ℝ), q(inferInstance : HMul ℝ ℝ ℝ),
      q(inferInstance : Neg ℝ)] do
    let result ← mkFreshExprMVar goal
    Mathlib.Tactic.Linarith.linarith true facts.toList {} result.mvarId!
    instantiateMVars result

private def tryLinearArithmetic (goal : Expr) (facts : Array Expr) : SearchM (Option Expr) := do
  if facts.isEmpty || !(← spend) then return none
  attempt goal do
    return some (← linearArithmetic goal facts)

-- Whole-expression bounds can avoid recursive sign searches for operands.
private def tryLinearBeforeSignRules (goal : Expr) : MetaM Bool := do
  let some (_, value) ← signView? goal | return false
  let function := value.getAppFn
  return value.isProj || (value.isApp && (function.isFVar || function.isProj)) ||
    function.isConstOf ``HAdd.hAdd || function.isConstOf ``HSub.hSub

mutual

private partial def fromRules (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  let rules := (← read).rules
  attempt goal <| controlAt MetaM fun run =>
    rules goal (fun premise => run (proveCore premise (depth + 1))) (fun fact => run do
      unless (← isProp (← inferType fact)) &&
          (← Morew.Elab.Evidence.complete fact) do return none
      fromFact goal fact depth .default)

private partial def proveCore (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  unless ← spend do return none
  if depth ≥ 64 then return none
  let goal ← instantiateMVars goal
  if goal.hasMVar || (← read).active.contains goal then return none
  withReader (fun context => { context with active := context.active.insert goal }) do
    let facts ← availableFacts
    for fact in facts do
      if let some proof ← fromFact goal fact depth .reducible then return some proof
    if let some proof ← attempt goal do
        (← read).extra goal then
      return some proof
    let mut linear? := none
    if (← read).comparisonSearch == .full && (← tryLinearBeforeSignRules goal) then
      let comparison ← reduceComparisonCoordinates goal spend
      let (result, linear) ← prepareLinear comparison facts depth
      if let some proof := result then return some proof
      linear? := some linear
    -- Try structural rules before unrestricted fact matching unfolds unrelated
    -- real-valued expressions. Such comparisons can exhaust the whole allowance.
    if let some proof ← attempt goal <| proveStructural goal depth then return some proof
    if let some proof ← fromRules goal depth then return some proof
    for fact in facts do
      if let some proof ← fromFact goal fact depth .default then return some proof
    if (← read).comparisonSearch == .disabled then return none
    return ← proveLinear goal facts depth linear?

-- Complete a scoped comparison using the existing premise solver. Its remaining
-- non-proof arguments may only come from relevant expressions or the current scope.
private partial def completeLinearFact (fact : ScopedFact) (arguments : Array Expr)
    (known : ExprSet) (depth : Nat) : SearchM (Option Expr) := do
  if depth ≥ 64 || !(← spend) then return none
  let comparison ← instantiateMVars (← inferType fact.proof)
  let normalized? ← if comparison.hasMVar then pure none
    else some <$> reduceComparisonCoordinates comparison spend
  if let some normalized := normalized? then
    if known.contains normalized then return none
  if let some proof ← attemptProof none do
      let some proof ← solveArguments comparison fact depth | return none
      let comparison ← match normalized? with
        | some normalized => pure normalized
        | none => reduceComparisonCoordinates (← instantiateMVars comparison) spend
      if known.contains comparison then return none
      if (← inferType proof) == comparison then return some proof
      return some (← mkAppOptM ``id #[some comparison, some proof]) then
    return some proof
  for pending in fact.pending do
    let pending ← instantiateMVars pending
    unless pending.isMVar do continue
    let type ← instantiateMVars (← inferType pending)
    if type.hasMVar || (← isProp type) then continue
    for argument in arguments do
      if let some proof ← attemptProof none do
          unless ← spend do return none
          unless ← withReducible (isDefEq (← inferType argument) type) do return none
          pending.mvarId!.assign argument
          completeLinearFact fact arguments known (depth + 1) then
        return some proof
    return none
  return none

private partial def specializeLinearFamily (templates : Array LinearTemplate)
    (arguments : Array Expr) (known : ExprSet) (depth : Nat) : SearchM (Option Expr) := do
  for template in templates do
    if let some proof ← attemptProof none do
        completeLinearFact (← template.openFact) arguments known depth then
      return some proof
  return none

private partial def linearWithRanges (goal : Expr) (facts arguments : Array Expr)
    (depth : Nat) : SearchM (Option Expr) := do
  let some ranges := (← read).ranges | return none
  if facts.isEmpty || depth ≥ 64 || !(← spend) then return none
  let mut known : ExprSet := {}
  let mut sources := #[goal]
  for fact in facts do
    let type ← inferType fact
    known := known.insert type
    sources := sources.push type
  attempt goal <| controlAt MetaM fun run =>
    ranges sources (fun premise => run (proveCore premise (depth + 1))) (fun fact => run do
      unless (← isProp (← inferType fact)) &&
          (← Morew.Elab.Evidence.complete fact) do return none
      let templates ← linearTemplates fact
      let mut extra : LinearFacts := { types := known }
      while let some comparison ← specializeLinearFamily templates arguments extra.types (depth + 1) do
        extra ← extra.add comparison
      if extra.proofs.isEmpty then return none
      withReader (fun context => { context with facts := context.facts ++ extra.proofs }) do
        let facts := facts ++ extra.proofs
        if let some proof ← tryLinearArithmetic goal facts then return some proof
        linearWithRanges goal facts arguments (depth + 1))

-- Add sign facts for nonlinear terms exposed by the comparisons. Use the
-- structural rules with direct scalar arithmetic for their premises.
private partial def collectStructuralFacts (linear : LinearFacts) (depth : Nat) :
    SearchM LinearFacts := do
  let mut linear := linear
  let mut pending := []
  for proof in linear.proofs.extract linear.structuralCursor linear.proofs.size do
    let args := (← inferType proof).getAppArgs
    pending := args[args.size - 2]! :: args[args.size - 1]! :: pending
  while let value :: rest := pending do
    pending := rest
    if value.hasLooseBVars || linear.structuralSeen.contains value then continue
    linear := { linear with structuralSeen := linear.structuralSeen.insert value }
    unless ← spend do break
    pending := value.getAppArgs.toList ++ pending
    let head := value.getAppFn.constName?
    let nonnegative := #[``Real.exp, ``Real.sqrt, ``abs, ``PosPart.posPart, ``HPow.hPow]
    let other := #[``HMul.hMul, ``HSMul.hSMul, ``HDiv.hDiv, ``Inv.inv, ``Min.min,
      ``Max.max, ``Finset.sum]
    let intrinsicallyNonnegative := nonnegative.any (some · == head)
    unless intrinsicallyNonnegative || other.any (some · == head) do continue
    unless ← isDefEq (← inferType value) q(ℝ) do continue
    let signs := if intrinsicallyNonnegative then #[Sign.positive, .nonneg]
      else #[Sign.positive, .nonneg, .negative, .nonpos]
    for sign in signs do
      let goal := signGoal sign value
      if linear.types.contains goal then continue
      unless ← spend do return linear
      if let some proof ← attempt goal <| withComparisonSearch .direct <|
          withReader (fun context => { context with facts := context.facts ++ linear.proofs }) <|
            proveSign goal sign value (depth + 1) then
        let proof ← if (← inferType proof) == goal then pure proof
          else mkAppOptM ``id #[some goal, some proof]
        linear ← linear.add proof
        if sign == .positive || sign == .negative then break
  return { linear with structuralCursor := linear.proofs.size }

-- When a bound exposes a missing comparison, give the caller's providers a
-- chance to supply it. These are fact requests, without a new comparison search.
private partial def collectSuppliedFacts (goal : Expr) (linear : LinearFacts) (depth : Nat) :
    SearchM LinearFacts := do
  unless goal.isAppOf ``LE.le || goal.isAppOf ``LT.lt do return linear
  let args := goal.getAppArgs
  let target : OrderGoal := ⟨args[2]!, args[3]!, goal.isAppOf ``LT.lt⟩
  let mut linear := linear
  for proof in linear.proofs.extract linear.suppliedCursor linear.proofs.size do
    let comparison ← inferType proof
    let args := comparison.getAppArgs
    let lhs := args[args.size - 2]!
    let rhs := args[args.size - 1]!
    for left in #[true, false] do
      let endpoint := target.endpoint left
      unless endpoint.hasFVar do continue
      let pairs := if comparison.isAppOf ``Eq then #[(lhs, rhs), (rhs, lhs)]
        else if left then #[(lhs, rhs)] else #[(rhs, lhs)]
      for (source, bound) in pairs do
        unless ← spend do return linear
        unless ← withReducible (isDefEq source endpoint) do continue
        let residual := { target.replace left bound with
          strict := target.strict && !comparison.isAppOf ``LT.lt }
        let condition := residual.expr
        if condition == goal || linear.types.contains condition ||
            linear.suppliedSeen.contains condition || (← read).active.contains condition then continue
        linear := { linear with suppliedSeen := linear.suppliedSeen.insert condition }
        if let some proof ← withComparisonSearch .direct <|
            withReader (fun context => { context with active := context.active.insert condition }) do
              if let some proof ← attempt condition ((← read).extra condition) then return some proof
              fromRules condition (depth + 1) then
          let proof ← if (← inferType proof) == condition then pure proof
            else mkAppOptM ``id #[some condition, some proof]
          linear ← linear.add proof
  return { linear with suppliedCursor := linear.proofs.size }

-- Try arithmetic on an enlarged pool, then make structural facts available
-- before asking arithmetic to consider another batch.
private partial def proveLinearFacts (goal : Expr) (linear : LinearFacts)
    (previousSize depth : Nat) : SearchM (Option Expr × LinearFacts) := do
  if previousSize < linear.proofs.size then
    if let some proof ← tryLinearArithmetic goal linear.proofs then return (some proof, linear)
  let expanded ← collectStructuralFacts linear depth
  if linear.proofs.size < expanded.proofs.size then
    if let some proof ← tryLinearArithmetic goal expanded.proofs then return (some proof, expanded)
  return (none, expanded)

-- First use facts already specialized in this scope, then ask for bounds on
-- the goal's endpoints. A proved bound stays available to further search.
private partial def prepareLinear (goal : Expr) (facts : Array Expr) (depth : Nat) :
    SearchM (Option Expr × LinearFacts) := do
  let mut linear : LinearFacts := {}
  for fact in facts do
    let mut family := #[]
    for template in ← linearTemplates fact do
      if template.arity == 0 then
        if let some proof ← completeLinearFact { proof := template.proof } #[] linear.types depth then
          linear ← linear.add proof
      else
        family := family.push template
    unless family.isEmpty do
      linear := { linear with families := linear.families.push family }
  if let some proof ← tryLinearArithmetic goal linear.proofs then return (some proof, linear)
  let previousSize := linear.proofs.size
  let args := goal.getAppArgs
  let targets := #[args[args.size - 2]!, args[args.size - 1]!].filter (·.hasFVar)
  unless targets.isEmpty do
    linear ← withComparisonSearch .direct do
      let mut linear := linear
      for family in linear.families do
        for template in family do
          if let some comparison ← attemptProof none do
              matchLinearFact targets (← template.openFact) linear.types depth then
            linear ← linear.add comparison
      return linear
  proveLinearFacts goal linear previousSize depth

private partial def proveLinear (goal : Expr) (facts : Array Expr)
    (depth : Nat) (initial? : Option LinearFacts) : SearchM (Option Expr) := do
  let some goal ← realComparison? goal | return none
  let goal ← reduceComparisonCoordinates goal spend
  if (← read).comparisonSearch == .direct then
    -- Premise checks can use complete scalar facts without specializing new families.
    let mut comparisons := #[]
    let mut pending := facts.toList
    while let fact :: rest := pending do
      pending := rest
      unless ← spend do break
      let type ← inferType fact
      if type.isAppOfArity ``And 2 then
        pending := (← mkAppM ``And.left #[fact]) :: (← mkAppM ``And.right #[fact]) :: pending
        continue
      let some comparison ← realComparison? type | continue
      let fact ← if type == comparison then pure fact
        else mkAppOptM ``id #[some comparison, some fact]
      comparisons := comparisons.push fact
    return ← tryLinearArithmetic goal comparisons
  let (result, initial) ← match initial? with
    | some linear => pure (none, linear)
    | none => prepareLinear goal facts depth
  if let some proof := result then return some proof
  let mut linear := initial
  let mut sources := #[goal]
  for declaration in ← getLCtx do
    unless ← spend do break
    unless declaration.isImplementationDetail || (← isProp declaration.type) do
      sources := sources.push declaration.toExpr
  -- Try indices from the goal and local context before scanning derived facts.
  let mut deferred ← linear.proofs.mapM fun proof => do inferType proof
  let mut seen : ExprSet := {}
  let mut arguments := #[]
  let mut pending := linear.families
  -- Give each source a turn before trying arithmetic. New comparisons can expose
  -- indices for the next round, so try ranges before expanding that frontier.
  while !sources.isEmpty do
    let (visited, candidates) ← linearArguments sources seen arguments
    seen := visited
    if arguments.size < candidates.size then pending := linear.families
    arguments := candidates
    sources := deferred
    deferred := #[]
    let previousSize := linear.proofs.size
    let families := pending
    pending := #[]
    for family in families do
      if let some comparison ← specializeLinearFamily family arguments linear.types depth then
        linear ← linear.add comparison
        pending := pending.push family
    let (result, expanded) ← proveLinearFacts goal linear previousSize depth
    if let some proof := result then return some proof
    let supplied ← collectSuppliedFacts goal expanded depth
    if expanded.proofs.size < supplied.proofs.size then
      if let some proof ← tryLinearArithmetic goal supplied.proofs then return some proof
    linear := supplied
    if let some proof ← linearWithRanges goal linear.proofs arguments depth then return some proof
    for proof in linear.proofs.extract previousSize linear.proofs.size do
      sources := sources.push (← inferType proof)
  return none

private partial def proveStructural (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  if goal.isAppOf ``Membership.mem then
    let simplified ← simp goal (← membershipContext)
    if simplified.1.expr != goal then
      if let some proof ← proveCore simplified.1.expr (depth + 1) then
        return some (← simplified.1.mkEqMPR proof)
    let reduced ← reduceMembership goal
    if reduced != goal then
      if let some proof ← proveCore reduced (depth + 1) then return some proof
  let reduced ← whnf goal
  if reduced.isConstOf ``True then return some (mkConst ``True.intro)
  if reduced.isAppOfArity ``And 2 then
    let args := reduced.getAppArgs
    let some left ← proveCore args[0]! (depth + 1) | return none
    let some right ← proveCore args[1]! (depth + 1) | return none
    return some (← mkAppM ``And.intro #[left, right])
  if let .forallE name type body info := reduced then
    let result ← attempt goal <| withLocalDecl name info type fun binding => do
        let some proof ← proveCore (body.instantiate1 binding) (depth + 1) | return none
        return some (← mkLambdaFVars #[binding] proof)
    if result.isSome then return result
    let typeShape ← whnf type
    if typeShape.isAppOfArity ``Fin 1 then
      if let some dimension ← getNatValue? (← whnf typeShape.getAppArgs[0]!) then
        -- Reserve enough local capacity before constructing the finite family;
        -- every branch also charges the caller's shared budget before allocation.
        if dimension ≤ (← get) then
          if let some proof ← attempt goal do
              let mut values := #[]
              for k in [:dimension] do
                unless ← spend do return none
                let index ← mkAppM ``Fin.ofNat #[mkNatLit dimension, mkNatLit k]
                let some proof ← proveCore (body.instantiate1 index) (depth + 1)
                  | return none
                values := values.push proof
              let motive := Expr.lam name type body info
              return some (← mkFiniteFamily motive values) then
            return some proof
  if reduced.isAppOfArity ``Eq 3 then
    let args := reduced.getAppArgs
    if ← isDefEq args[1]! args[2]! then return some (← mkEqRefl args[1]!)
  -- Keep native operation instances intact when choosing elementary sign rules.
  let structural ← Expr.reduceStructure goal
  if let some (sign, value) ← signView? structural then
    if let some proof ← proveSign goal sign value depth then return some proof
  if structural.isAppOfArity ``Ne 3 then
    let args := structural.getAppArgs
    if ← isDefEq args[0]! q(ℝ) then
      let value : Q(ℝ) := args[1]!
      if ← isDefEq args[2]! q((0 : ℝ)) then
        for name in #[``nonzeroPositive, ``nonzeroNegative] do
          if let some proof ← rule goal name #[value] depth then return some proof
      else if ← isDefEq args[1]! q((0 : ℝ)) then
        if let some proof ← rule goal ``nonzeroSymmetric #[args[2]!] depth then
          return some proof
  -- Numeric evaluation requires a closed proposition after resolving local lets.
  let numericGoal ← zetaReduce goal (beta := false)
  if !numericGoal.hasFVar then
    if let some proof ← attempt goal do
        let proof ← RealOrder.withInstances do
          let ⟨true, proof⟩ ← Mathlib.Meta.NormNum.deriveBool numericGoal
            | throwError "closed numerical evidence was not established"
          return proof
        pure (some proof) then
      return some proof
  return none

private partial def solveArguments (goal : Expr) (fact : ScopedFact)
    (depth : Nat) (transparency : TransparencyMode := .reducible) : SearchM (Option Expr) := do
  -- A scoped fact's index may occur only in a membership premise, rather than
  -- its conclusion. Infer such indices from complete facts in the current scope.
  for argument in fact.pending do
    let argument ← instantiateMVars argument
    if !argument.isMVar then continue
    let type ← instantiateMVars (← inferType argument)
    unless type.hasMVar && (← isProp type) do continue
    for candidate in ← availableFacts do
      if let some result ← visitFact goal { proof := candidate } .complete fun candidate => do
          unless ← withTransparency transparency
              (isDefEq (← inferType candidate.proof) (← inferType argument)) do return none
          argument.mvarId!.assign candidate.proof
          solveArguments goal fact depth transparency then
        return some result
  for argument in fact.pending do
    let argument ← instantiateMVars argument
    if !argument.isMVar then continue
    let type ← instantiateMVars (← inferType argument)
    if type.hasMVar || !(← isProp type) then return none
    let some evidence ← proveCore type (depth + 1) | return none
    argument.mvarId!.assign evidence
  let proof ← instantiateMVars fact.proof
  if proof.hasMVar || !(← isDefEq (← inferType proof) goal) then return none
  return some proof

-- Matching and the remaining premise search share a transaction, while every
-- visited node consumes budget even when its alternative fails.
private partial def visitFact (goal : Expr) (fact : ScopedFact) (mode : FactMode)
    (accept : ScopedFact → SearchM (Option Expr)) : SearchM (Option Expr) := do
  unless ← spend do return none
  if let some result ← attempt goal (accept fact) then
    return some result
  let type ← whnf (← inferType fact.proof)
  if mode == .scoped then
    if let .forallE _ domain _ _ := type then
      let argument ← mkFreshExprMVar domain
      return ← visitFact goal (fact.apply argument) mode accept
  if type.isAppOfArity ``And 2 then
    for name in #[``And.left, ``And.right] do
      if let some result ← attempt goal do
          visitFact goal { fact with proof := ← mkAppM name #[fact.proof] } mode accept then
        return some result
  if mode == .scoped && type.isConstOf ``False then
    return ← attempt goal do
      accept { fact with proof := ← mkFalseElim goal fact.proof }
  return none

private partial def fromFact (goal fact : Expr) (depth : Nat)
    (transparency : TransparencyMode) : SearchM (Option Expr) :=
  attempt goal do
    visitFact goal { proof := fact } .scoped fun fact => do
      unless ← withTransparency transparency (isDefEq (← inferType fact.proof) goal) do
        return none
      solveArguments goal fact depth transparency

private partial def rule (goal : Expr) (name : Name) (values : Array Expr)
    (depth : Nat) : SearchM (Option Expr) :=
  attempt goal do
    unless ← spend do return none
    let mut fact : ScopedFact := { proof := ← mkAppM name values }
    for _ in [:16] do
      let type ← inferType fact.proof
      if ← isDefEq type goal then return ← solveArguments goal fact depth
      let .forallE _ domain _ _ ← whnf type | return none
      unless ← spend do return none
      let argument ← mkFreshExprMVar domain
      fact := fact.apply argument
    return none

-- Match an endpoint, then discharge the source fact's actual premises. The
-- resulting proof can be used along with any other linear facts in this scope.
private partial def matchLinearFact (targets : Array Expr) (fact : ScopedFact)
    (known : ExprSet) (depth : Nat) : SearchM (Option Expr) := do
  let comparison ← inferType fact.proof
  let args := comparison.getAppArgs
  for target in targets do
    for endpoint in #[args[args.size - 2]!, args[args.size - 1]!] do
      if let some proof ← attemptProof none do
          unless ← spend do return none
          unless ← withReducible (isDefEq target endpoint) do return none
          completeLinearFact fact #[] known depth then
        return some proof
  return none

private partial def proveDifferenceSign (sign : Sign) (a b : Q(ℝ))
    (depth : Nat) : SearchM (Option Expr) := do
  let comparison := match sign with
    | .nonneg => RealOrder.le b a
    | .positive => RealOrder.lt b a
    | .nonpos => RealOrder.le a b
    | .negative => RealOrder.lt a b
  let some proof ← proveCore comparison (depth + 1) | return none
  match sign with
  | .nonneg =>
    let proof : Q($b ≤ $a) := proof
    return some q(sub_nonneg.mpr $proof)
  | .positive =>
    let proof : Q($b < $a) := proof
    return some q(sub_pos.mpr $proof)
  | .nonpos =>
    let proof : Q($a ≤ $b) := proof
    return some q(sub_nonpos.mpr $proof)
  | .negative =>
    let proof : Q($a < $b) := proof
    return some q(sub_lt_zero.mpr $proof)

private partial def proveSign (goal : Expr) (sign : Sign) (source : Expr)
    (depth : Nat) : SearchM (Option Expr) := do
  let value ← reduceCoordinates source
  if value != source then
    if let some proof ← proveCore (signGoal sign value) (depth + 1) then return some proof
  let function := value.getAppFn
  let args := value.getAppArgs
  let head := function.constName?
  let mut rules : Array (Name × Array Expr) := #[]
  if head == some ``Neg.neg && args.size == 3 then
    let a : Q(ℝ) := args[2]!
    if ← canonical value q(-$a) 1 then
      rules := #[((match sign with
        | .nonneg => ``nonnegNeg | .nonpos => ``nonposNeg
        | .positive => ``positiveNeg | .negative => ``negativeNeg), #[a])]
  if args.size == 6 then
    let a : Q(ℝ) := args[4]!
    let b : Q(ℝ) := args[5]!
    let mut names : Array Name := #[]
    if head == some ``HAdd.hAdd && (← canonical value q($a + $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegAdd] | .nonpos => #[``nonposAdd]
        | .positive => #[``positiveAddLeft, ``positiveAddRight]
        | .negative => #[``negativeAddLeft, ``negativeAddRight]
    if head == some ``HSub.hSub && (← canonical value q($a - $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegSub] | .nonpos => #[``nonposSub]
        | .positive => #[``positiveSubLeft, ``positiveSubRight]
        | .negative => #[``negativeSubLeft, ``negativeSubRight]
      -- Try simple operand signs, then compare the operands before broadening
      -- either operand's search to scoped facts and ranges.
      if (← read).comparisonSearch == .full then
        for name in names do
          if let some proof ← withComparisonSearch .direct (rule goal name #[a, b] depth) then
            return some proof
      if let some proof ← proveDifferenceSign sign a b depth then return some proof
    if (head == some ``HMul.hMul && (← canonical value q($a * $b) 2)) ||
        (head == some ``HSMul.hSMul && (← canonical value q($a • $b) 2)) then
      names := match sign with
        | .nonneg => #[``nonnegMul, ``nonnegMulNegative]
        | .nonpos => #[``nonposMulLeft, ``nonposMulRight]
        | .positive => #[``positiveMul, ``positiveMulNegative]
        | .negative => #[``negativeMulLeft, ``negativeMulRight]
    if head == some ``HDiv.hDiv && (← canonical value q($a / $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegDiv, ``nonnegDivNegative]
        | .nonpos => #[``nonposDivLeft, ``nonposDivRight]
        | .positive => #[``positiveDiv, ``positiveDivNegative]
        | .negative => #[``negativeDivLeft, ``negativeDivRight]
    rules := rules ++ names.map (fun name => (name, (#[a, b] : Array Expr)))
    if head == some ``HPow.hPow && (← canonical value q($a ^ (2 : ℕ)) 2) &&
        (← isDefEq args[5]! q((2 : ℕ))) then
      if sign == .nonneg then rules := rules.push (``nonnegSquare, #[a])
      if sign == .positive then rules := rules.push (``positiveSquare, #[a])
  if head == some ``Inv.inv && args.size == 3 then
    let a : Q(ℝ) := args[2]!
    if ← canonical value q($a⁻¹) 1 then
      rules := rules.push ((match sign with
        | .nonneg => ``nonnegInv | .nonpos => ``nonposInv
        | .positive => ``positiveInv | .negative => ``negativeInv), #[a])
  if head == some ``abs && args.size == 4 then
    let a : Q(ℝ) := args[3]!
    if ← canonical value q(|$a|) 1 then
      if sign == .nonneg then rules := rules.push (``nonnegAbs, #[a])
      if sign == .positive then rules := rules.push (``positiveAbs, #[a])
  if head == some ``PosPart.posPart && args.size == 3 then
    let a : Q(ℝ) := args[2]!
    if ← canonical value q($a⁺) 1 then
      if sign == .nonneg then rules := rules.push (``nonnegPosPart, #[a])
      if sign == .positive then rules := rules.push (``positivePosPart, #[a])
  if args.size == 4 then
    let a : Q(ℝ) := args[2]!
    let b : Q(ℝ) := args[3]!
    let mut names : Array Name := #[]
    if head == some ``Max.max && (← canonical value q(max $a $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegMaxLeft, ``nonnegMaxRight]
        | .nonpos => #[``nonposMax]
        | .positive => #[``positiveMaxLeft, ``positiveMaxRight]
        | .negative => #[``negativeMax]
    if head == some ``Min.min && (← canonical value q(min $a $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegMin]
        | .nonpos => #[``nonposMinLeft, ``nonposMinRight]
        | .positive => #[``positiveMin]
        | .negative => #[``negativeMinLeft, ``negativeMinRight]
    rules := rules ++ names.map (fun name => (name, (#[a, b] : Array Expr)))
  if head == some ``Real.exp && args.size == 1 then
    if sign == .nonneg then rules := rules.push (``nonnegExp, #[args[0]!])
    if sign == .positive then rules := rules.push (``positiveExp, #[args[0]!])
  if head == some ``Real.sqrt && args.size == 1 then
    if sign == .nonneg then rules := rules.push (``nonnegSqrt, #[args[0]!])
    if sign == .positive then rules := rules.push (``positiveSqrt, #[args[0]!])
  if head == some ``Finset.sum && args.size == 5 then
    if sign == .nonneg then
      rules := rules ++ #[( ``nonnegEmptySum, #[args[3]!, args[4]!]),
        (``nonnegSum, #[args[3]!, args[4]!])]
    if sign == .nonpos then
      rules := rules ++ #[( ``nonposEmptySum, #[args[3]!, args[4]!]),
        (``nonposSum, #[args[3]!, args[4]!])]
  for (name, operands) in rules do
    if let some proof ← rule goal name operands depth then return some proof
  if sign == .nonneg || sign == .nonpos then
    -- Let the original nonstrict goal drive the comparison search. Its strict
    -- variant can still use the structural rules and supplied evidence.
    return ← withComparisonSearch .disabled <|
      rule goal (if sign == .nonneg then ``weakenPositive else ``weakenNegative) #[value] depth
  return none

end

private def proveWithContext? (goal : Expr) (facts : Array Expr)
    (extra : Expr → MetaM (Option Expr)) (maxSteps : Nat) (spend? : Option (MetaM Bool))
    (rules : RuleProvider) (ranges : Option RangeProvider) : MetaM (Option Expr) := do
  let saved ← saveState
  let result : Except Unit Expr ← tryCatchRuntimeEx
    (State.withIsolatedMVars do
      try
        unless (← isProp goal) && (← Morew.Elab.Evidence.complete goal) do return .error ()
        for fact in facts do
          unless (← isProp (← inferType fact)) && (← Morew.Elab.Evidence.complete fact) do
            return .error ()
        let context ← readThe Core.Context
        let localLimit := (← IO.getNumHeartbeats) - context.initHeartbeats + 2_000_000
        let limit := if context.maxHeartbeats == 0 then localLimit
          else min context.maxHeartbeats localLimit
        withTheReader Core.Context (fun context => { context with maxHeartbeats := limit }) do
          let some proof ← ((proveCore goal 0).run { facts, extra, spend?, rules, ranges }).run' maxSteps
            | return .error ()
          let proof ← instantiateMVars proof
          unless (← Morew.Elab.Evidence.complete proof) &&
              (← isDefEq (← inferType proof) goal) do return .error ()
          checkWithKernel proof
          return .ok proof
      catch exception =>
        if exception.isInterrupt || exception.isMaxRecDepth || exception.isMaxHeartbeat then
          throw exception
        return .error ())
    fun exception => do
      saved.restore
      setEnv saved.core.env
      if exception.isMaxHeartbeat then
        Core.checkMaxHeartbeats "DCP domain evidence"
        return .error ()
      if exception.isMaxRecDepth then return .error ()
      throw exception
  return result.toOption

/-- Prove a supplied domain or sign obligation using bounded structural rules.
Facts must be complete proofs; atom ranges must already be lifted to the supplied
domain. Search shares `maxSteps` across fact matching and recursive obligations,
uses at most 64 nested obligations and 2,000,000 internal heartbeats, and preserves
caller metavariables. The optional evidence callback is checked like every other
proof. `spend?`, when supplied, also charges each search step to the caller's budget.
Additional `rules` share recursive search, cycle detection, and the same budget. -/
def proveWithRanges? (goal : Expr) (facts : Array Expr := #[])
    (extra : Expr → MetaM (Option Expr) := fun _ => pure none)
    (maxSteps : Nat := 4096) (spend? : Option (MetaM Bool) := none)
    (rules : RuleProvider := fun _ _ _ => pure none)
    (ranges : RangeProvider := fun _ _ _ => pure none) : MetaM (Option Expr) :=
  proveWithContext? goal facts extra maxSteps spend? rules (some ranges)

/-- Prove a supplied domain or sign obligation with the standard bounded search.
Additional rules share recursive search, cycle detection, and the same budget. -/
def prove? (goal : Expr) (facts : Array Expr := #[])
    (extra : Expr → MetaM (Option Expr) := fun _ => pure none)
    (maxSteps : Nat := 4096) (spend? : Option (MetaM Bool) := none)
    (rules : RuleProvider := fun _ _ _ => pure none) : MetaM (Option Expr) :=
  proveWithContext? goal facts extra maxSteps spend? rules none

end Morew.Elab.DCP.Evidence
