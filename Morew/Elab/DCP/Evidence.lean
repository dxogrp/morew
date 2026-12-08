/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Evidence.Rules
public import Morew.Elab.Evidence
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith

public meta import Morew.Elab.Finite
public meta import Morew.Elab.RealOrder

/-! Bounded proof search for supplied DCP domains and elementary signs.
Only local or supplied facts, structural domain membership, and explicit real
arithmetic rules are used. The caller supplies already justified atom ranges. -/

public meta section

namespace Morew.Elab.DCP.Evidence

open Lean Lean.Meta Qq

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

-- Give the focused shortcut a share of the remaining budget so scoped search can follow it.
private def tryFocusedComparison (goal : Expr) (action : SearchM (Option Expr)) :
    SearchM (Option Expr) := do
  let remaining ← get
  let steps := min 128 (remaining / 2)
  let context ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - context.initHeartbeats
  let heartbeats := (context.maxHeartbeats - elapsed) / 4
  if steps == 0 || heartbeats == 0 then return none
  set steps
  let result ← attempt goal <| tryCatchRuntimeEx
    (withTheReader Core.Context (fun context => { context with maxHeartbeats := elapsed + heartbeats })
      action)
    fun exception => do
      unless exception.isMaxHeartbeat do throw exception
      Core.checkMaxHeartbeats "DCP domain evidence"
      return none
  -- Restore the reserved steps. The shortcut's consumed steps remain charged.
  modify (· + (remaining - steps))
  return result

private inductive Sign where
  | nonneg | nonpos | positive | negative
  deriving BEq

private structure OrderGoal where
  left : Expr
  right : Expr
  strict : Bool

private def OrderGoal.expr (goal : OrderGoal) : Expr :=
  let left : Q(ℝ) := goal.left
  let right : Q(ℝ) := goal.right
  if goal.strict then RealOrder.lt left right else RealOrder.le left right

private def OrderGoal.endpoint (goal : OrderGoal) (left : Bool) : Expr :=
  if left then goal.left else goal.right

private def OrderGoal.replace (goal : OrderGoal) (left : Bool) (value : Expr) : OrderGoal :=
  if left then { goal with left := value } else { goal with right := value }

private def OrderGoal.ofSign (sign : Sign) (value : Expr) : OrderGoal :=
  let zero : Q(ℝ) := q(0)
  match sign with
  | .nonneg => ⟨zero, value, false⟩
  | .nonpos => ⟨value, zero, false⟩
  | .positive => ⟨zero, value, true⟩
  | .negative => ⟨value, zero, true⟩

private def signGoal (sign : Sign) (value : Expr) : Expr :=
  (OrderGoal.ofSign sign value).expr

private def signView? (goal : Expr) : MetaM (Option (Sign × Expr)) := do
  let args := goal.getAppArgs
  let strict := goal.isAppOfArity ``LT.lt 4
  unless strict || goal.isAppOfArity ``LE.le 4 do return none
  unless ← isDefEq args[0]! q(ℝ) do return none
  if ← isDefEq args[2]! q((0 : ℝ)) then
    let sign := if strict then Sign.positive else Sign.nonneg
    if ← isDefEq goal (signGoal sign args[3]!) then return some (sign, args[3]!)
  if ← isDefEq args[3]! q((0 : ℝ)) then
    let sign := if strict then Sign.negative else Sign.nonpos
    if ← isDefEq goal (signGoal sign args[2]!) then return some (sign, args[2]!)
  return none

private def canonical (source expected : Expr) (operands : Nat) : MetaM Bool := do
  return (← Expr.operationPrefixMismatch? source expected operands).isNone

/-- Reduce a literal coordinate of an explicitly constructed vector, preserving
named mathematical operations in the selected coordinate. Symbolic indices and
arbitrary vector functions remain unchanged. -/
private partial def reduceCoordinates [Monad m] [MonadLiftT MetaM m]
    (expression : Expr) (charge : m Bool := pure true) : m Expr := do
  let expression ← Expr.reduceStructure expression (preserveLets := true)
  let args := expression.getAppArgs
  if expression.isAppOfArity ``Matrix.vecCons 5 then
    unless ← charge do return expression
    let some index ← getNatValue? (← whnf (← mkAppM ``Fin.val #[args[4]!]))
      | return expression
    if index == 0 then return ← reduceCoordinates args[2]! charge
    let tailIndex ← mkAppM ``Fin.ofNat #[args[1]!, mkNatLit (index - 1)]
    return ← reduceCoordinates (mkApp args[3]! tailIndex) charge
  return expression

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

private def realComparison? (proposition : Expr) : MetaM (Option Expr) := do
  let proposition ← Expr.reduceStructure proposition
  let args := proposition.getAppArgs
  if proposition.isAppOfArity ``Eq 3 then
    unless ← isDefEq args[0]! q(ℝ) do return none
    return some proposition
  let greater := proposition.isAppOfArity ``GT.gt 4
  let greaterEqual := proposition.isAppOfArity ``GE.ge 4
  let strict := greater || proposition.isAppOfArity ``LT.lt 4
  unless strict || greaterEqual || proposition.isAppOfArity ``LE.le 4 do return none
  unless ← isDefEq args[0]! q(ℝ) do return none
  let reversed := greater || greaterEqual
  let left : Q(ℝ) := args[if reversed then 3 else 2]!
  let right : Q(ℝ) := args[if reversed then 2 else 3]!
  let expected := if strict then RealOrder.lt left right else RealOrder.le left right
  unless ← isDefEq proposition expected do return none
  return some expected

-- Reduce fixed coordinates after specialization. A coordinate can occur in an
-- arithmetic operand, or be applied to another index in a matrix literal.
private def reduceLinearCoordinates (expression : Expr) : SearchM Expr := do
  let expression ← reduceCoordinates expression spend
  if (expression.find? (·.isConstOf ``Matrix.vecCons)).isNone then return expression
  let (result, _) ← transformWithCache expression {} (skipInstances := true) (pre := fun term => do
    unless ← spend do return .done term
    if term.isAppOf ``Matrix.vecCons then
      let args := term.getAppArgs
      if args.size ≥ 5 then
        let coordinate := mkAppN term.getAppFn (args.extract 0 5)
        let reduced ← reduceCoordinates coordinate spend
        if reduced != coordinate then
          return .visit (← Expr.reduceStructure (mkAppN reduced (args.extract 5 args.size)))
    return .continue)
  return result

-- Apply only to a comparison already checked by `realComparison?`.
private def reduceComparisonCoordinates (comparison : Expr) : SearchM Expr := do
  let args := comparison.getAppArgs
  let leftIndex := args.size - 2
  let rightIndex := args.size - 1
  let left ← reduceLinearCoordinates args[leftIndex]!
  let right ← reduceLinearCoordinates args[rightIndex]!
  return mkAppN comparison.getAppFn ((args.set! leftIndex left).set! rightIndex right)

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

mutual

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
    -- Try structural rules before unrestricted fact matching unfolds unrelated
    -- real-valued expressions. Such comparisons can exhaust the whole allowance.
    if let some proof ← attempt goal <| proveStructural goal depth then return some proof
    let rules := (← read).rules
    if let some proof ← attempt goal <| controlAt MetaM fun run =>
        rules goal (fun premise => run (proveCore premise (depth + 1))) (fun fact => run do
          unless (← isProp (← inferType fact)) &&
              (← Morew.Elab.Evidence.complete fact) do return none
          fromFact goal fact depth .default) then
      return some proof
    for fact in facts do
      if let some proof ← fromFact goal fact depth .default then return some proof
    if (← read).comparisonSearch == .disabled then return none
    return ← proveLinear goal facts depth

-- Complete a scoped comparison using the existing premise solver. Its remaining
-- non-proof arguments may only come from relevant expressions or the current scope.
private partial def completeLinearFact (fact : ScopedFact) (arguments : Array Expr)
    (known : ExprSet) (depth : Nat) : SearchM (Option Expr) := do
  if depth ≥ 64 || !(← spend) then return none
  let some comparison ← realComparison? (← inferType fact.proof) | return none
  if let some proof ← attemptProof none do
      let some proof ← solveArguments comparison fact depth | return none
      let comparison ← reduceComparisonCoordinates (← instantiateMVars comparison)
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

private partial def collectLinearFacts (proof : Expr) (arguments : Array Expr)
    (depth : Nat) (mode : FactMode := .scoped) (initialKnown : ExprSet := {}) :
    SearchM (Array Expr) := do
  let mut result := #[]
  let mut known := initialKnown
  repeat
    let some comparison ← visitFact (mkConst ``True) { proof } mode
        (fun fact => completeLinearFact fact arguments known depth)
        (requireGoal := false) | break
    known := known.insert (← inferType comparison)
    result := result.push comparison
  return result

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
      let extra ← collectLinearFacts fact arguments (depth + 1)
      let extra ← extra.filterM fun proof => return !known.contains (← inferType proof)
      if extra.isEmpty then return none
      withReader (fun context => { context with facts := context.facts ++ extra }) do
        let facts := facts ++ extra
        if let some proof ← tryLinearArithmetic goal facts then return some proof
        linearWithRanges goal facts arguments (depth + 1))

private partial def proveLinear (goal : Expr) (facts : Array Expr)
    (depth : Nat) : SearchM (Option Expr) := do
  let some goal ← realComparison? goal | return none
  let goal ← reduceComparisonCoordinates goal
  let mut comparisons := #[]
  if (← read).comparisonSearch == .direct then
    -- Speculative checks combine scalar facts from the given proofs and explicit conjunctions.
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
  let mut known : ExprSet := {}
  let mut sources := #[goal]
  for fact in facts do
    let direct ← collectLinearFacts fact #[] depth .complete known
    for comparison in direct do
      let type ← inferType comparison
      known := known.insert type
      sources := sources.push type
    comparisons := comparisons ++ direct
  if let some proof ← tryLinearArithmetic goal comparisons then return some proof
  if goal.isAppOfArity ``LE.le 4 || goal.isAppOfArity ``LT.lt 4 then
    -- Keep zero-sided goals on the sign path, which already picks their nonzero side.
    if (← signView? goal).isNone then
      let args := goal.getAppArgs
      let target : OrderGoal := ⟨args[2]!, args[3]!, goal.isAppOf ``LT.lt⟩
      let priority (e : Expr) : Nat :=
        if !e.hasFVar then 0 else if e.isApp || e.isProj then 2 else 1
      let left := priority target.left
      let right := priority target.right
      let sides := if left ≥ right then #[true, false] else #[false, true]
      let sides := sides.filter fun side => (if side then left else right) > 0
      unless sides.isEmpty do
        if let some proof ← tryFocusedComparison target.expr
            (proveOrderThroughBound target facts sides depth) then return some proof
  for declaration in ← getLCtx do
    unless ← spend do break
    unless declaration.isImplementationDetail || (← isProp declaration.type) do
      sources := sources.push declaration.toExpr
  let mut seen : ExprSet := {}
  let mut arguments := #[]
  let mut first := true
  -- A specialized fact can expose another index, such as `j 0`, that unlocks
  -- a different quantified fact. Retry only after obtaining new arguments.
  while !sources.isEmpty do
    let (visited, candidates) ← linearArguments sources seen arguments
    -- Try ranges before another specialization pass. A family can keep
    -- exposing fresh index terms even when current facts and ranges suffice.
    if let some proof ← linearWithRanges goal comparisons candidates depth then return some proof
    if !first && candidates.size == arguments.size then break
    first := false
    seen := visited
    arguments := candidates
    sources := #[]
    for fact in facts do
      let specialized ← collectLinearFacts fact arguments depth .scoped known
      for comparison in specialized do
        let type ← inferType comparison
        known := known.insert type
        sources := sources.push type
      comparisons := comparisons ++ specialized
    unless sources.isEmpty do
      if let some proof ← tryLinearArithmetic goal comparisons then return some proof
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
    (accept : ScopedFact → SearchM (Option Expr)) (requireGoal : Bool := true) :
    SearchM (Option Expr) := do
  unless ← spend do return none
  let expected := if requireGoal then some goal else none
  if let some result ← attemptProof expected (accept fact) then
    return some result
  let originalType ← inferType fact.proof
  if !requireGoal && originalType.isAppOf ``Membership.mem then
    let simplified ← simp originalType (← membershipContext)
    if simplified.1.expr != originalType then
      return ← visitFact goal { fact with proof := ← simplified.1.mkEqMP fact.proof }
        mode accept requireGoal
    let reduced ← reduceMembership originalType
    if reduced != originalType then
      let proof ← mkAppOptM ``id #[some reduced, some fact.proof]
      return ← visitFact goal { fact with proof } mode accept requireGoal
  let type ← whnf originalType
  if mode == .scoped then
    if let .forallE _ domain _ _ := type then
      let argument ← mkFreshExprMVar domain
      return ← visitFact goal (fact.apply argument) mode accept requireGoal
  if type.isAppOfArity ``And 2 then
    for name in #[``And.left, ``And.right] do
      if let some result ← attemptProof expected do
          visitFact goal { fact with proof := ← mkAppM name #[fact.proof] }
            mode accept requireGoal then
        return some result
  if requireGoal && mode == .scoped && type.isConstOf ``False then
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

private partial def proveOrderThroughEquality (goal : OrderGoal) (left : Bool)
    (comparison : Expr) (fact : ScopedFact) (depth : Nat) : SearchM (Option Expr) := do
  for eqLeft in #[true, false] do
    if let some result ← attempt goal.expr do
        let args := comparison.getAppArgs
        unless ← withReducible (isDefEq (goal.endpoint left) args[if eqLeft then 1 else 2]!) do
          return none
        let some proof ← solveArguments comparison fact depth | return none
        let comparison ← instantiateMVars comparison
        let bound := comparison.getAppArgs[if eqLeft then 2 else 1]!
        let some margin ← proveCore (goal.replace left bound).expr (depth + 1) | return none
        let proof ← if eqLeft then mkAppM ``Eq.symm #[proof] else pure proof
        let predicate ← withLocalDeclD `a q(ℝ) fun a =>
          mkLambdaFVars #[a] (goal.replace left a).expr
        let equality ← mkAppM ``congrArg #[predicate, proof]
        return some (← mkAppM ``Eq.mp #[equality, margin]) then
      return some result
  return none

-- Match a goal endpoint before solving a scoped fact's premises. Only the
-- other endpoint comparison remains, with no new scoped comparison search.
private partial def proveOrderThroughBound (goal : OrderGoal) (facts : Array Expr)
    (sides : Array Bool) (depth : Nat) : SearchM (Option Expr) := do
  if sides.isEmpty || (← read).comparisonSearch != .full then return none
  -- A candidate may use direct comparisons without starting another scoped search.
  withComparisonSearch .direct do
    let expected := goal.expr
    for left in sides do
      for proof in facts do
        if let some result ← attempt expected <|
            visitFact expected { proof } .scoped (requireGoal := false) fun fact => do
              let some comparison ← realComparison? (← inferType fact.proof) | return none
              if comparison.isAppOf ``Eq then
                return ← proveOrderThroughEquality goal left comparison fact depth
              let args := comparison.getAppArgs
              unless ← withReducible (isDefEq (goal.endpoint left) args[if left then 2 else 3]!) do
                return none
              let some proof ← solveArguments comparison fact depth | return none
              let comparison ← instantiateMVars comparison
              let bound := comparison.getAppArgs[if left then 3 else 2]!
              let strictComparison := comparison.isAppOf ``LT.lt
              let residual := { goal.replace left bound with strict := goal.strict && !strictComparison }
              let some margin ← proveCore residual.expr (depth + 1) | return none
              let result ← RealOrder.withInstances do
                let proof ← mkAppOptM ``id #[some comparison, some proof]
                let proof ← if strictComparison && !goal.strict then
                    mkAppM ``le_of_lt #[proof]
                  else pure proof
                let trans := if !goal.strict then ``le_trans
                  else if left == strictComparison then ``lt_of_lt_of_le else ``lt_of_le_of_lt
                mkAppM trans (if left then #[proof, margin] else #[margin, proof])
              return some result then
          return some result
    return none

private partial def proveSignThroughBound (sign : Sign) (value : Expr)
    (depth : Nat) : SearchM (Option Expr) := do
  unless (← read).comparisonSearch == .full do return none
  let left := sign == .nonpos || sign == .negative
  proveOrderThroughBound (OrderGoal.ofSign sign value) (← availableFacts) #[left] depth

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
  if value.isApp && (function.isFVar || function.isProj) || value.isProj then
    if let some proof ← proveSignThroughBound sign value depth then return some proof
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
      if let some proof ← proveSignThroughBound sign value depth then return some proof
      names := match sign with
        | .nonneg => #[``nonnegAdd] | .nonpos => #[``nonposAdd]
        | .positive => #[``positiveAddLeft, ``positiveAddRight]
        | .negative => #[``negativeAddLeft, ``negativeAddRight]
    if head == some ``HSub.hSub && (← canonical value q($a - $b) 2) then
      if let some proof ← proveSignThroughBound sign value depth then return some proof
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
