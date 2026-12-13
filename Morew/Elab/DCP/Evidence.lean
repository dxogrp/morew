/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atoms.Risk
public import Morew.Elab.DCP.Evidence.Rules
public import Morew.Elab.Evidence
public import Mathlib.Data.Fin.VecNotation

public meta import Morew.Elab.DCP.Evidence.DomainFacts
public meta import Morew.Elab.DCP.Normalize
public meta import Morew.Elab.DCP.Evidence.Matrix
public meta import Morew.Elab.DCP.Evidence.Bounds
public meta import Morew.Elab.Finite

/-! Discharge typed obligations from a fixed domain, scoped hypotheses and
proved child ranges. Comparison edges are never derived from unchecked rows. -/

public meta section

namespace Morew.Elab.DCP.Evidence

open Lean Lean.Meta Qq Comparison Search

private def contextualFacts (goal : Expr) : SearchM Facts := do
  let mut index := (← read).index
  for proof in ← DomainFacts.select goal do
    index ← index.add proof
  return index

-- A complete checked proposition is the only result allowed to cross a binder.
private def withFreshProofs (action : SearchM (Option Expr)) : SearchM (Option Expr) := do
  let proven := (← get).proven
  let unavailable := (← get).unavailable
  modify fun state => { state with proven := {}, unavailable := {} }
  try action finally modify fun state => { state with proven, unavailable }

private def enter (goal binding : Expr) (action : SearchM (Option Expr)) :
    SearchM (Option Expr) := withFreshProofs do
  let ctx ← read
  if goal.isAppOfArity ``Set.MapsTo 5 then
    return ← withReader (fun ctx => { ctx with
      evaluation? := some (binding, goal.getAppArgs[3]!), membership? := none }) action
  let type ← inferType binding
  unless ← isProp type do return ← action
  if let (some (point, domain), none) := (ctx.evaluation?, ctx.membership?) then
    if ← isDefEq type (← mkAppM ``Set.Mem #[domain, point]) then
      let index ← if ctx.domainFacts?.any (·.domain == domain) then pure ctx.index
        else ctx.index.add binding
      let index ← index.withRanges point domain binding ctx.ranges
      return ← withReader (fun ctx => { ctx with membership? := some binding, index }) action
  let index ← ctx.index.add binding
  withReader (fun ctx => { ctx with index }) action

private def comparisonProof (proofs : Array Expr) (goal : Expr) : SearchM (Option Expr) := do
  if proofs.isEmpty then return none
  let ctx ← read
  let refused ← IO.mkRef false
  let charge := fun count => do
    for _ in [:count] do
      unless ← ctx.charge do
        refused.set true
        throwError "DCP bound limit reached"
  try
    let graph ← Bounds.build proofs charge
    return ← Bounds.prove? graph goal
  catch error =>
    if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat || !(← refused.get) then
      throw error
    modify fun s => { s with exhausted := true }
    return none

mutual

private partial def proveCore (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  unless (← withinDepth depth) && (← spend) do return none
  let goal ← instantiateMVars goal
  let ctx ← read
  if goal.hasMVar then return none
  if ctx.active.contains goal then
    modify fun state => { state with cycles := state.cycles + 1 }
    return none
  if let some proof := ctx.index.exact[goal]? then return some proof
  if let some proof := (← get).proven[goal]? then return some proof
  if (← get).unavailable.contains goal then return none
  let cycles := (← get).cycles
  let some proof ← proveFresh goal depth | do
    -- Unlike proofs, a failed search has no declarations to roll back.
    -- Only reuse it if neither a cycle nor a resource limit cut it short.
    modify fun state =>
      if state.cycles != cycles || state.exhausted || state.splitSkipped || state.depthLimited then state
      else { state with unavailable := state.unavailable.insert goal }
    return none
  let proof ← instantiateMVars proof
  unless proof.hasMVar do
    modify fun state => { state with proven := state.proven.insert goal proof }
  return some proof

private partial def proveFresh (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  let ctx ← read
  withReader (fun ctx => { ctx with active := ctx.active.insert goal }) do
    let shape ← predicateShape goal
    if let some cmp ← realComparison? shape then
      let cmp ← normalizeComparisonOperands cmp spend
      let index ← contextualFacts cmp
      if let some proof := index.exact[cmp]? then return some proof
      if let some proof ← proveNumeric cmp then return some proof
      let sign? ← signView? cmp
      if let some (sign, value) := sign? then
        if let some proof ← knownSum index sign value then return some proof
      let proofs ← index.atOperands cmp
      if let some proof ← comparisonProof proofs cmp then return some proof
      -- A signed sum may be given directly as a lower or upper bound
      -- on one of its summands, including a projected coordinate.
      if let some (sign, value) := sign? then
        if value.isAppOfArity ``HAdd.hAdd 6 then
          let a : Q(ℝ) := value.getAppArgs[4]!
          let b : Q(ℝ) := value.appArg!
          if ← canonical value q($a + $b) 2 then
            for (term, offset, left) in #[(a, b, false), (b, a, true)] do
              let bound := OrderGoal.ofShiftedSign sign term offset
              let key := comparisonTermKey bound.expr
              for proof in proofs do
                let type ← inferType proof
                if comparisonTermKey type == key then
                  if ← isDefEq type bound.expr then
                    return some (← sign.proveShifted term offset left proof)
      if let some proof ← proveStructural cmp depth then return some proof
      -- Only the arithmetic leaves of this expression can contribute signs.
      -- These witnesses are local to the parent, never exported as guards.
      let mut augmented := proofs
      for term in ← connectedTerms cmp do
        if !term.isApp || (comparisonEndpoints cmp).contains term then continue
        unless ← isDefEq (← inferType term) q(ℝ) do continue
        for sign in #[Sign.positive, .nonneg, .negative, .nonpos] do
          let premise := signGoal sign term
          if let some proof ← proveCore premise (depth + 1) then
            augmented := augmented.push proof
            break
      if augmented.size == proofs.size then return none
      return ← comparisonProof augmented cmp
    let index ← contextualFacts shape
    if let some proof ← index.direct? shape then return some proof
    if shape.isAppOf ``Matrix.PosDef || shape.isAppOf ``Matrix.IsSymm then
      for key in #[``Matrix.PosSemidef, ``Matrix.PosDef] do
        if key == ``Matrix.PosDef && shape.isAppOf ``Matrix.PosDef then continue
        for template in index.templates[key]?.getD #[] do
          unless ← spend do return none
          if let some proof ← attempt goal do
              for proof in ← matrixPremises shape template index.memberships do
                let some (bound, margin?) ← matrixImplication? shape (← inferType proof) { proof }
                  | continue
                if let some margin := margin? then
                  if let some (point, _) := ctx.evaluation? then
                    if ← Expr.depends point margin then continue
                if let some result ← solveArguments goal bound depth then return some result
              return none then return some proof
    proveStructural shape depth

-- Recover the parameters and algebra of a polymorphic matrix theorem from the
-- exact target, leaving its premises to ordinary bounded search.
private partial def matrixRule (goal : Expr) (name : Name) (depth : Nat) :
    SearchM (Option Expr) :=
  attempt goal do
    unless ← spend do return none
    let proof ← mkFreshExprMVar goal
    let rule ← mkConstWithFreshMVarLevels name
    -- A certified affine map can present matrix arithmetic through the
    -- canonical pointwise instances instead of Matrix's instance wrappers.
    let pending ← proof.mvarId!.apply rule
    solveArguments goal { proof, pending := pending.toArray.map mkMVar } depth

private partial def proveStructural (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  if goal.isAppOfArity ``LT.lt 4 then
    let args := goal.getAppArgs
    if args[0]!.isConstOf ``Nat && (← getNatValue? args[2]!) == some 0 then
      if let some proof ← attempt goal do
          unless ← spend do return none
          return some (← mkAppOptM ``Fin.pos' #[some args[3]!, none]) then
        return some proof
      if let some proof ← rule goal ``Nat.pos_of_ne_zero #[] depth then return some proof
  if goal.isAppOf ``Matrix.IsSymm then
    let matrix ← Normalize.structural goal.appArg!
    for name in Morew.Elab.Evidence.MatrixRules.structuralRules matrix do
      if let some proof ← matrixRule goal name depth then return some proof
    return ← rule goal ``isSymmOfPosSemidef #[matrix] depth
  if goal.isAppOf ``Matrix.PosDef then
    let matrix ← Normalize.structural goal.appArg!
    unless matrix.isAppOf ``OfNat.ofNat do return none
    let some n ← Expr.squareRealMatrixDimension? (← inferType matrix) | return none
    let n : Q(ℕ) := n
    unless ← isDefEq matrix q(1 : Matrix (Fin $n) (Fin $n) ℝ) do return none
    return ← matrixRule goal ``Matrix.PosDef.one depth
  if goal.isAppOf ``Matrix.PosSemidef then
    let matrix ← Normalize.structural goal.appArg!
    if matrix.isAppOf ``Neg.neg then
      let mut theorems : SimpTheorems := {}
      for name in #[``neg_neg, ``neg_zero] do
        theorems ← theorems.addConst name
      let context ← Simp.mkContext (simpTheorems := #[theorems])
      let (simplified, _) ← simp goal context
      if simplified.expr != goal then
        let some proof ← proveCore simplified.expr (depth + 1) | return none
        return some (← simplified.mkEqMPR proof)
    if matrix.isAppOfArity ``Matrix.diagonal 5 then
      let args := matrix.getAppArgs
      if let some proof ← rule goal ``posSemidefDiagonal #[args[2]!, args[4]!] depth then
        return some proof
    if let some proof ← rule goal ``posSemidefZero #[] depth then return some proof
    if let some proof ← rule goal ``posSemidefEmpty #[matrix] depth then return some proof
    return ← matrixRule goal ``Matrix.PosDef.posSemidef depth
  if goal.isAppOf ``Membership.mem then
    let simplified ← simp goal (← membershipContext)
    if simplified.1.expr != goal then
      if let some proof ← proveCore simplified.1.expr (depth + 1) then
        return some (← simplified.1.mkEqMPR proof)
    let reduced ← reduceMembership goal
    if reduced != goal then
      if let some proof ← proveCore reduced (depth + 1) then return some proof
  -- Unfolding the real order can expand a shared sum before sign analysis.
  let reduced ← if goal.isAppOf ``Ne || (OrderGoal.ofComparison? goal).isSome then
      pure goal
    else whnf goal
  if reduced.isConstOf ``True then return some (mkConst ``True.intro)
  if reduced.isAppOfArity ``And 2 then
    let args := reduced.getAppArgs
    let some left ← proveCore args[0]! (depth + 1) | return none
    let some right ← proveCore args[1]! (depth + 1) | return none
    return some (← mkAppM ``And.intro #[left, right])
  if let .forallE name type body info := reduced then
    let symbolic ← attempt goal <| withLocalDecl name info type fun binding => do
      let target := body.instantiate1 binding
      if let some excluded ← proveFinsetMembership? type (negated := true) then
        let proof ← mkFalseElim target (mkApp excluded binding)
        return some (← mkLambdaFVars #[binding] proof)
      let some proof ← enter goal binding (proveCore target (depth + 1)) | return none
      return some (← mkLambdaFVars #[binding] proof)
    if symbolic.isSome || (← read).deferSplits then return symbolic
    -- Fixed Fin families have a complete, finite decomposition. No indices
    -- from the surrounding context are tried as candidate witnesses.
    let typeShape ← whnf type
    unless typeShape.isAppOfArity ``Fin 1 do return none
    let some n ← getNatValue? (← whnf typeShape.appArg!) | return none
    if let some remaining := (← read).remaining? then
      if n > (← remaining) then
        modify fun state => { state with splitSkipped := true }
        return none
    let mut values := #[]
    for k in [:n] do
      unless ← spend do return none
      let index ← mkAppM ``Fin.ofNat #[mkNatLit n, mkNatLit k]
      let some proof ← proveCore (body.instantiate1 index) (depth + 1) | return none
      values := values.push proof
    return some (← mkFiniteFamily (.lam name type body info) values)
  if reduced.isAppOfArity ``Eq 3 then
    let args := reduced.getAppArgs
    -- For repeated off-diagonal blocks the transpose equality is symmetry
    -- of the block itself. Use its guards and structural rules.
    if args[1]!.isAppOf ``Matrix.transpose then
      let block := args[1]!.appArg!
      if ← withReducible (isDefEq block args[2]!) then
        let symmetric ← mkAppM ``Matrix.IsSymm #[block]
        if let some proof ← proveCore symmetric (depth + 1) then return some proof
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
  proveNumeric goal

private partial def solveArguments (goal : Expr) (fact : ScopedFact)
    (depth : Nat) : SearchM (Option Expr) := do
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

private partial def rule (goal : Expr) (name : Name) (values : Array Expr)
    (depth : Nat) : SearchM (Option Expr) :=
  attempt goal do
    unless ← spend do return none
    let mut fact : ScopedFact := { proof := ← mkAppM name values }
    for _ in [:16] do
      let type ← inferType fact.proof
      -- A pending premise cannot be a real comparison. Comparing the arrow
      -- with the goal would unfold the order on the whole expression.
      unless type.isForall && (OrderGoal.ofComparison? goal).isSome do
        if ← isDefEq type goal then return ← solveArguments goal fact depth
      let .forallE _ domain _ _ ← whnf type | return none
      unless ← spend do return none
      let argument ← mkFreshExprMVar domain
      fact := fact.apply argument
    return none

private partial def extremumWitness (goal indexType : Expr) (operands : Array Expr)
    (name : Name) (sign : Sign) (depth : Nat) : SearchM (Option Expr) := do
  let shape ← whnf indexType
  if shape.isAppOfArity ``Fin 1 then
    if let some dimension ← getNatValue? (← whnf shape.appArg!) then
      let enough : Bool ← match (← read).remaining? with
        | some remaining => pure (decide (dimension ≤ (← remaining)))
        | none => pure true
      if enough then
        let mut candidates := #[]
        for k in [:dimension] do
          unless ← spend do return none
          let i ← mkAppM ``Fin.ofNat #[mkNatLit dimension, mkNatLit k]
          let membership ← mkAppM ``Membership.mem #[operands[0]!, i]
          let some included ← proveFinsetMembership? membership | continue
          let args := operands ++ #[i, included]
          -- Test a numerical baseline before searching for signs of variable terms.
          let term ← reduceCoordinates (mkApp operands[2]! i)
          if let some proof ← attempt goal do
              let some signed ← proveNumeric (signGoal sign term) | return none
              return some (← mkAppM name (args.push signed)) then
            return some proof
          candidates := candidates.push args
        for args in candidates do
          if let some proof ← rule goal name args depth then return some proof
  return none

private partial def proveSign (goal : Expr) (sign : Sign) (source : Expr)
    (depth : Nat) : SearchM (Option Expr) := do
  let value ← reduceCoordinates source
  if value != source then
    if let some proof ← proveCore (signGoal sign value) (depth + 1) then return some proof
  if let some proof ← proveLiteralCoordinateSign goal sign value then return some proof
  let mut rules ← simpleSignRules sign value
  let args := value.getAppArgs
  let head := value.getAppFn.constName?
  if args.size == 6 && (head == some ``HAdd.hAdd || head == some ``HSub.hSub) then
    let a : Q(ℝ) := args[4]!
    let b : Q(ℝ) := args[5]!
    let mut names : Array Name := #[]
    if head == some ``HAdd.hAdd && (← canonical value q($a + $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegAdd] | .nonpos => #[``nonposAdd]
        | .positive => #[``positiveAddLeft, ``positiveAddRight]
        | .negative => #[``negativeAddLeft, ``negativeAddRight]
      if names.size == 2 then
        -- With identical summands the two rules have the same premises.
        if a == b then names := names.pop
        else
          -- Prefer a fixed summand for strictness. On a tie, try a single
          -- term before searching for strictness throughout a nested sum.
          let fixedLeft ← pointIndependent a
          let fixedRight ← pointIndependent b
          let rightFirst := if fixedLeft != fixedRight then fixedRight
            else a.isAppOf ``HAdd.hAdd && !b.isAppOf ``HAdd.hAdd
          if rightFirst then names := names.reverse
    if head == some ``HSub.hSub && (← canonical value q($a - $b) 2) then
      names := match sign with
        | .nonneg => #[``nonnegSub] | .nonpos => #[``nonposSub]
        | .positive => #[``positiveSubLeft, ``positiveSubRight]
        | .negative => #[``negativeSubLeft, ``negativeSubRight]
    rules := rules ++ names.map (fun name => (name, (#[a, b] : Array Expr)))
  if (head == some ``Finset.sup' || head == some ``Finset.inf') && args.size == 6 then
    let sup := head == some ``Finset.sup'
    let operands := args.extract 3 6
    let witness? := match sup, sign with
      | true, .nonneg => some ``nonnegSupOfMember
      | true, .positive => some ``positiveSupOfMember
      | false, .nonpos => some ``nonposInfOfMember
      | false, .negative => some ``negativeInfOfMember
      | _, _ => none
    let name := match sup, sign with
      | true, .nonneg => ``nonnegSup
      | true, .nonpos => ``nonposSup
      | true, .positive => ``positiveSup
      | true, .negative => ``negativeSup
      | false, .nonneg => ``nonnegInf
      | false, .nonpos => ``nonposInf
      | false, .positive => ``positiveInf
      | false, .negative => ``negativeInf
    let some witness := witness? | return ← rule goal name operands depth
    -- A membership proof supplies a specific index, even for an abstract
    -- support. Check the full premise in the rule before using its sign.
    for included in (← read).index.memberships do
      unless ← spend do return none
      let membership ← inferType included
      unless ← withReducible (isDefEq membership.appFn!.appArg! operands[0]!) do continue
      let args := operands ++ #[membership.appArg!, included]
      if let some proof ← rule goal witness args depth then return some proof
    let member := extremumWitness goal args[1]! operands witness sign depth
    -- A literal vector may contain a numerical witness. For a symbolic
    -- family, first try the uniform proof without enumerating the support.
    if operands[2]!.isAppOf ``Matrix.vecCons then
      if let some proof ← member then return some proof
      return ← rule goal name operands depth
    if let some proof ← rule goal name operands depth then return some proof
    if (← read).deferSplits then return none
    return ← member
  for (name, operands) in rules do
    if let some proof ← rule goal name operands depth then return some proof
  return none

end

/-- Check the obligation and its evidence in an isolated metavariable context. -/
def Search.prove (goal : Expr) (sources : Search.Context)
    (parameters? : Option Facts := none) : MetaM (Except Failure Expr) := do
  State.withIsolatedMVars do
    unless (← isProp goal) && (← Morew.Elab.Evidence.complete goal) do
      return .error .unavailable
    for fact in sources.facts do
      unless (← isProp (← inferType fact)) && (← Morew.Elab.Evidence.complete fact) do
        return .error .unavailable
    let action : SearchM (Option Expr) := do
      let index ← match parameters? with
        | none => collectFacts sources.facts
        | some parameters => sources.facts.foldlM (fun index proof => index.add proof) parameters
      withReader (fun ctx => { ctx with index }) (proveCore goal 0)
    let (proof?, state) ← (action.run sources).run {}
    if state.exhausted || (state.splitSkipped && proof?.isNone) then return .error .steps
    let some proof := proof? | return .error (if state.depthLimited then .depth else .unavailable)
    let proof ← instantiateMVars proof
    unless (← Morew.Elab.Evidence.complete proof) && (← isDefEq (← inferType proof) goal) do
      return .error .unavailable
    checkWithKernel proof
    return .ok proof

/-- Check a single obligation from complete hypotheses and the enclosing scope. -/
def prove? (goal : Expr) (facts : Array Expr := #[]) (maxSteps : Nat := 4096) :
    MetaM (Option Expr) := do
  let remaining ← IO.mkRef maxSteps
  let charge : MetaM Bool := do
    let n ← remaining.get
    if n == 0 then return false
    remaining.set (n - 1)
    return true
  return (← Search.prove goal { facts, charge, remaining? := some remaining.get }).toOption

end Morew.Elab.DCP.Evidence
