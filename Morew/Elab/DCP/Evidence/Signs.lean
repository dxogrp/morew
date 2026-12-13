/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atoms.Risk
public import Morew.Elab.DCP.Evidence.Rules
public meta import Morew.Elab.DCP.Evidence.Comparison
public meta import Morew.Elab.DCP.Evidence.Context

/-! Select sign obligations and prove numerical bounds, including literal coordinates. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Search

open Lean Lean.Meta Qq Comparison

-- Reduce closed arithmetic from the leaves upwards so the simplifier
-- reuses proofs for repeated operands. Keep direct evaluation for literals.
private def numericProof (goal : Expr) : MetaM Expr := do
  if let some (_, operands) := arithmeticApplication? goal then
    if operands.any (fun e => (arithmeticApplication? e).isSome) then
      let methods : Simp.Methods := {
        pre := fun e => do
          if (arithmeticApplication? e).isSome then return .continue
          return .done { expr := e }
        post := fun e => Mathlib.Meta.NormNum.tryNormNum (e := e) }
      let ctx ← Simp.mkContext (config := { zeta := false })
      let (result, _) ← Simp.main goal ctx (methods := methods)
      let some proof ← result.ofTrue | failure
      return proof
  let ⟨true, proof⟩ ← Mathlib.Meta.NormNum.deriveBool goal | failure
  return proof

/-- Prove a closed numerical proposition after resolving local lets. -/
def proveNumeric (goal : Expr) : SearchM (Option Expr) := do
  let numericGoal ← zetaReduce goal (beta := false)
  if numericGoal.hasFVar then return none
  attempt goal do
    let (result, _) ← normalizeArithmeticComparisons numericGoal #[]
    let proof ← RealOrder.withInstances (numericProof result.expr)
    return some (← result.mkEqMPR proof)

private def weakenStrict (proof : Expr) : MetaM Expr :=
  RealOrder.withInstances (mkAppM ``le_of_lt #[proof])

-- These operations are nonnegative without any hypotheses on their argument.
-- Strict positivity may require a separate premise.
private def nonnegativeRule? (term : Expr) (strict : Bool) : MetaM (Option (Name × Expr)) := do
  let rule (weak strong : Name) (a : Expr) := some (if strict then strong else weak, a)
  if term.isAppOfArity ``Real.sqrt 1 then return rule ``nonnegSqrt ``positiveSqrt term.appArg!
  if term.isAppOfArity ``Real.exp 1 then return rule ``nonnegExp ``positiveExp term.appArg!
  if term.isAppOfArity ``abs 4 then
    let a : Q(ℝ) := term.appArg!
    if ← canonical term q(|$a|) 1 then return rule ``nonnegAbs ``positiveAbs a
  if term.isAppOfArity ``PosPart.posPart 3 then
    let a : Q(ℝ) := term.appArg!
    if ← canonical term q($a⁺) 1 then return rule ``nonnegPosPart ``positivePosPart a
  if term.isAppOfArity ``HPow.hPow 6 then
    let a : Q(ℝ) := term.appFn!.appArg!
    if (← canonical term q($a ^ (2 : ℕ)) 2) && (← isDefEq term.appArg! q((2 : ℕ))) then
      return rule ``nonnegSquare ``positiveSquare a
  return none

-- Build a sign proof from known summands before invoking linear arithmetic.
-- Compute the strictness bottom up, so either branch can supply it without
-- first searching the other branch for a stronger bound.
private partial def sumSign (known : Expr → Option Expr) (weak strict : Sign) (term : Expr) :
    MonadCacheT Expr (Option (Bool × Expr)) SearchM (Option (Bool × Expr)) :=
  checkCache term fun _ => do
    unless ← spend do return none
    if let some proof := known (signGoal strict term) then return some (true, proof)
    if let some proof := known (signGoal weak term) then return some (false, proof)
    if weak == .nonneg then
      let strong := term.isAppOf ``Real.exp
      if let some (name, a) ← nonnegativeRule? term strong then
        return some (strong, ← mkAppM name #[a])
    if term.isAppOfArity ``OfNat.ofNat 3 then
      if let some proof ← proveNumeric (signGoal strict term) then return some (true, proof)
      if let some proof ← proveNumeric (signGoal weak term) then return some (false, proof)
    -- Retain sharing for weighted sums. A positive coefficient preserves
    -- both the direction and the strictness of the bound on its argument.
    if term.isAppOfArity ``HMul.hMul 6 then
      let a : Q(ℝ) := term.appFn!.appArg!
      let b : Q(ℝ) := term.appArg!
      unless ← canonical term q($a * $b) 2 do return none
      for (c, x, first) in #[(a, b, true), (b, a, false)] do
        let goal := signGoal .positive c
        let some hc ← (if let some h := known goal then pure (some h)
            else if !c.hasFVar then proveNumeric goal else pure none) | continue
        let some (strong, hx) ← sumSign known weak strict x | continue
        let name := match weak, strong, first with
          | .nonneg, true, _ => ``positiveMul
          | .nonneg, false, _ => ``nonnegMul
          | _, true, true => ``negativeMulRight
          | _, true, false => ``negativeMulLeft
          | _, false, true => ``nonposMulRight
          | _, false, false => ``nonposMulLeft
        let hc ← if strong then pure hc else weakenStrict hc
        let args := if first then #[a, b, hc, hx] else #[a, b, hx, hc]
        return some (strong, ← mkAppM name args)
      return none
    unless term.isAppOfArity ``HAdd.hAdd 6 do return none
    let a : Q(ℝ) := term.appFn!.appArg!
    let b : Q(ℝ) := term.appArg!
    unless ← canonical term q($a + $b) 2 do return none
    let some (left, ha) ← sumSign known weak strict a | return none
    let some (right, hb) ← sumSign known weak strict b | return none
    let name := match weak, left, right with
      | .nonneg, true, _ => ``positiveAddLeft
      | .nonneg, false, true => ``positiveAddRight
      | .nonneg, false, false => ``nonnegAdd
      | _, true, _ => ``negativeAddLeft
      | _, false, true => ``negativeAddRight
      | _, false, false => ``nonposAdd
    let hb ← if left && right then weakenStrict hb else pure hb
    return some (left || right, ← mkAppM name #[a, b, ha, hb])

/-- Prove the sign of a sum of known terms without expanding a shared
subexpression into a linear combination of all its occurrences. -/
def knownSum (index : Facts) (sign : Sign) (value : Expr) : SearchM (Option Expr) := do
  unless value.isAppOfArity ``HAdd.hAdd 6 do return none
  let (weak, strict) := match sign with
    | .nonneg | .positive => (Sign.nonneg, Sign.positive)
    | .nonpos | .negative => (Sign.nonpos, Sign.negative)
  let proven := (← get).proven
  let known := fun goal => index.exact[goal]? <|> proven[goal]?
  let some (isStrict, proof) ← (sumSign known weak strict value).run | return none
  if sign == strict && !isStrict then return none
  if sign == weak && isStrict then return some (← weakenStrict proof)
  return some proof

/-- Prove a predicate on explicit vector entries using the caller's proof search. -/
partial def proveLiteralEntries (predicate vector : Expr)
    (proveEntry : Expr → SearchM (Option Expr)) : SearchM (Option Expr) := do
  unless ← spend do return none
  if vector.isAppOfArity ``Matrix.vecEmpty 1 then
    let indexType := mkApp (mkConst ``Fin) (mkNatLit 0)
    return some (← withLocalDeclD `i indexType fun i => do
      let proof ← mkAppOptM ``Fin.elim0 #[some (mkApp predicate (mkApp vector i)), some i]
      mkLambdaFVars #[i] proof)
  unless vector.isAppOfArity ``Matrix.vecCons 4 do return none
  let args := vector.getAppArgs
  let some head ← proveEntry args[2]! | return none
  let some tail ← proveLiteralEntries predicate args[3]! proveEntry | return none
  return some (← mkAppOptM ``vecConsProperty
    #[some args[0]!, some args[1]!, some predicate, some args[2]!, some args[3]!,
      some head, some tail])

-- Subsequent indices, as in a matrix lookup, are handled in each selected row.
private partial def proveLiteralSign (sign : Sign) (value : Expr) : SearchM (Option Expr) := do
  let value ← Expr.reduceStructure value
  if let some lookup := matrixOfLookup? value then
    unless ← spend do return none
    return ← proveLiteralSign sign lookup
  let args := value.getAppArgs
  let vectorArity := if value.isAppOf ``Matrix.vecCons then 4
    else if value.isAppOf ``Matrix.vecEmpty then 1 else 0
  if vectorArity == 0 || args.size ≤ vectorArity then
    return ← proveNumeric (signGoal sign value)
  unless ← spend do return none
  if let some coordinate ← Expr.literalVectorCoordinate? value then
    return ← proveLiteralSign sign coordinate
  let remaining := args.extract (vectorArity + 1) args.size
  let predicate ← withLocalDeclD `entry args[0]! fun entry =>
    mkLambdaFVars #[entry] (signGoal sign (mkAppN entry remaining))
  let vector := mkAppN value.getAppFn (args.extract 0 vectorArity)
  let some proof ← proveLiteralEntries predicate vector
    (fun entry => proveLiteralSign sign (mkAppN entry remaining)) | return none
  return some (mkApp proof args[vectorArity]!)

/-- Prove a sign of an explicit numerical vector or matrix lookup. A known index
selects one entry, while a symbolic index requires the sign at every entry. -/
def proveLiteralCoordinateSign (goal : Expr) (sign : Sign) (value : Expr) :
    SearchM (Option Expr) := do
  unless value.isAppOf ``Matrix.vecCons || value.isAppOf ``Matrix.vecEmpty ||
      (matrixOfLookup? value).isSome do return none
  attempt goal (proveLiteralSign sign value)

/-- Check that an expression contains no free variables or unresolved arguments. -/
def isClosedExpression (value : Expr) : Bool :=
  !value.hasFVar && !value.hasMVar && !value.hasLooseBVars

/-- Check that an operand is fixed with respect to the current evaluation point. -/
def pointIndependent (expr : Expr) : SearchM Bool := do
  let some (point, _) := (← read).evaluation? | return isClosedExpression expr
  if expr.hasMVar || expr.hasLooseBVars || expr.containsFVar point.fvarId! then
    return false
  let (dependent, unresolved) ← Expr.inspectLocals expr (some point.fvarId!)
  return !dependent && !unresolved

/-- The immediate scalar operands used by structural sign and bound rules.
Keep indices, operation instances and unrelated functions opaque. -/
def signOperands (term : Expr) : Array Expr :=
  if let some (_, operands) := arithmeticApplication? term then operands
  else if term.isAppOfArity ``Min.min 4 || term.isAppOfArity ``Max.max 4 then
    #[term.appFn!.appArg!, term.appArg!]
  else if term.isAppOfArity ``HPow.hPow 6 || term.isAppOfArity ``Real.rpow 2 then
    #[term.appFn!.appArg!]
  else if term.isApp && #[``Real.sqrt, ``Real.log, ``Real.exp, ``abs, ``Inv.inv,
      ``PosPart.posPart, ``NegPart.negPart].any term.isAppOf then #[term.appArg!]
  else #[]

-- A single operand can certify a lower bound on max or an upper bound on min.
-- Prefer a known bound or an unconditional sign before searching the other operand.
private def immediateSign (sign : Sign) (term : Expr) : SearchM Bool := do
  let exact := (← read).index.exact
  let proven := (← get).proven
  let known := fun s =>
    let goal := signGoal s term
    exact.contains goal || proven.contains goal
  if known sign || (sign == .nonneg && known .positive) ||
      (sign == .nonpos && known .negative) then return true
  let unconditional (x : Expr) : MetaM Bool := do
    if sign == .positive || sign == .negative then return x.isAppOfArity ``Real.exp 1
    return (← nonnegativeRule? x false).isSome
  if sign == .nonneg || sign == .positive then return ← unconditional term
  unless term.isAppOfArity ``Neg.neg 3 do return false
  let x : Q(ℝ) := term.appArg!
  return (← canonical term q(-$x) 1) && (← unconditional x)

/-- Select rules whose premises can use ordinary recursive search. Addition, subtraction,
and finite extrema have specialized searches for comparisons and witnesses. -/
def simpleSignRules (sign : Sign) (value : Expr) : SearchM (Array (Name × Array Expr)) := do
  if sign == .nonneg || sign == .positive then
    if let some (name, a) ← nonnegativeRule? value (sign == .positive) then return #[(name, #[a])]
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
  if head == some ``Inv.inv && args.size == 3 then
    let a : Q(ℝ) := args[2]!
    if ← canonical value q($a⁻¹) 1 then
      rules := rules.push ((match sign with
        | .nonneg => ``nonnegInv | .nonpos => ``nonposInv
        | .positive => ``positiveInv | .negative => ``negativeInv), #[a])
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
    if names.size == 2 then
      if a == b then names := names.pop
      else if !(← immediateSign sign a) then
        if ← immediateSign sign b then names := names.reverse
        else
          let fixedLeft ← pointIndependent a
          let fixedRight ← pointIndependent b
          let rightFirst := if fixedLeft != fixedRight then fixedRight
            else b.approxDepth < a.approxDepth
          if rightFirst then names := names.reverse
    rules := rules ++ names.map (fun name => (name, (#[a, b] : Array Expr)))
  if head == some ``Morew.Fn.geoMean && args.size == 2 then
    if sign == .nonneg then rules := rules.push (``Morew.Fn.geoMean_nonneg, #[args[1]!])
    if sign == .positive then rules := rules.push (``Morew.Fn.geoMean_pos, #[args[1]!])
  if sign == .nonneg && args.size == 3 then
    if head == some ``Morew.Fn.sumLargest then
      rules := rules.push (``Morew.DCP.Atoms.sumLargest_nonneg, #[args[1]!, args[2]!])
    if head == some ``Morew.Fn.cvar then
      rules := rules.push (``Morew.DCP.Atoms.cvar_nonneg, #[args[1]!, args[2]!])
  if sign == .nonneg || sign == .positive then
    let powerArgs? ←
      if head == some ``Real.rpow && args.size == 2 then pure (some args)
      else if head == some ``HPow.hPow && args.size == 6 then do
        let base : Q(ℝ) := args[4]!
        if ← canonical value q($base ^ (1 : ℝ)) 2 then pure (some #[base, args[5]!])
        else pure none
      else pure none
    if let some operands := powerArgs? then
      rules := rules.push ((if sign == .nonneg then ``nonnegRpow else ``positiveRpow), operands)
  if head == some ``Finset.sum && args.size == 5 && (sign == .nonneg || sign == .nonpos) then
    -- Comparing a large explicit Fin universe with ∅ can enumerate its elements.
    let index ← whnf args[0]!
    let nonempty ← if args[3]!.isAppOf ``Finset.univ && index.isAppOfArity ``Fin 1 then
        pure ((← getNatValue? (← whnf index.appArg!)).any (· > 0))
      else pure false
    let operands := #[args[3]!, args[4]!]
    unless nonempty do
      let rule := if sign == .nonneg then ``nonnegEmptySum else ``nonposEmptySum
      rules := rules.push (rule, operands)
    rules := rules.push ((if sign == .nonneg then ``nonnegSum else ``nonposSum), operands)
  return rules

end Morew.Elab.DCP.Evidence.Search
