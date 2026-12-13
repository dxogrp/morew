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

/-- Prove a closed numerical proposition after resolving local lets. -/
def proveNumeric (goal : Expr) : SearchM (Option Expr) := do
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

private def weakenStrict (proof : Expr) : MetaM Expr :=
  RealOrder.withInstances (mkAppM ``le_of_lt #[proof])

-- Build a sign proof from known summands before invoking linear arithmetic.
-- Compute the strictness bottom up, so either branch can supply it without
-- first searching the other branch for a stronger bound.
private partial def sumSign (known : Expr → Option Expr) (weak strict : Sign) (term : Expr) :
    MonadCacheT Expr (Option (Bool × Expr)) SearchM (Option (Bool × Expr)) :=
  checkCache term fun _ => do
    unless ← spend do return none
    if let some proof := known (signGoal strict term) then return some (true, proof)
    if let some proof := known (signGoal weak term) then return some (false, proof)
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

/-- Select rules whose premises can use ordinary recursive search. Addition, subtraction,
and finite extrema have specialized searches for comparisons and witnesses. -/
def simpleSignRules (sign : Sign) (value : Expr) : SearchM (Array (Name × Array Expr)) := do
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
    if names.size == 2 && (← pointIndependent b) && !(← pointIndependent a) then
      names := names.reverse
    rules := rules ++ names.map (fun name => (name, (#[a, b] : Array Expr)))
  if head == some ``Real.exp && args.size == 1 then
    if sign == .nonneg then rules := rules.push (``nonnegExp, #[args[0]!])
    if sign == .positive then rules := rules.push (``positiveExp, #[args[0]!])
  if head == some ``Real.sqrt && args.size == 1 then
    if sign == .nonneg then rules := rules.push (``nonnegSqrt, #[args[0]!])
    if sign == .positive then rules := rules.push (``positiveSqrt, #[args[0]!])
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
  if head == some ``Finset.sum && args.size == 5 then
    if sign == .nonneg then
      rules := rules ++ #[( ``nonnegEmptySum, #[args[3]!, args[4]!]),
        (``nonnegSum, #[args[3]!, args[4]!])]
    if sign == .nonpos then
      rules := rules ++ #[( ``nonposEmptySum, #[args[3]!, args[4]!]),
        (``nonposSum, #[args[3]!, args[4]!])]
  return rules

end Morew.Elab.DCP.Evidence.Search
