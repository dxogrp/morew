/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atoms.Risk
public import Morew.Elab.DCP.Evidence.Rules
public meta import Morew.Elab.DCP.Evidence.ComparisonIndex

/-! Select sign obligations and prove numerical bounds, including literal coordinates. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Search

open Lean Lean.Meta Qq Comparison

/-- Whole-expression bounds can avoid recursive sign searches for operands. -/
def tryLinearBeforeSignRules (goal : Expr) : MetaM Bool := do
  let some (sign, value) ← signView? goal | return false
  let function := value.getAppFn
  return value.isProj || (value.isApp && (function.isFVar || function.isProj)) ||
    function.isConstOf ``HAdd.hAdd || function.isConstOf ``HSub.hSub ||
    (function.isConstOf ``Real.sqrt && sign == .positive)

/-- Recognize expressions with a fixed nonnegativity rule. -/
def hasNonnegativeSignRule (value : Expr) : Bool :=
  #[``Real.exp, ``Real.sqrt, ``Real.rpow, ``abs, ``PosPart.posPart, ``HPow.hPow,
    ``Morew.Fn.geoMean, ``Morew.Fn.sumLargest, ``Morew.Fn.cvar].any
    (value.getAppFn.isConstOf ·)

/-- Recognize arithmetic expressions with sign-dependent structural rules. -/
def hasGeneralSignRule (value : Expr) : Bool :=
  #[``HMul.hMul, ``HSMul.hSMul, ``HDiv.hDiv, ``Inv.inv, ``Min.min, ``Max.max,
    ``Finset.sum, ``Finset.sup', ``Finset.inf'].any (value.getAppFn.isConstOf ·)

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

/-- Express a difference sign as an order between its operands. -/
def differenceOrder (sign : Sign) (a b : Expr) : OrderGoal :=
  match sign with
  | .nonneg => ⟨b, a, false⟩
  | .positive => ⟨b, a, true⟩
  | .nonpos => ⟨a, b, false⟩
  | .negative => ⟨a, b, true⟩

/-- Recover the sign of a difference from the corresponding operand comparison. -/
def differenceProof (sign : Sign) (a b : Q(ℝ)) (proof : Expr) : Expr :=
  match sign with
  | .nonneg =>
    let proof : Q($b ≤ $a) := proof
    q(sub_nonneg.mpr $proof)
  | .positive =>
    let proof : Q($b < $a) := proof
    q(sub_pos.mpr $proof)
  | .nonpos =>
    let proof : Q($a ≤ $b) := proof
    q(sub_nonpos.mpr $proof)
  | .negative =>
    let proof : Q($a < $b) := proof
    q(sub_lt_zero.mpr $proof)

/-- Recognize a bound and how to transport its proof to the original comparison. -/
def signBound? (goal : Expr) : MetaM (Option (OrderGoal × (Expr → Expr))) := do
  if let some (sign, value) ← signView? goal then
    if let some (``HSub.hSub, operands) := arithmeticApplication? value then
      let a : Q(ℝ) := operands[0]!
      let b : Q(ℝ) := operands[1]!
      if ← canonical value q($a - $b) 2 then
        return some (differenceOrder sign a b, differenceProof sign a b)
  return (OrderGoal.ofComparison? goal).map (·, id)

/-- Determine which side of a comparison needs a sign, including signs of differences. -/
def signSearchOrder (goal : Expr) : MetaM (Option OrderGoal) := do
  return (← signBound? goal).map Prod.fst

-- Match the coefficient-free operand in the same structural view as local
-- comparison discovery. Its proof is checked separately.
private def closedScale? (value endpoint : Expr) : MetaM (Option (Expr × Bool)) := do
  let some (head, operands) := arithmeticApplication? value | return none
  unless head == ``HMul.hMul || head == ``HSMul.hSMul do return none
  let a := operands[0]!
  let b := operands[1]!
  if isClosedExpression a && (← Expr.reduceStructure b (preserveLets := true)) == endpoint then
    return some (a, true)
  if isClosedExpression b && (← Expr.reduceStructure a (preserveLets := true)) == endpoint then
    return some (b, false)
  return none

private def removeClosedScale (bound : OrderGoal) (proof endpoint : Expr) (lower : Bool) :
    SearchM (Option (OrderGoal × Expr)) := do
  let (_, normalized) ← normalizeArithmeticComparisons bound.expr #[proof]
  let proof := normalized[0]!
  let some bound := OrderGoal.ofComparison? (← inferType proof) | return none
  let value := bound.endpoint (!lower)
  unless value.isAppOf ``HMul.hMul do return none
  let some (factor, factorLeft) ← closedScale? value endpoint | return none
  let some positive ← proveNumeric (signGoal .positive factor) | return none
  return some (← bound.cancelPositiveFactor proof endpoint factor positive lower factorLeft)

/-- Strengthen a bound using a numeric threshold or a proof of the residual
comparison supplied by the caller. -/
def tryThreshold (target : OrderGoal) (lower : Bool) (proofs : Array Expr)
    (lookup? : Option (OrderGoal → SearchM (Option Expr))) : SearchM (Option Expr) := do
  let solve (residual : OrderGoal) : SearchM (Option Expr) := do
    if let some lookup := lookup? then
      if let some proof ← lookup residual then return some proof
    if isClosedExpression residual.left && isClosedExpression residual.right then
      return ← proveNumeric residual.expr
    return none
  let goal := target.expr
  let shared := !lower
  let endpoint := target.endpoint shared
  for proof in proofs do
    Core.checkSystem "DCP comparison bounds"
    let some bound := OrderGoal.ofComparison? (← inferType proof) | continue
    if lookup?.isNone && !isClosedExpression (bound.endpoint lower) then continue
    let value := bound.endpoint shared
    let unscaled ← if endpoint == value then pure true else do
      -- Enumeration and written Fin literals carry different bound proofs.
      let key (term : Expr) : MetaM Expr := do
        return comparisonTermKey (← Expr.reduceStructure term (preserveLets := true))
      pure ((← key endpoint) == (← key value))
    if unscaled && target.strict && !bound.strict && target.endpoint lower == bound.endpoint lower then
      continue
    let normalized ← if unscaled then pure endpoint else
      Expr.reduceStructure endpoint (preserveLets := true)
    unless unscaled || (← closedScale? value normalized).isSome do continue
    unless ← spend do return none
    if let some result ← attempt goal do
        let candidate ← if unscaled then pure (some (bound, proof))
          else removeClosedScale bound proof normalized lower
        let some (bound, proof) := candidate | return none
        let residual := { target.replace shared (bound.endpoint lower)
          with strict := target.strict && !bound.strict }
        if residual.strict && residual.left == residual.right then return none
        let some premise ← solve residual | return none
        if lower then
          residual.transProof bound premise proof target.strict
        else bound.transProof residual proof premise target.strict then
      return some result
  return none

/-- Strengthen a known bound by comparing its closed endpoint with the requested threshold. -/
def tryClosedThreshold (goal : Expr) (proofs : Array Expr) : SearchM (Option Expr) := do
  let some target := OrderGoal.ofComparison? goal | return none
  let lower := !hasComparisonAnchor target.left
  if lower == !hasComparisonAnchor target.right then return none
  tryThreshold target lower proofs none

-- Subtraction and negation reverse the sign that helps at an operand.
private partial def preferredTermSign (term source : Expr) (negative : Bool) : Option Bool := do
  if source == term then return negative
  let (head, operands) ← arithmeticApplication? source
  for index in [:operands.size] do
    let reverse := head == ``Neg.neg || (head == ``HSub.hSub && index == 1)
    if let some sign := preferredTermSign term operands[index]! (negative != reverse) then
      return sign
  none

/-- Select terms for structural sign proofs in the order suggested by the connected bounds. -/
def signTargets (goal : Expr) (initial : LinearFacts) : MetaM (Array (Expr × Bool)) := do
  let connected ← initial.focusedComparisons goal
  let comparisons := #[goal] ++ (← connected.mapM fun proof => do inferType proof)
  let mut seen : ExprSet := {}
  let mut terms : Array (Expr × Bool) := #[]
  for comparison in comparisons do
    -- preferredTermSign already reverses polarity under subtraction.
    let order? := OrderGoal.ofComparison? comparison
    for term in ← connectedTerms comparison do
      if seen.contains term then continue
      seen := seen.insert term
      unless hasNonnegativeSignRule term || hasGeneralSignRule term do continue
      unless ← isDefEq (← inferType term) q(ℝ) do continue
      let negative := (order?.bind fun order =>
        (preferredTermSign term order.left true).orElse fun _ =>
          preferredTermSign term order.right false).getD false
      terms := terms.push (term, hasGeneralSignRule term && negative)
  return terms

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
