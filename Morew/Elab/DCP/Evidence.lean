/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.Evidence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation

/-! Bounded proof search for supplied DCP domains and elementary signs.
Only local or supplied facts, structural domain membership, and explicit real
arithmetic rules are used. The caller supplies already justified atom ranges. -/

public section

namespace Morew.Elab.DCP.Evidence

-- These specialized rules fix the real operations independently of ambient instances.
theorem nonnegNeg (a : ℝ) (h : a ≤ 0) : 0 ≤ -a := neg_nonneg.mpr h
theorem nonposNeg (a : ℝ) (h : 0 ≤ a) : -a ≤ 0 := neg_nonpos.mpr h
theorem positiveNeg (a : ℝ) (h : a < 0) : 0 < -a := neg_pos.mpr h
theorem negativeNeg (a : ℝ) (h : 0 < a) : -a < 0 := neg_neg_of_pos h
theorem nonnegAdd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  add_nonneg ha hb
theorem nonposAdd (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 :=
  add_nonpos ha hb
theorem positiveAddLeft (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b :=
  add_pos_of_pos_of_nonneg ha hb
theorem positiveAddRight (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b :=
  add_pos_of_nonneg_of_pos ha hb
theorem negativeAddLeft (a b : ℝ) (ha : a < 0) (hb : b ≤ 0) : a + b < 0 :=
  add_neg_of_neg_of_nonpos ha hb
theorem negativeAddRight (a b : ℝ) (ha : a ≤ 0) (hb : b < 0) : a + b < 0 :=
  add_neg_of_nonpos_of_neg ha hb
theorem nonnegSub (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) : 0 ≤ a - b := by
  rw [sub_eq_add_neg]
  exact add_nonneg ha (neg_nonneg.mpr hb)
theorem nonposSub (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) : a - b ≤ 0 := by
  rw [sub_eq_add_neg]
  exact add_nonpos ha (neg_nonpos.mpr hb)
theorem positiveSubLeft (a b : ℝ) (ha : 0 < a) (hb : b ≤ 0) : 0 < a - b := by
  rw [sub_eq_add_neg]
  exact add_pos_of_pos_of_nonneg ha (neg_nonneg.mpr hb)
theorem positiveSubRight (a b : ℝ) (ha : 0 ≤ a) (hb : b < 0) : 0 < a - b := by
  rw [sub_eq_add_neg]
  exact add_pos_of_nonneg_of_pos ha (neg_pos.mpr hb)
theorem negativeSubLeft (a b : ℝ) (ha : a < 0) (hb : 0 ≤ b) : a - b < 0 := by
  rw [sub_eq_add_neg]
  exact add_neg_of_neg_of_nonpos ha (neg_nonpos.mpr hb)
theorem negativeSubRight (a b : ℝ) (ha : a ≤ 0) (hb : 0 < b) : a - b < 0 := by
  rw [sub_eq_add_neg]
  exact add_neg_of_nonpos_of_neg ha (neg_neg_of_pos hb)
theorem nonnegMul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  mul_nonneg ha hb
theorem nonnegMulNegative (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b :=
  mul_nonneg_of_nonpos_of_nonpos ha hb
theorem nonposMulLeft (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg ha hb
theorem nonposMulRight (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos ha hb
theorem positiveMul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  mul_pos ha hb
theorem positiveMulNegative (a b : ℝ) (ha : a < 0) (hb : b < 0) : 0 < a * b :=
  mul_pos_of_neg_of_neg ha hb
theorem negativeMulLeft (a b : ℝ) (ha : a < 0) (hb : 0 < b) : a * b < 0 :=
  mul_neg_of_neg_of_pos ha hb
theorem negativeMulRight (a b : ℝ) (ha : 0 < a) (hb : b < 0) : a * b < 0 :=
  mul_neg_of_pos_of_neg ha hb
theorem nonnegInv (a : ℝ) (h : 0 ≤ a) : 0 ≤ a⁻¹ := inv_nonneg.mpr h
theorem nonposInv (a : ℝ) (h : a ≤ 0) : a⁻¹ ≤ 0 := inv_nonpos.mpr h
theorem positiveInv (a : ℝ) (h : 0 < a) : 0 < a⁻¹ := inv_pos.mpr h
theorem negativeInv (a : ℝ) (h : a < 0) : a⁻¹ < 0 := inv_neg''.mpr h
theorem nonnegDiv (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b :=
  div_nonneg ha hb
theorem nonnegDivNegative (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a / b :=
  div_nonneg_of_nonpos ha hb
theorem nonposDivLeft (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) : a / b ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg ha hb
theorem nonposDivRight (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) : a / b ≤ 0 :=
  div_nonpos_of_nonneg_of_nonpos ha hb
theorem positiveDiv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  div_pos ha hb
theorem positiveDivNegative (a b : ℝ) (ha : a < 0) (hb : b < 0) : 0 < a / b :=
  div_pos_of_neg_of_neg ha hb
theorem negativeDivLeft (a b : ℝ) (ha : a < 0) (hb : 0 < b) : a / b < 0 :=
  div_neg_of_neg_of_pos ha hb
theorem negativeDivRight (a b : ℝ) (ha : 0 < a) (hb : b < 0) : a / b < 0 :=
  div_neg_of_pos_of_neg ha hb
theorem weakenPositive (a : ℝ) (h : 0 < a) : 0 ≤ a := h.le
theorem weakenNegative (a : ℝ) (h : a < 0) : a ≤ 0 := h.le
theorem nonzeroPositive (a : ℝ) (h : 0 < a) : a ≠ 0 := ne_of_gt h
theorem nonzeroNegative (a : ℝ) (h : a < 0) : a ≠ 0 := ne_of_lt h
theorem nonzeroSymmetric (a : ℝ) (h : a ≠ 0) : (0 : ℝ) ≠ a := h.symm
theorem nonnegAbs (a : ℝ) : 0 ≤ |a| := abs_nonneg a
theorem positiveAbs (a : ℝ) (h : a ≠ 0) : 0 < |a| := abs_pos.mpr h
theorem nonnegPosPart (a : ℝ) : 0 ≤ a⁺ := posPart_nonneg a
theorem positivePosPart (a : ℝ) (h : 0 < a) : 0 < a⁺ := posPart_pos h
theorem nonnegMaxLeft (a b : ℝ) (h : 0 ≤ a) : 0 ≤ max a b :=
  h.trans (le_max_left a b)
theorem nonnegMaxRight (a b : ℝ) (h : 0 ≤ b) : 0 ≤ max a b :=
  h.trans (le_max_right a b)
theorem nonposMax (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : max a b ≤ 0 :=
  max_le ha hb
theorem positiveMaxLeft (a b : ℝ) (h : 0 < a) : 0 < max a b :=
  h.trans_le (le_max_left a b)
theorem positiveMaxRight (a b : ℝ) (h : 0 < b) : 0 < max a b :=
  h.trans_le (le_max_right a b)
theorem negativeMax (a b : ℝ) (ha : a < 0) (hb : b < 0) : max a b < 0 :=
  max_lt_iff.mpr ⟨ha, hb⟩
theorem nonnegMin (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ min a b :=
  le_min ha hb
theorem nonposMinLeft (a b : ℝ) (h : a ≤ 0) : min a b ≤ 0 :=
  (min_le_left a b).trans h
theorem nonposMinRight (a b : ℝ) (h : b ≤ 0) : min a b ≤ 0 :=
  (min_le_right a b).trans h
theorem positiveMin (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < min a b :=
  lt_min ha hb
theorem negativeMinLeft (a b : ℝ) (h : a < 0) : min a b < 0 :=
  (min_le_left a b).trans_lt h
theorem negativeMinRight (a b : ℝ) (h : b < 0) : min a b < 0 :=
  (min_le_right a b).trans_lt h
theorem nonnegSquare (a : ℝ) : 0 ≤ a ^ 2 := sq_nonneg a
theorem positiveSquare (a : ℝ) (h : a ≠ 0) : 0 < a ^ 2 := sq_pos_of_ne_zero h
theorem nonnegExp (a : ℝ) : 0 ≤ Real.exp a := (Real.exp_pos a).le
theorem positiveExp (a : ℝ) : 0 < Real.exp a := Real.exp_pos a
theorem nonnegSqrt (a : ℝ) : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
theorem positiveSqrt (a : ℝ) (h : 0 < a) : 0 < Real.sqrt a := Real.sqrt_pos.mpr h
theorem nonnegSum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg h
theorem nonposSum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, f i ≤ 0) : (∑ i ∈ s, f i) ≤ 0 := Finset.sum_nonpos h
theorem nonnegEmptySum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (empty : s = ∅) : 0 ≤ ∑ i ∈ s, f i := by simp [empty]
theorem nonposEmptySum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (empty : s = ∅) : (∑ i ∈ s, f i) ≤ 0 := by simp [empty]

public meta section

open Lean Lean.Meta Qq

private structure Context where
  facts : Array Expr
  extra : Expr → MetaM (Option Expr)
  spend? : Option (MetaM Bool)
  active : ExprSet := {}

private abbrev SearchM := ReaderT Context (StateRefT Nat MetaM)

private def spend : SearchM Bool := do
  let remaining ← get
  if remaining == 0 then return false
  if let some charge := (← read).spend? then
    unless ← charge do return false
  set (remaining - 1)
  return true

-- Restore failed unification and auxiliary declarations without restoring the search budget.
private def attempt (goal : Expr) (action : SearchM (Option Expr)) : SearchM (Option Expr) := do
  let saved ← (saveState : MetaM SavedState)
  let result ← try
    let some proof ← action | pure none
    let proof ← instantiateMVars proof
    if (← Morew.Elab.Evidence.complete proof) && (← isDefEq (← inferType proof) goal) then
      pure (some proof)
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

private inductive Sign where
  | nonneg | nonpos | positive | negative
  deriving BEq

private def signGoal (sign : Sign) (value : Expr) : Expr :=
  let value : Q(ℝ) := value
  match sign with
  | .nonneg => q(0 ≤ $value)
  | .nonpos => q($value ≤ 0)
  | .positive => q(0 < $value)
  | .negative => q($value < 0)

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
partial def reduceCoordinates (expression : Expr) : MetaM Expr := do
  let expression ← Expr.reduceStructure expression (preserveLets := true)
  let args := expression.getAppArgs
  if expression.isAppOfArity ``Matrix.vecCons 5 then
    let some index ← getNatValue? (← whnf (← mkAppM ``Fin.val #[args[4]!]))
      | return expression
    if index == 0 then return ← reduceCoordinates args[2]!
    let tailIndex ← mkAppM ``Fin.ofNat #[args[1]!, mkNatLit (index - 1)]
    return ← reduceCoordinates (mkApp args[3]! tailIndex)
  return expression

private def finiteFamily (dimension : Nat) (motive : Expr) (values : Array Expr) : MetaM Expr := do
  let rec go (n : Nat) (motive : Expr) (offset : Nat) : MetaM Expr := do
    match n with
    | 0 =>
      withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit 0]) fun i => do
        mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[some (mkApp motive i), some i])
    | n + 1 =>
      let restMotive ← withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit n]) fun i => do
        mkLambdaFVars #[i] (mkApp motive (← mkAppM ``Fin.succ #[i]))
      let rest ← go n restMotive (offset + 1)
      mkAppOptM ``Fin.cases #[some (mkNatLit n), some motive,
        some values[offset]!, some rest]
  go dimension motive 0

private def membershipContext : MetaM Simp.Context := do
  let mut theorems : SimpTheorems := {}
  for name in #[``Set.mem_univ, ``Set.mem_setOf_eq, ``Set.mem_inter_iff,
      ``Set.mem_Ioi, ``Set.mem_Iio, ``Set.mem_Ici, ``Set.mem_Iic,
      ``Set.mem_Icc, ``Set.mem_Ico, ``Set.mem_Ioc, ``Set.mem_Ioo, ``Set.mem_pi] do
    theorems ← theorems.addConst name
  Simp.mkContext (config := { zeta := false, contextual := false })
    (simpTheorems := #[theorems])

private def availableFacts : SearchM (Array Expr) := do
  let mut facts := (← read).facts
  for declaration in ← getLCtx do
    if !declaration.isImplementationDetail && (← isProp declaration.type) &&
        (← Morew.Elab.Evidence.complete declaration.toExpr) then
      facts := facts.push declaration.toExpr
  return facts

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
    for fact in facts do
      if let some proof ← fromFact goal fact depth .default then return some proof
    return none

private partial def proveStructural (goal : Expr) (depth : Nat) : SearchM (Option Expr) := do
  if goal.isAppOf ``Membership.mem then
    let simplified ← simp goal (← membershipContext)
    if simplified.1.expr != goal then
      if let some proof ← proveCore simplified.1.expr (depth + 1) then
        return some (← simplified.1.mkEqMPR proof)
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
              return some (← finiteFamily dimension motive values) then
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
  -- Numeric evaluation is deliberately restricted to closed propositions.
  if !goal.hasFVar then
    if let some proof ← attempt goal do
        let proof ← mapLetDeclZeta `_dcpLE q(LE ℝ) q(inferInstance : LE ℝ) fun _ => do
          mapLetDeclZeta `_dcpLT q(LT ℝ) q(inferInstance : LT ℝ) fun _ => do
          mapLetDeclZeta `_dcpPreorder q(Preorder ℝ) q(inferInstance : Preorder ℝ) fun _ => do
          mapLetDeclZeta `_dcpPartialOrder q(PartialOrder ℝ)
            q(inferInstance : PartialOrder ℝ) fun _ => do
          let ⟨true, proof⟩ ← Mathlib.Meta.NormNum.deriveBool goal
            | throwError "closed numerical evidence was not established"
          return proof
        pure (some proof) then
      return some proof
  return none

private partial def solveArguments (goal proof : Expr) (arguments : Array Expr)
    (depth : Nat) (transparency : TransparencyMode := .reducible) : SearchM (Option Expr) := do
  -- A scoped fact's index may occur only in a membership premise, rather than
  -- its conclusion. Infer such indices from complete facts in the current scope.
  for argument in arguments do
    let argument ← instantiateMVars argument
    if !argument.isMVar then continue
    let type ← instantiateMVars (← inferType argument)
    unless type.hasMVar && (← isProp type) do continue
    for fact in ← availableFacts do
      if let some result ← solveArgumentFromFact goal proof arguments argument fact
          depth transparency then
        return some result
  for argument in arguments do
    let argument ← instantiateMVars argument
    if !argument.isMVar then continue
    let type ← instantiateMVars (← inferType argument)
    if type.hasMVar || !(← isProp type) then return none
    let some evidence ← proveCore type (depth + 1) | return none
    argument.mvarId!.assign evidence
  let proof ← instantiateMVars proof
  if proof.hasMVar || !(← isDefEq (← inferType proof) goal) then return none
  return some proof

private partial def solveArgumentFromFact (goal proof : Expr) (arguments : Array Expr)
    (argument fact : Expr) (depth : Nat) (transparency : TransparencyMode) :
    SearchM (Option Expr) := do
  unless ← spend do return none
  if let some result ← attempt goal do
      unless ← withTransparency transparency
          (isDefEq (← inferType fact) (← inferType argument)) do return none
      argument.mvarId!.assign fact
      solveArguments goal proof arguments depth transparency then
    return some result
  -- Only project already complete facts here: quantified facts still require
  -- their own premises. Each alternative retains the shared search budget.
  let type ← whnf (← inferType fact)
  if type.isAppOfArity ``And 2 then
    for name in #[``And.left, ``And.right] do
      if let some result ← attempt goal do
          solveArgumentFromFact goal proof arguments argument (← mkAppM name #[fact])
            depth transparency then
        return some result
  return none

private partial def projectFact (goal proof : Expr) (arguments : Array Expr)
    (depth : Nat) (transparency : TransparencyMode) : SearchM (Option Expr) := do
  unless ← spend do return none
  let type ← inferType proof
  if let some result ← attempt goal do
      unless ← withTransparency transparency (isDefEq type goal) do return none
      solveArguments goal proof arguments depth transparency then
    return some result
  let type ← whnf type
  if type.isForall then
    -- Conjunction projections can expose further scoped premises. Retain the
    -- outer arguments so every premise is discharged after specialization.
    let (moreArguments, _, _) ← forallMetaTelescopeReducing type
    return ← projectFact goal (mkAppN proof moreArguments) (arguments ++ moreArguments)
      depth transparency
  if type.isAppOfArity ``And 2 then
    for name in #[``And.left, ``And.right] do
      if let some result ← attempt goal do
          projectFact goal (← mkAppM name #[proof]) arguments depth transparency then
        return some result
  if type.isConstOf ``False then
    return ← attempt goal do
      solveArguments goal (← mkFalseElim goal proof) arguments depth transparency
  return none

private partial def fromFact (goal fact : Expr) (depth : Nat)
    (transparency : TransparencyMode) : SearchM (Option Expr) :=
  attempt goal do
    unless ← spend do return none
    let type ← inferType fact
    if ← withTransparency transparency (isDefEq type goal) then return some fact
    let (arguments, _, _) ← forallMetaTelescopeReducing type
    projectFact goal (mkAppN fact arguments) arguments depth transparency

private partial def rule (goal : Expr) (name : Name) (values : Array Expr)
    (depth : Nat) : SearchM (Option Expr) :=
  attempt goal do
    unless ← spend do return none
    let mut proof ← mkAppM name values
    let mut arguments := #[]
    for _ in [:16] do
      let type ← inferType proof
      if ← isDefEq type goal then return ← solveArguments goal proof arguments depth
      let .forallE _ domain _ _ ← whnf type | return none
      let argument ← mkFreshExprMVar domain
      arguments := arguments.push argument
      proof := mkApp proof argument
    return none

private partial def proveSign (goal : Expr) (sign : Sign) (source : Expr)
    (depth : Nat) : SearchM (Option Expr) := do
  let value ← reduceCoordinates source
  if value != source then
    if let some proof ← proveCore (signGoal sign value) (depth + 1) then return some proof
  let args := value.getAppArgs
  let head := value.getAppFn.constName?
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
  if sign == .nonneg then return ← rule goal ``weakenPositive #[value] depth
  if sign == .nonpos then return ← rule goal ``weakenNegative #[value] depth
  return none

end

/-- Prove a supplied domain or sign obligation using bounded structural rules.
Facts must be complete proofs; atom ranges must already be lifted to the supplied
domain. Search shares `maxSteps` across fact matching and recursive obligations,
uses at most 64 nested obligations and 2,000,000 internal heartbeats, and preserves
caller metavariables. The optional evidence callback is checked like every other
proof. `spend?`, when supplied, also charges each search step to the caller's budget. -/
def prove? (goal : Expr) (facts : Array Expr := #[])
    (extra : Expr → MetaM (Option Expr) := fun _ => pure none)
    (maxSteps : Nat := 4096) (spend? : Option (MetaM Bool) := none) : MetaM (Option Expr) := do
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
          let some proof ← ((proveCore goal 0).run { facts, extra, spend? }).run' maxSteps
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

end

end Morew.Elab.DCP.Evidence
