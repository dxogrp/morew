/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.Expr
public meta import Morew.Elab.RealOrder
public meta import Morew.Elab.State
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Tactic.NormNum
public import Lean.Meta.Check

/-! Parameter and sign evidence from independent hypotheses, conjunction and `Fact` projections,
one finite-index specialization, and bounded numeral/rational evaluation.
Natural bounds include zero and reflexive inequalities. Transport real exponents
through `ofReal`; exclude decision-dependent premises. -/

public section

namespace Morew.Elab.Evidence

open Lean Lean.Meta Qq
open scoped ENNReal

/-- Detect placeholders through referenced local types and values. -/
meta partial def hasPlaceholders (expression : Expr) (seen : FVarIdSet := {}) : MetaM Bool := do
  let expression ← instantiateMVars expression
  if expression.hasSorry then return true
  let mut seen := seen
  for id in (collectFVars {} expression).fvarIds do
    unless seen.contains id do
      seen := seen.insert id
      let declaration ← id.getDecl
      if ← hasPlaceholders declaration.type seen then return true
      if let some value := declaration.value? (allowNondep := true) then
        if ← hasPlaceholders value seen then return true
  return false

/-- Reject unresolved terms and placeholders through referenced local types and values. -/
meta def complete (expression : Expr) : MetaM Bool := do
  return !(← Expr.hasUnresolved expression) && !(← hasPlaceholders expression)

private meta partial def projection? (proof goal : Expr) (index? : Option Expr) :
    MetaM (Option Expr) := do
  let type ← Expr.reduceStructure (← inferType proof)
  if ← isDefEq type goal then return some proof
  let type ← if type.isAppOfArity ``Membership.mem 5 &&
      #[``Set.Icc, ``Set.Ico, ``Set.Ioc, ``Set.Ioo].any
        (type.getAppArgs[3]!.isAppOf ·) then
    whnf type
  else pure type
  if type.isAppOfArity ``And 2 then
    if let some result ← projection? (← mkAppM ``And.left #[proof]) goal index? then
      return some result
    return ← projection? (← mkAppM ``And.right #[proof]) goal index?
  if type.isAppOfArity ``Fact 1 then
    return ← projection? (← mkAppOptM ``Fact.out #[none, some proof]) goal index?
  if let some index := index? then
    if let .forallE _ domain _ _ := type then
      if ← isDefEq domain (← inferType index) then
        return ← projection? (mkApp proof index) goal none
  return none

theorem one_lt_toReal_ofReal {q : ℝ} (h : 1 < q) :
    1 < (ENNReal.ofReal q).toReal := by
  rw [ENNReal.toReal_ofReal (le_trans zero_le_one h.le)]
  exact h

theorem one_le_toReal_ofReal {q : ℝ} (h : 1 ≤ q) :
    1 ≤ (ENNReal.ofReal q).toReal := by
  rw [ENNReal.toReal_ofReal (le_trans zero_le_one h)]
  exact h

theorem one_lt_toReal_of_lt {p : ℝ≥0∞} (h : 1 < p) (hFinite : p ≠ ⊤) :
    1 < p.toReal := by
  simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hFinite).2 h

theorem one_le_toReal_of_le {p : ℝ≥0∞} (h : 1 ≤ p) (hFinite : p ≠ ⊤) :
    1 ≤ p.toReal := by
  simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hFinite).2 h

/-- The real value of an extended nonnegative decimal literal. -/
theorem toReal_ofScientific (m : ℕ) (s : Bool) (e : ℕ) :
    (OfScientific.ofScientific m s e : ℝ≥0∞).toReal = (OfScientific.ofScientific m s e : ℝ) := by
  rw [ENNReal.ofScientific_eq_coe_ofScientific, ENNReal.coe_toReal]
  rfl

/-- Normalize standard `ENNReal.toReal` numerals, inverses, and divisions by proved equalities. -/
meta def normalizeToReal (expression : Expr) : MetaM Simp.Result := do
  let mut theorems : SimpTheorems := {}
  for declaration in #[``ENNReal.toReal_zero, ``ENNReal.toReal_one,
      ``ENNReal.toReal_ofNat, ``ENNReal.toReal_natCast, ``ENNReal.toReal_inv,
      ``ENNReal.toReal_div, ``toReal_ofScientific] do
    theorems ← theorems.addConst declaration
  let context ← Simp.mkContext (config := { zeta := false })
    (simpTheorems := #[theorems]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp expression context).1

private meta def boundedNatAttempt? {α : Type} (action : MetaM α) : MetaM (Option α) := do
  let context ← readThe Core.Context
  let localLimit := (← IO.getNumHeartbeats) - context.initHeartbeats + 2_000_000
  let limit := if context.maxHeartbeats == 0 then localLimit else min context.maxHeartbeats localLimit
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun context => { context with maxHeartbeats := limit }) do
      return some (← action))
    fun exception => do
      if exception.isMaxHeartbeat then Core.checkMaxHeartbeats "natural parameter evidence"
      return none

private meta def proveNatLE? (goal : Expr) : MetaM (Option Expr) := do
  let args := goal.getAppArgs
  let left : Q(Nat) := args[2]!
  let right : Q(Nat) := args[3]!
  let canonical : Q(Prop) := q($left ≤ $right)
  let some true ← boundedNatAttempt? (isDefEq goal canonical) | return none
  if left == q(0) then return some q(Nat.zero_le $right)
  if left == right then return some q(Nat.le_refl $left)
  -- Each alternative has its own allowance within the caller's limit, so a failed
  -- zero reduction cannot exhaust the allowance for reflexivity through an alias.
  if let some true ← boundedNatAttempt? (isDefEq left q(0)) then
    return some q(Nat.zero_le $right)
  if let some true ← boundedNatAttempt? (isDefEq left right) then
    return some q(Nat.le_refl $left)
  if let some true ← boundedNatAttempt? (isDefEq right q(Nat.succ $left)) then
    return some q(Nat.le_succ $left)
  boundedNatAttempt? do
    mapLetDeclZeta `_parameterNatLE q(LE Nat) q(inferInstance : LE Nat) fun _ => do
      mapLetDeclZeta `_parameterNatLT q(LT Nat) q(inferInstance : LT Nat) fun _ => do
      mapLetDeclZeta `_parameterNatPreorder q(Preorder Nat)
        q(inferInstance : Preorder Nat) fun _ => do
      mapLetDeclZeta `_parameterNatPartialOrder q(PartialOrder Nat)
        q(inferInstance : PartialOrder Nat) fun _ => do
      let ⟨true, proof⟩ ← Mathlib.Meta.NormNum.deriveBool canonical
        | throwError "independent natural parameter inequality was not established"
      return proof

private meta def finiteExponentBound? (goal : Expr) : MetaM (Option (Bool × Q(ℝ≥0∞))) := do
  let strict := goal.isAppOfArity ``LT.lt 4
  unless strict || goal.isAppOfArity ``LE.le 4 do return none
  let right := goal.appArg!
  unless right.isAppOfArity ``ENNReal.toReal 1 do return none
  let right : Q(ℝ) := right
  unless ← isDefEq goal (if strict then RealOrder.lt q(1) right else RealOrder.le q(1) right)
    do return none
  return some (strict, right.appArg!)

private meta partial def proveCore? (point goal : Expr) (index? : Option Expr) :
    MetaM (Option Expr) := do
  if (← Expr.depends point goal) || !(← complete goal) then return none
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let proof := declaration.toExpr
    if (← Expr.depends point proof) || !(← complete proof) then continue
    unless ← isProp declaration.type do continue
    if let some proof ← projection? proof goal index? then return some proof
  let goal ← Expr.reduceStructure goal
  if goal.isAppOfArity ``And 2 then
    let args := goal.getAppArgs
    let some left ← proveCore? point args[0]! index? | return none
    let some right ← proveCore? point args[1]! index? | return none
    return some (← mkAppM ``And.intro #[left, right])
  unless goal.isAppOfArity ``LT.lt 4 || goal.isAppOfArity ``LE.le 4 do return none
  let args := goal.getAppArgs
  if goal.isAppOfArity ``LE.le 4 && (← isDefEq args[0]! q(Nat)) then
    return ← proveNatLE? goal
  unless ← isDefEq args[0]! q(ℝ) do return none
  let left : Q(ℝ) := args[2]!
  let right : Q(ℝ) := args[3]!
  let canonical := if goal.isAppOfArity ``LT.lt 4 then RealOrder.lt left right
    else RealOrder.le left right
  unless ← isDefEq goal canonical do return none
  if let some (strict, extended) ← finiteExponentBound? goal then
    if extended.isAppOfArity ``ENNReal.ofReal 1 then
      let real : Q(ℝ) := extended.appArg!
      let bound := if strict then RealOrder.lt q(1) real else RealOrder.le q(1) real
      if let some proof ← proveCore? point bound index? then
        let rule := if strict then ``one_lt_toReal_ofReal else ``one_le_toReal_ofReal
        return some (← mkAppM rule #[proof])
    let bound := if strict then q(1 < $extended) else q(1 ≤ $extended)
    if let some proof ← proveCore? point bound index? then
      let finite ← match ← proveCore? point q($extended ≠ (⊤ : ℝ≥0∞)) index? with
        | some finite => pure (some finite)
        | none =>
          (← proveCore? point q($extended < (⊤ : ℝ≥0∞)) index?).mapM
            fun proof => mkAppM ``ne_of_lt #[proof]
      if let some finite := finite then
        let rule := if strict then ``one_lt_toReal_of_lt else ``one_le_toReal_of_le
        return some (← mkAppM rule #[proof, finite])
    if !strict then
      if let some proof ← proveCore? point (RealOrder.lt q(1) right) index? then
        return some (← mkAppM ``le_of_lt #[proof])
  let context ← readThe Core.Context
  let localLimit := (← IO.getNumHeartbeats) - context.initHeartbeats + 2_000_000
  let limit := if context.maxHeartbeats == 0 then localLimit else min context.maxHeartbeats localLimit
  try
    let proof ← RealOrder.withInstances do
      let result ← withTheReader Core.Context
        (fun context => { context with maxHeartbeats := limit }) <|
        do
          let normalized ← normalizeToReal goal
          match ← Mathlib.Meta.NormNum.deriveBool normalized.expr with
          | ⟨true, proof⟩ => pure (some (← normalized.mkEqMPR proof))
          | _ => pure none
      match result with
      | some proof => pure proof
      | _ => throwError "independent parameter inequality was not established"
    return some proof
  catch _ => return none

/-- Prove parameter conditions from independent hypotheses, one supplied `Fin` index,
elementary natural bounds, finite exponent bounds, or bounded numerical evaluation.
Reject unresolved inputs. -/
meta def proveIndependent? (point goal : Expr) (index? : Option Expr := none) :
    MetaM (Option Expr) := do
  let result ← State.withIsolatedMVars do
    if let some index := index? then
      if (← Expr.depends point index) || !(← complete index) then return .error ()
      unless (← whnf (← inferType index)).isAppOfArity ``Fin 1 do return .error ()
    let some proof ← proveCore? point goal index? | return .error ()
    if (← Expr.depends point proof) || !(← complete proof) then return .error ()
    unless ← isDefEq (← inferType proof) goal do return .error ()
    checkWithKernel proof
    return .ok proof
  return result.toOption

/-- Use independent evidence for a natural or finite exponent bound after charging the caller. -/
meta def proveParameterBound? (point goal : Expr) (spend : MetaM Bool) :
    MetaM (Option Expr) := do
  let goal ← instantiateMVars goal
  let natural := goal.isAppOfArity ``LE.le 4 && goal.getAppArgs[0]!.isConstOf ``Nat
  unless !goal.hasMVar && (natural || (← finiteExponentBound? goal).isSome) && (← spend)
    do return none
  proveIndependent? point (← zetaReduce goal (beta := false))

theorem nonnegOfPositive {value : ℝ} (h : 0 < value) : 0 ≤ value :=
  le_of_lt h

/-- Prove the sign of an independent real constant from an independent local
hypothesis or bounded numeral/rational evaluation, using canonical real order. -/
meta def constantSign? (point value : Expr) (strict : Bool)
    (index? : Option Expr := none) : MetaM (Option Expr) := do
  if (← Expr.depends point value) || (← Expr.hasUnresolved value) then return none
  let value : Q(ℝ) := value
  let obligation := if strict then RealOrder.lt q(0) value else RealOrder.le q(0) value
  -- Prove the sign of canonical `Real.zero` by reflexivity.
  if !strict && (← isDefEq value q((0 : ℝ))) then return some q(le_refl (0 : ℝ))
  if let some proof ← proveIndependent? point obligation index? then return some proof
  if !strict then
    if let some positive ← proveIndependent? point (RealOrder.lt q(0) value) index? then
      return some (← mkAppM ``nonnegOfPositive #[positive])
  return none

end Morew.Elab.Evidence
