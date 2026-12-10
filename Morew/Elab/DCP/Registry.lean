/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atom
public import Morew.Elab.Rewrite.Registry
public meta import Morew.DCP.Curvature
public meta import Morew.Elab.Expr

/-! Scoped discovery of typed DCP atoms. Mathematical metadata remains in the
registered definitions; discovery keys do not certify a matching application. -/

public meta section

namespace Morew.Elab.DCP.Registry

open Lean Lean.Meta Morew.DCP

/-- A fixed operation at one real-valued position in an application. -/
structure OperandHead where
  /-- The argument position within the enclosing application. -/
  position : Nat
  /-- The name of the operation at this position. -/
  name : Name
  /-- Fixed operation heads within this operation's real-valued operands. -/
  operands : Array OperandHead
  deriving BEq

/-- Discovery information for a typed atom declaration. -/
structure Entry where
  /-- The declaration to instantiate and check on use. -/
  declaration : Name
  /-- The fixed head of the function applied to its input. -/
  head : Name
  /-- The normalized outer application arity, when recorded at registration. -/
  arity? : Option Nat := none
  /-- Curvature exposed as a constructor without instantiating parameters. -/
  curvature? : Option Curvature := none
  /-- Canonical natural literals by argument position. -/
  natLiterals : Array (Nat × Nat) := #[]
  /-- Fixed operation heads in real-valued operands. -/
  operandHeads : Array OperandHead := #[]
  /-- False only when a direct atom constructor has a syntactically empty range list. -/
  mayHaveRanges : Bool := true
  deriving BEq, Inhabited

/-- Read the input type, domain, curvature, and function of an indexed atom. -/
def atom (type : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let type ← whnf type
  unless type.isAppOfArity ``Morew.DCP.Atom 6 do
    throwError "expected DCP.Atom; reduced type is {type}"
  let arguments := type.getAppArgs
  return (arguments[0]!, arguments[3]!, arguments[4]!, arguments[5]!)

private def knownCurvature? (curvature : Expr) : MetaM (Option Curvature) := do
  let curvature ← Morew.Elab.Rewrite.Registry.structural curvature
  if curvature.isConstOf ``Curvature.constant then return some .constant
  if curvature.isConstOf ``Curvature.affine then return some .affine
  if curvature.isConstOf ``Curvature.convex then return some .convex
  if curvature.isConstOf ``Curvature.concave then return some .concave
  return none

private def natLiteral? (expression : Expr) : Option Nat := do
  let expression := expression.consumeMData
  if let some n := getRawNatValue? expression then return n
  guard (expression.isAppOfArity ``OfNat.ofNat 3)
  let arguments := expression.getAppArgs
  let ofNat := arguments[2]!.consumeMData
  guard (arguments[0]!.isConstOf ``Nat && ofNat.isAppOfArity ``instOfNatNat 1)
  let value ← getRawNatValue? arguments[1]!
  guard (getRawNatValue? ofNat.appArg! == some value)
  return value

-- Structural reduction preserves these operation heads.
private def operandHead? (expression : Expr) : Option Name := do
  let head ← expression.consumeMData.getAppFn.constName?
  guard (#[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``Neg.neg,
    `Real.exp, `Real.log, ``Finset.sum].contains head)
  return head

private partial def operandHeads (expression : Expr) : MetaM (Array OperandHead) := do
  let mut heads := #[]
  let arguments := expression.getAppArgs
  for argument in arguments, position in [:arguments.size] do
    let argument := argument.consumeMData
    let some name := operandHead? argument | continue
    unless (← inferType argument).isConstOf ``Real do continue
    heads := heads.push { position, name, operands := ← operandHeads argument }
  return heads

private def projectionHead (name : Name) : Bool :=
  name == ``Prod.fst || name == ``Prod.snd || name == ``Subtype.val

-- Registry and DCP source reduction can expose different heads at these applications.
private def mayReduceHead (name : Name) : MetaM Bool := do
  if projectionHead name || #[``Prod.casesOn, ``Prod.rec,
      `Morew.Problem.objective, `Morew.Problem.feasible, `Matrix.vecCons].contains name then
    return true
  return (← getMatcherInfo? name).isSome

-- Follow projections of variables while leaving constructors and other reducible forms eligible.
private partial def rigidLocalHead (expression : Expr) : MetaM Bool := do
  let expression := expression.consumeMData
  match expression.getAppFn with
  | .proj _ _ value => rigidLocalHead value
  | .const name _ =>
    unless projectionHead name do return false
    let some value := expression.getAppArgs[2]? | return false
    rigidLocalHead value
  | .fvar id =>
    let some declaration := (← getLCtx).find? id | return false
    return (declaration.value? (allowNondep := true)).isNone
  | _ => return false

-- Look through structural syntax without unfolding named problem containers.
private partial def reduceOperand (expression : Expr) : MetaM Expr := do
  let expression ← Morew.Elab.Rewrite.Registry.structural expression
  if let some coordinate ← Expr.literalVectorCoordinate? expression then
    return ← reduceOperand coordinate
  return expression

-- An unfinished structural probe leaves the candidate available for typed matching.
private def reduceOperand? (expression : Expr) : MetaM (Option Expr) := do
  let context ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - context.initHeartbeats
  let allowance := if context.maxHeartbeats == 0 then 100_000
    else min 100_000 ((context.maxHeartbeats - elapsed) / 32)
  if allowance == 0 then return none
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun context => { context with maxHeartbeats := elapsed + allowance })
      (withoutModifyingState do
        try some <$> reduceOperand expression catch _ => pure none))
    fun exception => do
      if exception.isMaxRecDepth then return none
      unless exception.isMaxHeartbeat do throw exception
      Core.checkMaxHeartbeats "DCP operand discovery"
      return none

private partial def operandHeadMismatch (arguments : Array Expr) (expected : OperandHead) :
    MetaM Bool := do
  let some expression := arguments[expected.position]? | return false
  let check (expression : Expr) : MetaM (Option Bool) := do
    if let .const actual _ := expression.getAppFn then
      if actual == expected.name then
        return some (← expected.operands.anyM (operandHeadMismatch expression.getAppArgs))
      unless ← mayReduceHead actual do return some true
    if ← rigidLocalHead expression then return some true
    return none
  let expression := expression.consumeMData
  if let some mismatch ← check expression then return mismatch
  let some reduced ← reduceOperand? expression | return false
  if reduced == expression then return false
  return (← check reduced).getD false

-- Do not evaluate arbitrary certificate constructors merely to obtain discovery metadata.
private def mayHaveRanges (declaration : ConstantInfo) : Bool := Id.run do
  let .defnInfo definition := declaration | return true
  let mut value := definition.value.consumeMData
  while value.isLambda do value := value.bindingBody!.consumeMData
  unless value.isAppOfArity ``Morew.DCP.Atom.mk 9 do return true
  return !value.getAppArgs.back!.consumeMData.isAppOf ``List.nil

private def entry (declaration : Name) : MetaM Entry := do
  let information ← getConstInfo declaration
  forallTelescopeReducing information.type fun _ type => do
    let (inputType, _, curvature, function) ← atom type
    let mayHaveRanges := mayHaveRanges information
    withLocalDeclD `input inputType fun input => do
      let body ← Morew.Elab.Rewrite.Registry.structural (mkApp function input)
      let some head := body.getAppFn.constName?
        | throwError "cannot register {declaration}: the atom function must have a fixed operation head"
      let arguments := body.getAppArgs
      let mut natLiterals := #[]
      for i in [:arguments.size] do
        let argument := arguments[i]!
        if let some n := natLiteral? argument then
          natLiterals := natLiterals.push (i, n)
      let operandHeads ← operandHeads body
      let curvature? ← knownCurvature? curvature
      return {
        declaration, head, curvature?, natLiterals, operandHeads, mayHaveRanges
        arity? := some arguments.size }

/-- Active atom declarations and their operation-head index. -/
structure State where
  /-- Active declarations in registration order. -/
  all : Array Entry := #[]
  /-- Entries for each head, sorted independently of registration order. -/
  byHead : NameMap (Array Entry) := {}
  deriving Inhabited

private def State.add (state : State) (value : Entry) : State :=
  if state.all.any (·.declaration == value.declaration) then state else
  let entries := ((state.byHead.find? value.head).getD #[]).push value
  { all := state.all.push value
    byHead := state.byHead.insert value.head
      (entries.qsort fun a b => a.declaration.toString < b.declaration.toString) }

private def State.erase (state : State) (declaration : Name) : State :=
  match state.all.find? (·.declaration == declaration) with
  | none => state
  | some value =>
    let entries := ((state.byHead.find? value.head).getD #[]).filter (·.declaration != declaration)
    { all := state.all.filter (·.declaration != declaration)
      byHead := if entries.isEmpty then state.byHead.erase value.head
        else state.byHead.insert value.head entries }

/-- Persistent atom declarations with ordinary Lean attribute scope. -/
initialize extension : SimpleScopedEnvExtension Entry State ←
  registerSimpleScopedEnvExtension {
    name := `morewDCPRegistry
    initial := {}
    addEntry := State.add
    exportEntry? := fun _ entry =>
      if isPrivateName entry.declaration then ⟨none, none, some entry⟩
      else .uniform (some entry) }

initialize registerBuiltinAttribute {
  name := `morew_dcp
  descr := "typed DCP atom"
  applicationTime := .afterCompilation
  add := fun declaration stx kind => MetaM.run' do
    Attribute.Builtin.ensureNoArgs stx
    extension.add (← entry declaration) kind
  erase := fun declaration =>
    modifyEnv fun env => extension.modifyState env (·.erase declaration) }

/-- Active atoms in an order independent of registration and import order. -/
def entries : CoreM (Array Entry) := do
  return (extension.getState (← getEnv)).all.qsort fun a b =>
    a.declaration.toString < b.declaration.toString

private def entriesForHead (body : Expr) : CoreM (Array Entry) := do
  let some head := body.getAppFn.constName? | return #[]
  return ((extension.getState (← getEnv)).byHead.find? head).getD #[]

/-- Discover matching heads; complete typed matching and certification follow. -/
def candidates (body : Expr) : MetaM (Array Name) := do
  let body ← Morew.Elab.Rewrite.Registry.structural body
  return (← entriesForHead body).map (·.declaration)

/-- Discover entries for a reduced source application. Exclude mismatched outer arities,
canonical natural literals, and fixed operand heads. Typed matching checks the remaining
applications and their operation instances. -/
def candidateEntries (body : Expr) : MetaM (Array Entry) := do
  let body ← Morew.Elab.Rewrite.Registry.structural body
  let arguments := body.getAppArgs
  let candidates := (← entriesForHead body).filter fun entry =>
    entry.arity?.all (· == arguments.size) &&
    (entry.natLiterals.all fun (position, expected) =>
      (arguments[position]?.bind natLiteral?).all (· == expected))
  candidates.filterM fun entry => return !(← entry.operandHeads.anyM (operandHeadMismatch arguments))

end Morew.Elab.DCP.Registry
