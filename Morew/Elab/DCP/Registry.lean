/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atom
public import Morew.Elab.Rewrite.Registry
public meta import Morew.DCP.Curvature
public meta import Morew.Elab.DCP.Reduction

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
  /-- The exponent type of a power with a known natural or real exponent. -/
  exponentType? : Option Name := none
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
  /-- The exponent type of an outer power with a known natural or real exponent. -/
  exponentType? : Option Name := none
  /-- Curvature exposed as a constructor without instantiating parameters. -/
  curvature? : Option Curvature := none
  /-- Canonical natural literals by argument position. -/
  natLiterals : Array (Nat × Nat) := #[]
  /-- Fixed operation heads in real-valued operands. -/
  operandHeads : Array OperandHead := #[]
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

-- Leave aliases and unresolved exponent types for full typed matching.
private def powerExponentType? (expression : Expr) : Option Name := do
  guard (expression.isAppOfArity ``HPow.hPow 6)
  let name ← expression.getAppArgs[1]!.consumeMData.constName?
  guard (name == ``Nat || name == ``Real)
  return name

private def powerExponentMatches (expected : Option Name) (expression : Expr) : Bool :=
  expected.all fun name => (powerExponentType? expression).all (· == name)

-- Structural reduction preserves these operation heads.
private def operandHead? (expression : Expr) : Option Name := do
  let head ← expression.consumeMData.getAppFn.constName?
  guard (#[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``Neg.neg,
    `Real.exp, `Real.log, `Real.rpow, `Morew.Fn.norm2, `dotProduct, `Matrix.det,
    ``Finset.sum].contains head)
  return head

private partial def operandHeads (expression : Expr) : MetaM (Array OperandHead) := do
  let mut heads := #[]
  let arguments := expression.getAppArgs
  for argument in arguments, position in [:arguments.size] do
    let argument ← Reduction.structural argument
    let some name := operandHead? argument | continue
    unless (← inferType argument).isConstOf ``Real do continue
    heads := heads.push {
      position, name, exponentType? := powerExponentType? argument, operands := ← operandHeads argument }
  return heads

-- An unfinished structural probe leaves the candidate available for typed matching.
private def probeOperands (action : MetaM (Array Entry)) (candidates : Array Entry) :
    MetaM (Array Entry) := do
  let context ← readThe Core.Context
  let elapsed := (← IO.getNumHeartbeats) - context.initHeartbeats
  let allowance := if context.maxHeartbeats == 0 then 100_000
    else min 100_000 ((context.maxHeartbeats - elapsed) / 32)
  if allowance == 0 then return candidates
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun context => { context with maxHeartbeats := elapsed + allowance })
      (withoutModifyingState (withNewMCtxDepth do
        let result ← action
        Core.checkSystem "DCP operand discovery"
        return result)))
    fun exception => do
      if exception.isMaxRecDepth then return candidates
      unless exception.isMaxHeartbeat do throw exception
      Core.checkMaxHeartbeats "DCP operand discovery"
      return candidates

private partial def operandHeadMismatch (reduceSource : Expr → MetaM Expr)
    (arguments : Array Expr) (expected : OperandHead) : MetaM Bool := do
  Core.checkSystem "DCP operand discovery"
  let some expression := arguments[expected.position]? | return false
  let expression := expression.consumeMData
  let some expression ←
      if expression.getAppFn.isConstOf expected.name then pure (some expression)
      else try some <$> reduceSource expression catch _ => pure none
    | return false
  Core.checkSystem "DCP operand discovery"
  let head := expression.getAppFn
  if head.isConstOf expected.name then
    unless powerExponentMatches expected.exponentType? expression do return true
    return ← expected.operands.anyM (operandHeadMismatch reduceSource expression.getAppArgs)
  -- The structural view can still resolve an open or unresolved expression later.
  return !expression.hasMVar && !expression.hasLooseBVars && (head.isConst || head.isFVar || head.isProj)

private def entry (declaration : Name) : MetaM Entry := do
  let information ← getConstInfo declaration
  forallTelescopeReducing information.type fun _ type => do
    let (inputType, _, curvature, function) ← atom type
    withLocalDeclD `input inputType fun input => do
      let body ← Reduction.structural (mkApp function input)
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
        declaration, head, curvature?, natLiterals, operandHeads
        arity? := some arguments.size, exponentType? := powerExponentType? body }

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
  let body ← Reduction.structural body
  return (← entriesForHead body).map (·.declaration)

/-- Discover entries for a reduced source application. Use the caller's matching view
to exclude fixed operand mismatches before charging for typed matching. Enable
`cacheReductions` for a deterministic structural reduction of complete operands. -/
def candidateEntries (body : Expr) (reduceSource : Expr → MetaM Expr :=
    fun expression => Reduction.structural expression (Core.checkSystem "DCP operand discovery"))
    (cacheReductions : Bool := false) :
    MetaM (Array Entry) := do
  let body ← Reduction.structural body
  let arguments := body.getAppArgs
  let candidates := (← entriesForHead body).filter fun entry =>
    entry.arity?.all (· == arguments.size) &&
    powerExponentMatches entry.exponentType? body &&
    (entry.natLiterals.all fun (position, expected) =>
      (arguments[position]?.bind natLiteral?).all (· == expected))
  unless candidates.any (fun entry => !entry.operandHeads.isEmpty) do return candidates
  probeOperands (do
    let reduceSource ← if cacheReductions && candidates.size > 1 then do
      let cache ← IO.mkRef ({} : ExprMap Expr)
      pure fun operand => do
        if let some reduced := (← cache.get)[operand]? then return reduced
        let reduced ← reduceSource operand
        unless operand.hasLooseBVars || reduced.hasLooseBVars do
          unless (← Expr.hasUnresolvedStrict operand) || (← Expr.hasUnresolvedStrict reduced) do
            cache.modify (·.insert operand reduced)
        return reduced
    else pure reduceSource
    candidates.filterM fun entry => do
      Core.checkSystem "DCP operand discovery"
      return !(← entry.operandHeads.anyM (operandHeadMismatch reduceSource arguments))) candidates

end Morew.Elab.DCP.Registry
