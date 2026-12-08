/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atom
public import Morew.Elab.Rewrite.Registry
public meta import Morew.DCP.Curvature

/-! Scoped discovery of typed DCP atoms. Mathematical metadata remains in the
registered definitions; discovery keys do not certify a matching application. -/

public meta section

namespace Morew.Elab.DCP.Registry

open Lean Lean.Meta Morew.DCP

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
        if let some n := natLiteral? arguments[i]! then
          natLiterals := natLiterals.push (i, n)
      let curvature? ← knownCurvature? curvature
      return {
        declaration, head, curvature?, natLiterals, mayHaveRanges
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

/-- Discover entries for a reduced source application. Match requires equal outer
application arity. Two unequal canonical Nat literals cannot match definitionally.
Other operands are left to typed matching, as are unknown curvatures. -/
def candidateEntries (body : Expr) : MetaM (Array Entry) := do
  let body ← Morew.Elab.Rewrite.Registry.structural body
  let arguments := body.getAppArgs
  return (← entriesForHead body).filter fun entry =>
    entry.arity?.all (· == arguments.size) && entry.natLiterals.all fun (position, expected) =>
      match arguments[position]?.bind natLiteral? with
      | some actual => actual == expected
      | none => true

end Morew.Elab.DCP.Registry
