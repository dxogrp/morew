/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Atom
public import Morew.Elab.Rewrite.Registry

/-! Scoped discovery of typed DCP atoms. Mathematical metadata remains in the
registered definitions; discovery keys do not certify a matching application. -/

public meta section

namespace Morew.Elab.DCP.Registry

open Lean Lean.Meta

/-- Discovery information for a typed atom declaration. -/
structure Entry where
  /-- The declaration to instantiate and check on use. -/
  declaration : Name
  /-- The fixed head of the function applied to its input. -/
  head : Name
  deriving BEq, Inhabited

/-- Read the input type, domain, curvature, and function of an indexed atom. -/
def atom (type : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let type ← whnf type
  unless type.isAppOfArity ``Morew.DCP.Atom 6 do
    throwError "expected DCP.Atom; reduced type is {type}"
  let arguments := type.getAppArgs
  return (arguments[0]!, arguments[3]!, arguments[4]!, arguments[5]!)

private def entry (declaration : Name) : MetaM Entry := do
  forallTelescopeReducing (← getConstInfo declaration).type fun _ type => do
    let (inputType, _, _, function) ← atom type
    withLocalDeclD `input inputType fun input => do
      let body ← Morew.Elab.Rewrite.Registry.structural (mkApp function input)
      let some head := body.getAppFn.constName?
        | throwError "cannot register {declaration}: the atom function must have a fixed operation head"
      return { declaration, head }

/-- Active atom declarations and their operation-head index. -/
structure State where
  /-- Active declarations in registration order. -/
  all : Array Entry := #[]
  /-- Declaration names for each head, sorted independently of registration order. -/
  byHead : NameMap (Array Name) := {}
  deriving Inhabited

private def State.add (state : State) (value : Entry) : State :=
  if state.all.any (·.declaration == value.declaration) then state else
  let names := ((state.byHead.find? value.head).getD #[]).push value.declaration
  { all := state.all.push value
    byHead := state.byHead.insert value.head (names.qsort fun a b => a.toString < b.toString) }

private def State.erase (state : State) (declaration : Name) : State :=
  match state.all.find? (·.declaration == declaration) with
  | none => state
  | some value =>
    let names := ((state.byHead.find? value.head).getD #[]).filter (· != declaration)
    { all := state.all.filter (·.declaration != declaration)
      byHead := if names.isEmpty then state.byHead.erase value.head
        else state.byHead.insert value.head names }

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

/-- Discover matching heads; complete typed matching and certification follow. -/
def candidates (body : Expr) : MetaM (Array Name) := do
  let body ← Morew.Elab.Rewrite.Registry.structural body
  let some head := body.getAppFn.constName? | return #[]
  return ((extension.getState (← getEnv)).byHead.find? head).getD #[]

end Morew.Elab.DCP.Registry
