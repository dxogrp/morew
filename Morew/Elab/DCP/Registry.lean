/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Curvature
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

/-- Persistent atom declarations with ordinary Lean attribute scope. -/
initialize extension : SimpleScopedEnvExtension Entry (Array Entry) ←
  registerSimpleScopedEnvExtension {
    name := `morewDCPRegistry
    initial := #[]
    addEntry := fun entries value =>
      if entries.any (·.declaration == value.declaration) then entries else entries.push value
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
    modifyEnv fun env => extension.modifyState env fun entries =>
      entries.filter (·.declaration != declaration) }

/-- Active atoms in an order independent of registration and import order. -/
def entries : CoreM (Array Entry) := do
  return (extension.getState (← getEnv)).qsort fun a b =>
    a.declaration.toString < b.declaration.toString

/-- Discover matching heads; complete typed matching and certification follow. -/
def candidates (body : Expr) : MetaM (Array Name) := do
  let body ← Morew.Elab.Rewrite.Registry.structural body
  let some head := body.getAppFn.constName? | return #[]
  return (← entries).filterMap fun entry =>
    if entry.head == head then some entry.declaration else none

end Morew.Elab.DCP.Registry
