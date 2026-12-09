/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Elab.Reformulation.State
public import Morew.Elab.Reformulation.Syntax

/-! Associate each reformulation syntax kind with one command procedure supplied by an import. -/

public meta section

namespace Morew.Elab.Reformulation

open Lean Lean.Elab Lean.Elab.Command

/-- Prepare one primitive command step without committing runner state. -/
abbrev StepHandler := ReformState → Syntax → CommandElabM SurfaceStepDraft

private unsafe def mkStepAttributeUnsafe (ref : Name) : IO (KeyedDeclsAttribute StepHandler) :=
  mkElabAttribute StepHandler `builtin_morew_reformulation_step `morew_reformulation_step
    `Morew ``StepHandler "internal reformulation step" ref

@[implemented_by mkStepAttributeUnsafe]
private opaque mkStepAttribute (ref : Name) : IO (KeyedDeclsAttribute StepHandler)

/-- Registered command procedures indexed by syntax kind. -/
initialize stepAttribute : KeyedDeclsAttribute StepHandler ← mkStepAttribute decl_name%

/-- Select one registered command procedure and prepare its proposed step. -/
def prepareStep (state : ReformState) (step : Syntax) : CommandElabM SurfaceStepDraft := do
  match stepAttribute.getEntries (← getEnv) step.getKind with
  | [entry] => withRef step <| entry.value state step
  | [] =>
    let required := if step.isOfKind ``Morew.conicStep || step.isOfKind ``Morew.conicAtStep ||
        step.isOfKind ``Morew.quadConicStep then
        "Morew.Reformulation.Conic"
      else if step.isOfKind ``Morew.nlpStep || step.isOfKind ``Morew.nlpAtStep then
        "Morew.Reformulation.NLP"
      else if step.isOfKind ``Morew.dcpStep then
        "Morew.Reformulation.DCP"
      else "Morew.Reformulation.Basic"
    throwErrorAt step "reformulation step is unavailable; import {required}"
  | _ => throwErrorAt step
      "multiple internal handlers registered for reformulation step `{step.getKind}`"

end Morew.Elab.Reformulation
