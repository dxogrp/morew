/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public meta import Qq
public import Morew.Elab.Reformulation.State
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public meta import Lean.Meta.Tactic.Simp.Main

/-! Stable replay syntax and rendering for reformulation presentations. -/

public meta section

namespace Morew.Elab.Reformulation

open Lean Lean.Meta Lean.Elab Lean.Elab.Command Lean.Elab.Term Lean.Parser Qq

/-- Presentation rendering contexts. -/
inductive ViewMode where
  /-- Fully explicit, fixed-reference syntax. -/
  | exact
  /-- A compact display. -/
  | compact
  /-- A detailed display. -/
  | detailed

/-- Optional rendering functions for conic or NLP representations. -/
structure ViewHooks where
  /-- Select expression printers for the requested display format. -/
  options : ViewMode → Options → Options := fun _ => id
  /-- Expand a stored conic or NLP expression for display. -/
  prepareReadable : Expr → MetaM (Option Expr) := fun _ => pure none
  /-- Construct optional mathematical notation from the final typed constraints. -/
  mathematicalRows : Array Expr → (Expr → TermElabM Syntax) →
      TermElabM (Array (Option Morew.Syntax.PowerChainRow)) :=
    fun rows _ => pure (Array.replicate rows.size none)

private unsafe def mkViewAttributeUnsafe (ref : Name) : IO (KeyedDeclsAttribute ViewHooks) :=
  KeyedDeclsAttribute.init {
    name := `morew_reformulation_view
    descr := "internal reformulation presentation provider"
    valueTypeName := ``ViewHooks
  } ref

@[implemented_by mkViewAttributeUnsafe]
private opaque mkViewAttribute (ref : Name) : IO (KeyedDeclsAttribute ViewHooks)

/-- Import-persistent internal presentation provider registry. -/
initialize viewAttribute : KeyedDeclsAttribute ViewHooks ← mkViewAttribute decl_name%

/-- Internal provider lookup shared with presentation reconstruction. -/
def View.Rendering.viewHooks : CoreM ViewHooks := do
  match viewAttribute.getValues (← getEnv) `presentation with
  | [] => pure {}
  | [hooks] => pure hooks
  | _ => throwError "multiple internal reformulation presentation providers registered"

/-- Internal option shared by compact rendering and presentation reconstruction. -/
def View.Rendering.compactIndexProofsOption : Name :=
  `Morew.Elab.Reformulation.compactIndexProofs

/-- Internal display option; replay syntax retains explicit coordinate fields. -/
def View.Rendering.coordinateNotationOption : Name :=
  `Morew.Elab.Reformulation.coordinateNotation

-- Mark bound proofs so their names can be omitted from compact output.
private def compactFiniteIndexProofs (expression : Expr) (replay : Bool) : MetaM Expr := do
  if replay || !(← getOptions).getBool View.Rendering.compactIndexProofsOption then return expression
  -- Remove stored syntax annotations before locating finite-index constructors.
  let expression ← erasePatternRefAnnotations expression
  Meta.transform expression (post := fun value => do
    if value.isAppOfArity ``Fin.mk 3 then
      let args := value.getAppArgs
      return .done (mkAppN value.getAppFn #[args[0]!, args[1]!,
        mkAnnotation `Morew.Elab.Reformulation.compactFiniteIndexProof args[2]!])
    return .continue)

private def annotatedExpr? (infos : SubExpr.PosMap Elab.Info)
    (stx : Lean.Syntax) : Option Expr := do
  let .ident (.synthetic start _ _) _ _ _ := stx | none
  match infos.get? start.byteIdx with
  | some (.ofTermInfo info) => some info.expr
  | some (.ofDelabTermInfo info) => some info.toTermInfo.expr
  | _ => none

/-- Preserve readable spelling with fixed declaration identity and capture protection. -/
private def freezePresentationConstant (stx : Lean.Syntax) (name : Name) : Lean.Syntax :=
  match (mkCIdentFrom stx stx.getId).raw with
  | .ident info raw identifier _ => .ident info raw identifier [.decl name []]
  | _ => mkCIdentFrom stx name

private partial def freezePresentationReferences
    (infos : SubExpr.PosMap Elab.Info) (binders : Array (FVarId × Name))
    (sectionReferences : Std.HashMap FVarId Name)
    (parameterInstances : Std.HashMap FVarId Lean.Syntax)
    (stx : Lean.Syntax) : Lean.Syntax :=
  if let some id := (annotatedExpr? infos stx).bind (·.fvarId?) then
    match binders.find? fun entry => entry.1 == id with
    | some (_, name) => mkIdentFrom stx name
    | none => match sectionReferences.get? id with
      | some uid => mkCIdentFrom stx uid
      | none => (parameterInstances.get? id).getD stx
  else if let some name := (annotatedExpr? infos stx).bind (·.constName?) then
    freezePresentationConstant stx name
  else
    stx.setArgs <| stx.getArgs.map fun child =>
      freezePresentationReferences infos binders sectionReferences parameterInstances child

/-- Use stable section-variable UIDs for transient semantic syntax. -/
private def sectionReferenceNames : TermElabM (Std.HashMap FVarId Name) := do
  let mut references := {}
  for (uid, sectionVar) in (← read).sectionFVars do
    if let .fvar id := sectionVar then
      references := references.insert id uid
  pure references

/-- Retain resolved constants and exact section-variable names in delaborated syntax. -/
partial def freezeConstantReferences (infos : SubExpr.PosMap Elab.Info)
    (sectionReferences : Std.HashMap FVarId Name)
    (stx : Lean.Syntax) : Lean.Syntax :=
  if let some uid :=
      ((annotatedExpr? infos stx).bind (·.fvarId?)).bind sectionReferences.get? then
    mkCIdentFrom stx uid
  else if let some name := (annotatedExpr? infos stx).bind (·.constName?) then
    mkCIdentFrom stx name
  else
    stx.setArgs <| stx.getArgs.map fun child =>
      freezeConstantReferences infos sectionReferences child

private def stabilizeExpressionSyntax (expression : Expr) : TermElabM (TSyntax `term) := do
  let hooks ← View.Rendering.viewHooks
  withOptions (fun options =>
      (hooks.options .exact options).set `pp.fullNames true |>.set `pp.privateNames true
        |>.set `pp.explicit true |>.set `pp.instances true
        |>.set `pp.proofs true |>.set `pp.tagAppFns true
        |>.set `pp.deepTerms true |>.set `pp.structureInstanceTypes true
        |>.set `pp.funBinderTypes true
        |>.set `pp.numericTypes true
        |>.set `pp.coercions false
        |>.set `pp.maxSteps (1000000 : Nat)
        |>.set `pp.fieldNotation false) do
    let (stable, infos) ← PrettyPrinter.delabCore expression {}
      PrettyPrinter.Delaborator.delab
    pure ⟨freezeConstantReferences infos (← sectionReferenceNames) stable.raw⟩

/-- Delaborate an expression with explicit arguments and fixed constant references. -/
def exactExpressionSyntax (expression : Expr) : TermElabM (TSyntax `term) := do
  let hooks ← View.Rendering.viewHooks
  withOptions (fun options => (hooks.options .exact options).set `pp.all true
      |>.set `pp.explicit true |>.set `pp.instances true
      |>.set `pp.proofs true |>.set `pp.deepTerms true
      |>.set `pp.structureInstances false |>.set `pp.beta true
      |>.set `pp.coercions false
      |>.set `pp.maxSteps (1000000 : Nat)) do
    let (stable, infos) ← PrettyPrinter.delabCore expression {}
      PrettyPrinter.Delaborator.delab
    pure ⟨freezeConstantReferences infos (← sectionReferenceNames) stable.raw⟩

/-- Elaborate and stabilize a term for reuse in generated declarations. -/
def stabilizeTerm (term : TSyntax `term) : CommandElabM (TSyntax `term) :=
  runTermElabM fun _ => do
    let expression ← elabTerm term none
    synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    if expression.hasMVar then
      throwErrorAt term "term contains unresolved metavariables"
    stabilizeExpressionSyntax expression

/-- Readable binder types with fixed global references and persistent local names. -/
def presentationTypeSyntax (type : Expr) (replay : Bool := true)
    (parameterInstances : Std.HashMap FVarId Lean.Syntax := {}) : TermElabM Lean.Syntax := do
  let type ← compactFiniteIndexProofs type replay
  -- Retain explicit class projections in auxiliary types.
  withOptions (fun options =>
      let options := options.setBool `pp.tagAppFns true
      if replay then options.setBool `pp.proofs true |>.setBool `pp.instances true
        |>.setBool `pp.deepTerms true |>.setBool `pp.explicit true
        |>.setBool `pp.numericTypes true |>.setBool `pp.funBinderTypes true
        |>.setBool `pp.fieldNotation false
        |>.setBool `pp.coercions false
      else options) do
    let (stx, infos) ← PrettyPrinter.delabCore type {}
      PrettyPrinter.Delaborator.delab
    let sectionReferences ← if replay then sectionReferenceNames else pure {}
    pure <| freezePresentationReferences infos #[]
      sectionReferences parameterInstances stx.raw

/-- Stable syntax for the semantic decision and objective-value types. -/
structure ProblemTypeSyntax where
  /-- Stable semantic decision-domain type. -/
  domain : TSyntax `term
  /-- Stable semantic objective-value type. -/
  value : TSyntax `term

/-- Recover stable type syntax directly from an already checked problem. -/
def problemTypeSyntaxFromExpression (expression : Expr) :
    TermElabM ProblemTypeSyntax := do
  let type ← whnf (← inferType expression)
  unless type.getAppFn.isConstOf ``Morew.Problem &&
      type.getAppNumArgs == 2 do
    throwError "term does not have type `Morew.Problem _ _`"
  let domain := type.getAppArgs[0]!
  let value := type.getAppArgs[1]!
  pure {
    domain := ← exactExpressionSyntax domain
    value := ← exactExpressionSyntax value
  }

/-- Internal rendering flag for stored presentations. -/
def presentationNotationOption : Name := `Morew.Elab.Reformulation.presentationNotation

-- Print operations explicitly when notation would choose different instances.
/-- Check whether ordinary notation would recover the stored operation instance. -/
def presentationInstanceResynthesizes (stored : Expr) : MetaM Bool :=
  withoutModifyingState do
    match ← trySynthInstance (← inferType stored) with
    | .some inferred => isDefEq stored inferred
    | _ => pure false

open Lean.PrettyPrinter.Delaborator Lean.PrettyPrinter.Delaborator.SubExpr in
/-- Display a coordinate of an `Lp` vector using function application notation. -/
@[delab app.WithLp.ofLp]
def delabLpCoordinate : Delab := do
  let options ← getOptions
  unless options.getBool View.Rendering.coordinateNotationOption && !options.getBool `pp.explicit do failure
  withOverApp 4 do
    let expression ← getExpr
    guard <| expression.isAppOfArity ``WithLp.ofLp 4
    let args := expression.getAppArgs
    let domain ← inferType args[2]!
    let functionType := Lean.mkLambda `_ .default domain args[1]!
    let projection := mkAppN expression.getAppFn (args.extract 0 2)
    let canonical ← mkAppOptM ``CoeFun.mk
      #[some domain, some functionType, some projection]
    guard (← presentationInstanceResynthesizes canonical)
    let value ← withNaryArg 2 delab
    let index ← withNaryArg 3 delab
    `($value $index)

private def presentationSingletonMembership (Y : Q(Type))
    (value zero : Q($Y)) : Q(Prop) :=
  q($value ∈ ({$zero} : Set $Y))

open Lean.PrettyPrinter.Delaborator Lean.PrettyPrinter.Delaborator.SubExpr in
/-- Annotate zero singleton sets with their `Set` type for unambiguous reconstruction. -/
@[delab app.Membership.mem]
def delabZeroSetMembership : Delab := do
  unless (← getOptions).getBool presentationNotationOption &&
      !(← getOptions).getBool `pp.explicit do failure
  let expression ← getExpr
  guard <| expression.isAppOfArity ``Membership.mem 5
  let args := expression.getAppArgs
  guard <| (← whnfUntil args[1]! ``Set).isSome
  let target ← whnf args[0]!
  unless target.isConstOf ``Real do
    let .forallE _ index range _ := target | failure
    let range ← whnf range
    guard <| !range.hasLooseBVars && range.isConstOf ``Real &&
      (← whnf index).isAppOfArity ``Fin 1
  let singleton := args[3]!.consumeMData
  guard <| singleton.isAppOfArity ``Singleton.singleton 4
  let singletonArgs := singleton.getAppArgs
  let zero := singletonArgs[3]!.consumeMData
  guard <| zero.isAppOfArity ``Zero.zero 2 ||
    (zero.isAppOfArity ``OfNat.ofNat 3 &&
      (zero.getAppArgs[1]! == mkRawNatLit 0 || zero.getAppArgs[1]! == mkNatLit 0))
  let template := presentationSingletonMembership args[0]! args[4]! zero
  let canonical := template.getAppArgs
  guard (← isDefEq args[2]! canonical[2]!)
  guard (← isDefEq singletonArgs[2]! canonical[3]!.getAppArgs[2]!)
  let zeroInstance := zero.getAppArgs[if zero.isAppOfArity ``Zero.zero 2 then 1 else 2]!
  unless (← presentationInstanceResynthesizes args[2]!) &&
      (← presentationInstanceResynthesizes singletonArgs[2]!) &&
      (← presentationInstanceResynthesizes zeroInstance) do
    return ← withOptions (fun options => options.setBool `pp.explicit true
      |>.setBool `pp.instances true) delabApp
  let value ← withNaryArg 4 delab
  let set ← withNaryArg 3 delab
  let type ← withNaryArg 1 delab
  `($value ∈ ($set : $type))

open Lean.PrettyPrinter.Delaborator Lean.PrettyPrinter.Delaborator.SubExpr in
private def delabStoredInstance (arity instanceIndex : Nat) : Delab := do
  unless (← getOptions).getBool presentationNotationOption &&
      !(← getOptions).getBool `pp.explicit do failure
  withOverApp arity do
    let stored := (← getExpr).getAppArgs[instanceIndex]!
    if ← presentationInstanceResynthesizes stored then failure
    withOptions (fun options => options.setBool `pp.explicit true
      |>.setBool `pp.instances true) delabApp

open Lean.PrettyPrinter.Delaborator in
/-- Retain the stored subtraction instance when notation would select another instance. -/
@[delab app.HSub.hSub]
def delabStoredSubtraction : Delab := delabStoredInstance 6 3

open Lean.PrettyPrinter.Delaborator in
/-- Retain the stored negation instance when notation would select another instance. -/
@[delab app.Neg.neg]
def delabStoredNegation : Delab := delabStoredInstance 3 1

open Lean.PrettyPrinter.Delaborator in
/-- Retain the stored zero instance when notation would select another instance. -/
@[delab app.Zero.zero]
def delabStoredZero : Delab := delabStoredInstance 2 1

open Lean.PrettyPrinter.Delaborator in
/-- Retain the stored numeral instance when notation would select another instance. -/
@[delab app.OfNat.ofNat]
def delabStoredNumeral : Delab := delabStoredInstance 3 2

open Lean.PrettyPrinter.Delaborator in
/-- Retain the stored membership instance when notation would select another instance. -/
@[delab app.Membership.mem]
def delabStoredMembership : Delab := delabStoredInstance 5 2

open Lean.PrettyPrinter.Delaborator in
/-- Retain the stored singleton instance when notation would select another instance. -/
@[delab app.Singleton.singleton]
def delabStoredSingleton : Delab := delabStoredInstance 4 2

/-- Render with fixed global references and supplied binding names. -/
def delabPresentationTerm (expression : Expr)
    (binders : Array (FVarId × Name)) (replay : Bool := true)
    (parameterInstances : Std.HashMap FVarId Lean.Syntax := {}) : TermElabM Lean.Syntax := do
  let hooks ← View.Rendering.viewHooks
  -- Omit unused analytic proof bindings only from display syntax.
  let expression ← if replay then pure expression else
    Meta.transform expression (pre := fun expression => do
      if let some prepared ← hooks.prepareReadable expression then
        return .visit prepared
      if let .letE _ type value body _ := expression then
        if !body.hasLooseBVar 0 && (← isProp type) then
          return .visit (body.instantiate1 value)
      return .continue)
  let expression ← compactFiniteIndexProofs expression replay
  -- Reserve visible model names before naming inner binders.
  withLCtx' (binders.foldl (fun context (id, name) =>
      context.setUserName id name.eraseMacroScopes) (← getLCtx)) do
  -- Retain explicit constant references and implicit arguments, including class projections.
  withOptions (fun options =>
      let options := options.setBool presentationNotationOption true |>.setBool `pp.tagAppFns true
        |>.setBool `pp.coercions.types true |>.setBool `pp.beta false
      if replay then options.setBool `pp.proofs true |>.setBool `pp.instances true
        |>.setBool `pp.deepTerms true |>.setBool `pp.explicit true
        |>.setBool `pp.funBinderTypes true |>.setBool `pp.numericTypes true
        |>.setBool `pp.structureInstanceTypes true |>.setBool `pp.fieldNotation false
        -- Omitting a field equal to its default can erase direct occurrences.
        |>.setBool `pp.structureInstances.defaults true
        -- Cast notation would infer coercions again when the stored syntax is elaborated.
        |>.setBool `pp.coercions false
      else options) do
    let (stx, infos) ← PrettyPrinter.delabCore expression {}
      PrettyPrinter.Delaborator.delab
    let sectionReferences ← if replay then sectionReferenceNames else pure {}
    pure <| freezePresentationReferences infos binders
      sectionReferences parameterInstances stx.raw

end Morew.Elab.Reformulation
