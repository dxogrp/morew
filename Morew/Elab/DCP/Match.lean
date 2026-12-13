/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Registry
public import Mathlib.Data.Fin.VecNotation
public meta import Morew.DCP.Atom
public meta import Morew.Elab.DCP.Evidence
public meta import Morew.Elab.Expr
public meta import Morew.Elab.State

/-! Instantiate typed atoms against complete source expressions. Preserve named
operation heads and their actual instances, and leave caller metavariables fixed. -/

public meta section

namespace Morew.Elab.DCP.Match

open Lean Lean.Meta

/-- A completely instantiated atom and its extracted source argument. -/
structure Application where
  /-- The applied typed atom, including its fixed parameters. -/
  atom : Expr
  /-- Its certified input domain. -/
  domain : Expr
  /-- Its certified curvature. -/
  curvature : Morew.DCP.Curvature
  /-- Its outer mathematical function. -/
  function : Expr
  /-- The type of its input. -/
  inputType : Expr
  /-- The source argument, possibly depending on the decision point. -/
  argument : Expr

/-- Work limits for a single typed match. -/
structure Context where
  /-- Local parameters shared by all matches in this binder scope. -/
  parameters? : Option Evidence.Search.Facts := none
  /-- Maximum number of fields or coordinates extracted from a source. -/
  maxCoordinates : Nat := 4096
  /-- Charge the enclosing analysis before allocating input coordinates. -/
  chargeCoordinates : Nat → MetaM Bool := fun _ => pure true
  /-- Charge the enclosing analysis for independent premise checks. -/
  chargeEvidence : MetaM Bool := pure true

private structure InputEquation where
  expected : Expr
  actual : Expr
  field? : Option Nat
  coordinate? : Option Nat
  value? : Option Expr

-- Structural matching binds the whole input, when present. Its projections
-- and indexed occurrences are equations to validate after the traversal.
private structure Capture where
  placeholder : Expr
  argument : Expr
  equations : IO.Ref (Array InputEquation)

private def Capture.resolve (input : Capture) (expression : Expr) : Expr :=
  expression.replaceFVar input.placeholder input.argument

private partial def inputRoot (expression : Expr) : Expr :=
  match expression.getAppFn with
  | .proj _ _ value => inputRoot value
  | head => head

-- A vector input applied to an opened Fin index can determine the complete coordinate function.
private def captureIndex? (input expected type : Expr) (indices : Array Expr) :
    MetaM (Option Expr) := do
  let .app function index := expected | return none
  unless function == input && !indices.isEmpty do return none
  withNewMCtxDepth do
    let index ← Normalize.structural index
    unless ← isDefEq type (mkConst ``Real) do return none
    let indexType ← whnf (← inferType index)
    unless indexType.isAppOfArity ``Fin 1 do return none
    if indices.contains index then return some index
    -- Recover the binder from constructor reconstructions and standard Fin casts.
    withImplicit <| indices.findM? fun binder => do
      unless ← isDefEq indexType (← inferType binder) do return false
      isDefEq index binder

private def Capture.record (input : Capture) (expected actual type : Expr)
    (indices : Array Expr) : MetaM Unit := do
  let head := expected.getAppFn
  let field? := match head with
    | .proj ``Prod i value => if value == input.placeholder then some i else none
    | _ => none
  let mut value? := if field?.isSome && !expected.isApp then some actual else none
  let mut coordinate? := none
  if expected.isApp && (head == input.placeholder || field? == some 0) then
    if let some index ← captureIndex? head expected type indices then
      value? := some (← mkLambdaFVars #[index] actual)
    else if expected.getAppNumArgs == 1 && head == input.placeholder then
      let arg := expected.appArg!
      if (← whnf (← inferType arg)).isAppOfArity ``Fin 1 then
        coordinate? ← getNatValue? (← whnf (← mkAppM ``Fin.val #[arg]))
        if coordinate?.isSome then value? := some actual
  -- A captured value must be independent of all remaining pattern binders.
  value? := value?.filter fun v => !indices.any (fun i => v.containsFVar i.fvarId!)
  let expected ← mkLambdaFVars indices expected
  let actual ← mkLambdaFVars indices actual
  input.equations.modify (·.push { expected, actual, field?, coordinate?, value? })

-- Definitional equality is used beneath equal operation heads, never to replace
-- a source operation by an unrelated implementation before matching its instances.
private partial def matchValue (point : Expr) (input : Capture)
    (expected actual : Expr) (indices : Array Expr := #[]) : MetaM Unit := do
  let expected ← Normalize.structural expected
  if expected == input.placeholder then
    let argument ← instantiateMVars input.argument
    unless ← Normalize.isDefEqSource argument actual do
      throwError "atom input does not match {actual}"
    return
  if expected.isMVar then
    unless ← isDefEq expected actual do
      throwError "atom argument does not match {actual}"
    return
  if (← getNatValue? expected).isSome then
    unless ← isDefEq expected actual do
      throwError "atom numeral does not match {actual}"
    return
  let value := input.resolve expected
  let type ← inferType value
  if (← isProp type) || ((← isType value) && !(← isProp value)) ||
      (← isClass? type).isSome then
    unless ← isDefEq value actual do
      throwError "atom type or operation instance does not match {actual}"
    return
  if inputRoot expected == input.placeholder then
    input.record expected actual type indices
    return
  let actual ← Normalize.reduce point actual false
  match expected, actual with
  | .lam _ domain body _, .lam _ otherDomain otherBody _ =>
    let domain := input.resolve domain
    unless ← isDefEq domain otherDomain do throwError "atom binder types differ"
    withLocalDeclD `index domain fun index =>
      matchValue point input (body.instantiate1 index) (otherBody.instantiate1 index)
        (indices.push index)
  | .lam _ domain body _, _ =>
    withLocalDeclD `index (input.resolve domain) fun index =>
      matchValue point input (body.instantiate1 index) (mkApp actual index)
        (indices.push index)
  | _, .lam _ domain body _ =>
    withLocalDeclD `index domain fun index =>
      matchValue point input (mkApp expected index) (body.instantiate1 index)
        (indices.push index)
  | .proj name index value, .proj otherName otherIndex otherValue =>
    unless name == otherName && index == otherIndex do
      throwError "atom projection does not match {actual}"
    matchValue point input value otherValue indices
  | .const name _, .const otherName _ =>
    unless name == otherName && (← isDefEq expected actual) do
      throwError "atom operation does not match {actual}"
  | _, _ =>
    if expected.isApp || actual.isApp then
      let expectedHead := expected.getAppFn
      let actualHead := actual.getAppFn
      let sameHead := match expectedHead, actualHead with
        | .const name _, .const otherName _ => name == otherName
        | first, second => first == second
      unless sameHead && expected.getAppNumArgs == actual.getAppNumArgs do
        throwError "atom expression does not match {actual}"
      let expectedArguments := expected.getAppArgs
      let actualArguments := actual.getAppArgs
      for i in [:expectedArguments.size] do
        matchValue point input expectedArguments[i]! actualArguments[i]! indices
    else unless expected == actual do
      throwError "atom expression does not match {actual}"

private def supportedProduct (inputType : Expr) : MetaM Bool := do
  let inputType ← whnf inputType
  unless inputType.isAppOfArity ``Prod 2 do return false
  let args := inputType.getAppArgs
  let vector := args[0]!
  let second := args[1]!
  let scalar ← isDefEq second (mkConst ``Real)
  if let .forallE _ index value _ ← whnf vector then
    let index ← whnf index
    unless index.isAppOfArity ``Fin 1 && !value.hasLooseBVars do return false
    unless ← isDefEq value (mkConst ``Real) do return false
    unless scalar do
      let some n ← Expr.squareRealMatrixDimension? second | return false
      unless ← isDefEq n index.appArg! do return false
  else unless scalar && ((← isDefEq vector (mkConst ``Real)) ||
      (← Expr.euclideanDimension? vector).isSome) do return false
  return true

private def Context.allocate (ctx : Context) (size : Nat) : MetaM Unit := do
  unless (← ctx.chargeCoordinates size) && size ≤ ctx.maxCoordinates do
    throwError "atom input allocation exceeds the coordinate limit"

-- A common source vector keeps its domain evidence. Rebuilding it from its
-- coordinates need not give a definitionally equal function.
private def Capture.sourceVector? (input : Capture) (inputType : Expr)
    (equations : Array InputEquation) : MetaM (Option Expr) :=
  withoutModifyingState do
    let mut source? := none
    for eq in equations do
      unless eq.coordinate?.isSome do return none
      let some value := eq.value? | return none
      let .app vector _ := value.consumeMData | return none
      if let some source := source? then
        unless vector == source do return none
      else
        unless ← isDefEq (← inferType vector) inputType do return none
        source? := some vector
      let expected := eq.expected.replaceFVar input.placeholder vector
      unless ← Normalize.isDefEqSource expected eq.actual do return none
    return source?

/-- A literal coordinate pattern must determine each coordinate of the input. -/
private def coordinates (ctx : Context) (inputType : Expr) (equations : Array InputEquation) :
    MetaM Expr := do
  let .forallE _ indexType scalar _ ← whnf inputType
    | throwError "the atom has no supported coordinate template"
  unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
    throwError "coordinate atom inputs must be real-valued"
  let indexType ← whnf indexType
  unless indexType.isAppOfArity ``Fin 1 do
    throwError "coordinate atom inputs must be indexed by Fin"
  let some n ← getNatValue? (← whnf indexType.appArg!)
    | throwError "coordinate atom inputs require a literal Fin dimension"
  let mut values : Std.HashMap Nat Expr := {}
  for eq in equations do
    let some i := eq.coordinate? | throwError "atom coordinate indices must be literal"
    unless i < n do throwError "atom coordinate index is out of bounds"
    if let some value := eq.value? then
      if !values.contains i then values := values.insert i value
  unless values.size == n do
    throwError "the atom template does not determine every input coordinate"
  ctx.allocate n
  let real := mkConst ``Real
  let mut argument ← mkAppOptM ``Matrix.vecEmpty #[some real]
  for i in [:n] do
    argument ← mkAppM ``Matrix.vecCons #[values[n - i - 1]!, argument]
  return argument

-- Choose the input shape once. An indexed binder fixes a function, two
-- product projections fix a pair, and a complete literal family fixes a vector.
private def Capture.finish (input : Capture) (ctx : Context) (inputType : Expr) : MetaM Unit := do
  let equations ← input.equations.get
  if (← instantiateMVars input.argument).isMVar then
    if equations.isEmpty then throwError "the atom template does not determine its input"
    let argument ← if equations.all (·.field?.isSome) then do
        unless ← supportedProduct inputType do throwError "unsupported atom product input"
        let field := fun i => equations.findSome? fun eq =>
          if eq.field? == some i then eq.value? else none
        let some a := field 0 | throwError "the atom template does not determine the first field"
        let some b := field 1 | throwError "the atom template does not determine the second field"
        ctx.allocate 2
        mkAppM ``Prod.mk #[a, b]
      else if let some value := equations.findSome? fun eq =>
          if eq.coordinate?.isNone && eq.field?.isNone then eq.value? else none then
        pure value
      else if let some vector ← input.sourceVector? inputType equations then
        pure vector
      else coordinates ctx inputType equations
    unless ← isDefEq (← inferType argument) inputType do
      throwError "the reconstructed atom input has the wrong type"
    input.argument.mvarId!.assign argument
  for eq in equations do
    let expected ← instantiateMVars (input.resolve eq.expected)
    unless ← Normalize.isDefEqSource expected eq.actual do
      throwError "atom input does not match {eq.actual}"

private def solveParameter (point argument : Expr) (ctx : Context) : MetaM Unit := do
  let argument ← instantiateMVars argument
  unless argument.isMVar do return
  let type ← instantiateMVars (← inferType argument)
  if (← Expr.hasUnresolved type) || (← Expr.depends point type) then return
  if (← isClass? type).isSome then
    if let some inst ← synthInstance? type then
      unless ← Expr.depends point inst do argument.mvarId!.assign inst
  else if ← isProp type then
    let proof? ← match ← Morew.Elab.Evidence.proveParameterBound? point type ctx.chargeEvidence with
      | some proof => pure (some proof)
      | none => do
        let result ← Evidence.Search.prove type { charge := ctx.chargeEvidence } ctx.parameters?
        pure result.toOption
    if let some proof := proof? then
      if (← Morew.Elab.Evidence.complete proof) && !(← Expr.depends point proof) then
        unless ← isDefEq (← inferType proof) type do
          throwError "atom premise evidence proves the wrong proposition"
        checkWithKernel proof
        argument.mvarId!.assign proof

private def missingPremiseTag : Name := `morew.dcp.missingAtomPremise

/-- Recognize a missing independent premise of a structurally matched atom. -/
def isMissingPremise (reason : MessageData) : Bool :=
  reason.hasTag (· == missingPremiseTag)

-- Diagnose a concrete proof obligation only once the other atom data is determined.
private def missingPremise? (point : Expr) (parameters : Array Expr) : MetaM (Option Expr) := do
  let mut missing? := none
  for parameter in parameters do
    let parameter ← instantiateMVars parameter
    if parameter.isMVar then
      let type ← inferType parameter
      unless ← isProp type do return none
      if missing?.isNone && !(← Expr.hasUnresolvedStrict type) && !(← Expr.depends point type) then
        missing? := some type
    else if ← Expr.hasUnresolvedStrict parameter then
      return none
  return missing?

private def checkSource (body : Expr) : MetaM Unit := do
  if (← Expr.hasUnresolvedStrict body) || (← Morew.Elab.Evidence.hasPlaceholders body) then
    throwError "the source expression contains unresolved terms or proof placeholders"

private def instantiate (original point body : Expr) (ctx : Context) : MetaM Application := do
  let (parameters, _, type) ← forallMetaTelescopeReducing (← inferType original)
  let atom := mkAppN original parameters
  let (inputType, _, _, function) ← Registry.atom type
  let argument ← mkFreshExprMVar inputType
  withLocalDeclD `input inputType fun placeholder => do
    let input : Capture := { placeholder, argument, equations := ← IO.mkRef #[] }
    matchValue point input (mkApp function placeholder) body
    input.finish ctx inputType
  for parameter in parameters do solveParameter point parameter ctx
  let atom ← instantiateMVars atom
  let argument ← instantiateMVars argument
  if (← Expr.hasUnresolvedStrict atom) || (← Morew.Elab.Evidence.hasPlaceholders atom) then
    unless (← Expr.hasUnresolvedStrict argument) || (← Expr.depends point atom) do
      if let some premise ← missingPremise? point parameters then
        throwError (.tagged missingPremiseTag m!"missing evidence for atom premise {premise}")
    throwError "the atom contains unresolved parameters or missing independent premises"
  if ← Expr.depends point atom then
    throwError "fixed atom parameters and premises depend on the decision point"
  if ← Expr.hasUnresolvedStrict argument then
    throwError "the atom template does not determine every input coordinate"
  let (inputType, domain, curvature, function) ← Registry.atom (← inferType atom)
  unless ← isDefEq (← inferType argument) inputType do
    throwError "the reconstructed atom input has the wrong type"
  unless ← Normalize.isDefEqSource (mkApp function argument) body do
    throwError "the atom does not describe the complete source expression"
  checkWithKernel atom
  checkWithKernel argument
  let some curvature := Normalize.curvature? (← whnf curvature)
    | throwError "the atom curvature is unresolved"
  return { atom, argument, inputType, domain, function, curvature }

private def checked (prepare : MetaM Expr) (point body : Expr) (ctx : Context) :
    MetaM (Except Expr.Error Application) :=
  State.withIsolatedMVars do
    try
      let original ← prepare
      checkSource body
      return .ok (← instantiate original point body ctx)
    catch exception =>
      if exception.isInterrupt || exception.isMaxRecDepth || exception.isMaxHeartbeat then
        throw exception
      return .error { expression := body, reason := ← addMessageContext exception.toMessageData }

/-- Match a complete atom certificate without registry fallback. -/
def certificate (atom point body : Expr) (context : Context := {}) :
    MetaM (Except Expr.Error Application) :=
  checked (do
    if (← Expr.hasUnresolvedStrict atom) || (← Morew.Elab.Evidence.hasPlaceholders atom) then
      throwError "the supplied atom certificate contains unresolved terms or proof placeholders"
    let _ ← Registry.atom (← inferType atom)
    pure atom) point body context

/-- Instantiate exactly the selected declaration, registered or otherwise. -/
def declaration (name : Name) (point body : Expr) (context : Context := {}) :
    MetaM (Except Expr.Error Application) :=
  checked (mkConstWithFreshMVarLevels name) point body context

end Morew.Elab.DCP.Match
