/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Registry
public import Mathlib.Data.Fin.VecNotation
public meta import Morew.DCP.Atom
public meta import Morew.Elab.Evidence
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

/-- Caller-supplied proofs of decision-independent atom premises. -/
abbrev Prove := Expr → MetaM (Option Expr)

private structure InputEquation where
  expected : Expr
  actual : Expr
  indexed? : Option Expr

private structure InputOccurrences where
  bare : Bool := false
  deferred : Array InputEquation := #[]

-- Local placeholders keep their identities when structural reduction instantiates parameters.
private structure WholeInput where
  placeholder : Expr
  argument : Expr
  occurrences : IO.Ref InputOccurrences

private structure Captures where
  values : FVarIdMap Expr
  wholeInput? : Option WholeInput := none

private def Captures.resolve (captures : Captures) (expression : Expr) : Expr :=
  expression.replace fun subterm =>
    match subterm with
    | .fvar id => captures.values.get? id
    | _ => none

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
    let index ← Reduction.structural index
    unless ← isDefEq type (mkConst ``Real) do return none
    let indexType ← whnf (← inferType index)
    unless indexType.isAppOfArity ``Fin 1 do return none
    if indices.contains index then return some index
    -- Recover the binder from constructor reconstructions and standard Fin casts.
    withImplicit <| indices.findM? fun binder => do
      unless ← isDefEq indexType (← inferType binder) do return false
      isDefEq index binder

-- Definitional equality is used beneath equal operation heads, never to replace
-- a source operation by an unrelated implementation before matching its instances.
private partial def matchValue (reduceSource : Expr → MetaM Expr) (captures : Captures)
    (expected actual : Expr) (indices : Array Expr := #[]) : MetaM Unit := do
  let expected ← Reduction.structural expected
  if let .fvar id := expected then
    if let some value := captures.values.get? id then
      -- A bare vector cannot be replaced by literal coordinates. Remember this
      -- even if unification fails before we finish inspecting the template.
      if let some input := captures.wholeInput? then
        if expected == input.placeholder then
          input.occurrences.modify fun seen => { seen with bare := true }
      unless ← isDefEq value actual do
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
  let value := captures.resolve expected
  let type ← inferType value
  if (← isProp type) || ((← isType value) && !(← isProp value)) ||
      (← isClass? type).isSome then
    unless ← isDefEq value actual do
      throwError "atom type or operation instance does not match {actual}"
    return
  if let some input := captures.wholeInput? then
    if inputRoot expected == input.placeholder then
      if (← instantiateMVars input.argument).isMVar then
        -- Wait for a bare input occurrence before reconstructing it from a spine.
        let index? ← captureIndex? input.placeholder expected type indices
        let indexed? ← index?.mapM fun index => mkLambdaFVars indices (mkApp input.argument index)
        let expected ← mkLambdaFVars indices expected
        let actual ← mkLambdaFVars indices actual
        input.occurrences.modify fun seen =>
          { seen with deferred := seen.deferred.push { expected, actual, indexed? } }
      else unless ← isDefEq value actual do
        throwError "atom input does not match {actual}"
      return
  let actual ← reduceSource actual
  match expected, actual with
  | .lam _ domain body _, .lam _ otherDomain otherBody _ =>
    let domain := captures.resolve domain
    unless ← isDefEq domain otherDomain do throwError "atom binder types differ"
    withLocalDeclD `index domain fun index =>
      matchValue reduceSource captures (body.instantiate1 index) (otherBody.instantiate1 index)
        (indices.push index)
  | .lam _ domain body _, _ =>
    withLocalDeclD `index (captures.resolve domain) fun index =>
      matchValue reduceSource captures (body.instantiate1 index) (mkApp actual index)
        (indices.push index)
  | _, .lam _ domain body _ =>
    withLocalDeclD `index domain fun index =>
      matchValue reduceSource captures (mkApp expected index) (body.instantiate1 index)
        (indices.push index)
  | .proj name index value, .proj otherName otherIndex otherValue =>
    unless name == otherName && index == otherIndex do
      throwError "atom projection does not match {actual}"
    matchValue reduceSource captures value otherValue indices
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
      unless expected.getAppNumArgs == actual.getAppNumArgs do
        throwError "atom expression does not match {actual}"
      unless sameHead do
        let .fvar id := inputRoot expectedHead | throwError "atom expression does not match {actual}"
        unless captures.values.contains id do throwError "atom expression does not match {actual}"
        matchValue reduceSource captures expectedHead actualHead indices
      let expectedArguments := expected.getAppArgs
      let actualArguments := actual.getAppArgs
      for i in [:expectedArguments.size] do
        matchValue reduceSource captures expectedArguments[i]! actualArguments[i]! indices
    else unless expected == actual do
      throwError "atom expression does not match {actual}"

private def checkDeferredInputs (reduceSource : Expr → MetaM Expr) (captures : Captures)
    (input : WholeInput) : MetaM Unit := do
  let deferred := (← input.occurrences.get).deferred
  if deferred.isEmpty then return
  let validate := do
    for { expected, actual, .. } in deferred do
      unless ← isDefEq (captures.resolve expected) actual do
        throwError "atom input does not match {actual}"
  if !(← instantiateMVars input.argument).isMVar then
    validate
    return
  -- Try indexed abstractions before rigid source spines, until the input
  -- satisfies all deferred equations.
  let (coordinates, spines) := deferred.partition (·.indexed?.isSome)
  let saved ← saveState
  for { expected, actual, indexed? } in coordinates ++ spines do
    try
      if let some indexed := indexed? then
        unless ← isDefEq indexed actual do
          throwError "atom input does not match {actual}"
      else
        matchValue reduceSource { captures with wholeInput? := none } expected actual
      if (← instantiateMVars input.argument).isMVar then
        throwError "the atom template does not determine the whole input"
      validate
      return
    catch exception =>
      if exception.isInterrupt || exception.isMaxRecDepth || exception.isMaxHeartbeat then
        throw exception
      saved.restore
      setEnv saved.core.env
  throwError "the atom template does not determine the whole input"

private def productFields? (inputType : Expr) : MetaM (Option (Expr × Expr)) := do
  let inputType ← whnf inputType
  unless inputType.isAppOfArity ``Prod 2 do return none
  let args := inputType.getAppArgs
  let vector := args[0]!
  let second := args[1]!
  let scalar ← isDefEq second (mkConst ``Real)
  if let .forallE _ index value _ ← whnf vector then
    let index ← whnf index
    unless index.isAppOfArity ``Fin 1 && !value.hasLooseBVars do return none
    unless ← isDefEq value (mkConst ``Real) do return none
    unless scalar do
      let some n ← Expr.squareRealMatrixDimension? second | return none
      unless ← isDefEq n index.appArg! do return none
  else unless scalar && (← Expr.euclideanDimension? vector).isSome do return none
  return some (vector, second)

private def matchProduct (function vectorType secondType body : Expr) (maxCoordinates : Nat)
    (reduceSource : Expr → MetaM Expr) (chargeCoordinates : Nat → MetaM Bool) : MetaM Expr := do
  if maxCoordinates < 2 then
    throwError "atom product fields exceed the search budget (limit {maxCoordinates})"
  unless ← chargeCoordinates 2 do
    throwError "atom product fields exceed the remaining search budget"
  let vector ← mkFreshExprMVar vectorType
  let second ← mkFreshExprMVar secondType
  withLocalDeclD `vector vectorType fun vectorPlaceholder =>
    withLocalDeclD `second secondType fun secondPlaceholder => do
      let pair ← mkAppM ``Prod.mk #[vectorPlaceholder, secondPlaceholder]
      let values := ({} : FVarIdMap Expr).insert vectorPlaceholder.fvarId! vector
      let values := values.insert secondPlaceholder.fvarId! second
      -- A sum may expose the vector only at an opened Fin index.
      let input : WholeInput := {
        placeholder := vectorPlaceholder, argument := vector, occurrences := ← IO.mkRef {} }
      let captures : Captures := { values, wholeInput? := some input }
      matchValue reduceSource captures (mkApp function pair) body
      checkDeferredInputs reduceSource captures input
  mkAppM ``Prod.mk #[vector, second]

private def matchCoordinates (function inputType body : Expr) (maxCoordinates : Nat)
    (reduceSource : Expr → MetaM Expr) (chargeCoordinates : Nat → MetaM Bool) : MetaM Expr := do
  let type ← whnf inputType
  let .forallE _ indexType scalar _ := type
    | throwError "the atom has no supported coordinate template"
  unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
    throwError "coordinate atom inputs must be real-valued"
  let indexType ← whnf indexType
  unless indexType.isAppOfArity ``Fin 1 do
    throwError "coordinate atom inputs must be indexed by Fin"
  let some dimension ← getNatValue? (← whnf indexType.getAppArgs[0]!)
    | throwError "coordinate atom inputs require a literal Fin dimension"
  if dimension > maxCoordinates then
    throwError "atom coordinate count exceeds the search budget (limit {maxCoordinates})"
  unless ← chargeCoordinates dimension do
    throwError "atom coordinate count exceeds the remaining search budget"
  let real := mkConst ``Real
  let coordinates ← (Array.replicate dimension ()).mapM fun _ => mkFreshExprMVar real
  withLocalDeclsDND (Array.replicate dimension (`coordinate, real)) fun placeholders => do
    let template ← withLocalDeclD `input inputType fun input => do
      let template ← Meta.transform (mkApp function input) (pre := fun original => do
        let expression ← Reduction.structural original
        if expression.getAppFn == input then
          unless expression.getAppNumArgs == 1 do
            throwError "unsupported coordinate occurrence in atom template"
          let value ← mkAppM ``Fin.val #[expression.getAppArgs[0]!]
          let some index ← getNatValue? (← whnf value)
            | throwError "atom coordinate indices must be literal"
          let some placeholder := placeholders[index]?
            | throwError "atom coordinate index is out of bounds"
          return .done placeholder
        if expression != original then return .visit expression
        return .continue)
      if ← Expr.depends input template then
        throwError "the atom mixes whole-input and coordinate templates"
      return template
    let mut values : FVarIdMap Expr := {}
    for placeholder in placeholders, coordinate in coordinates do
      values := values.insert placeholder.fvarId! coordinate
    matchValue reduceSource { values } template body
  let mut argument ← mkAppOptM ``Matrix.vecEmpty #[some (mkConst ``Real)]
  for coordinate in coordinates.reverse do
    argument ← mkAppM ``Matrix.vecCons #[coordinate, argument]
  return argument

private def solveParameter (point argument : Expr) (prove? : Prove) : MetaM Unit := do
  let argument ← instantiateMVars argument
  unless argument.isMVar do return
  let type ← instantiateMVars (← inferType argument)
  if (← Expr.hasUnresolved type) || (← Expr.depends point type) then return
  if (← isClass? type).isSome then
    if let some inst ← synthInstance? type then
      unless ← Expr.depends point inst do argument.mvarId!.assign inst
  else if ← isProp type then
    if let some proof ← prove? type then
      unless (← Expr.hasUnresolvedStrict proof) ||
          (← Morew.Elab.Evidence.hasPlaceholders proof) || (← Expr.depends point proof) do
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

private def readCurvature (expression : Expr) : MetaM Morew.DCP.Curvature := do
  let expression ← whnf expression
  if expression.isConstOf ``Morew.DCP.Curvature.constant then return .constant
  if expression.isConstOf ``Morew.DCP.Curvature.affine then return .affine
  if expression.isConstOf ``Morew.DCP.Curvature.convex then return .convex
  if expression.isConstOf ``Morew.DCP.Curvature.concave then return .concave
  throwError "the atom curvature is unresolved"

private def checkSource (body : Expr) : MetaM Unit := do
  if (← Expr.hasUnresolvedStrict body) || (← Morew.Elab.Evidence.hasPlaceholders body) then
    throwError "the source expression contains unresolved terms or proof placeholders"

private def attempt (original point body : Expr) (prove? : Prove)
    (occurrences : IO.Ref InputOccurrences) (reconstruct : Bool) (maxCoordinates : Nat)
    (reduceSource : Expr → MetaM Expr) (chargeCoordinates : Nat → MetaM Bool) :
    MetaM Application := do
  let (parameters, _, type) ← forallMetaTelescopeReducing (← inferType original)
  let atom := mkAppN original parameters
  let (inputType, _, _, function) ← Registry.atom type
  -- Source occurrences first constrain fixed data and operation instances.
  let argument ← if reconstruct then
      if let some (vector, second) ← productFields? inputType then
        matchProduct function vector second body maxCoordinates reduceSource chargeCoordinates
      else
        if (← occurrences.get).bare then throwError "unsupported coordinate occurrence in atom template"
        matchCoordinates function inputType body maxCoordinates reduceSource chargeCoordinates
    else do
      let argument ← mkFreshExprMVar inputType
      withLocalDeclD `input inputType fun placeholder => do
        let values := ({} : FVarIdMap Expr).insert placeholder.fvarId! argument
        let input : WholeInput := { placeholder, argument, occurrences }
        let captures : Captures := { values, wholeInput? := some input }
        matchValue reduceSource captures (mkApp function placeholder) body
        checkDeferredInputs reduceSource captures input
      pure argument
  for parameter in parameters do solveParameter point parameter prove?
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
  unless ← isDefEq (mkApp function argument) body do
    throwError "the atom does not describe the complete source expression"
  checkWithKernel atom
  checkWithKernel argument
  return { atom, argument, inputType, domain, function, curvature := ← readCurvature curvature }

private def checked (prepare : MetaM Expr) (point body : Expr) (prove? : Prove)
    (maxCoordinates : Nat) (reduceSource : Expr → MetaM Expr)
    (chargeCoordinates : Nat → MetaM Bool) :
    MetaM (Except Expr.Error Application) :=
  State.withIsolatedMVars do
    let recoverable := fun (exception : Exception) => do
      if exception.isInterrupt || exception.isMaxRecDepth || exception.isMaxHeartbeat then
        throw exception
    let failure := fun (reason : MessageData) => do
      return .error { expression := body, reason := ← addMessageContext reason }
    let prepared ← observing do
      let original ← prepare
      checkSource body
      pure original
    match prepared with
    | .error exception =>
      recoverable exception
      failure exception.toMessageData
    | .ok original =>
      let occurrences ← IO.mkRef {}
      let run := fun reconstruct =>
        attempt original point body prove? occurrences reconstruct maxCoordinates reduceSource
          chargeCoordinates
      let saved ← saveState
      try
        return .ok (← run false)
      catch first =>
        recoverable first
        saved.restore
        setEnv saved.core.env
        -- Reconstructing an already determined argument cannot prove a missing
        -- independent premise.
        let first := first.toMessageData
        if isMissingPremise first then return ← failure first
        try
          return .ok (← run true)
        catch second =>
          recoverable second
          let second := second.toMessageData
          let reason :=
            if isMissingPremise second then second
            else m!"{first}\n{second}"
          failure reason

/-- Match a complete atom certificate, without registry fallback. Reconstructed
inputs allocate at most `maxCoordinates` holes. Source normalization uses
`reduceSource`; captured operands retain their original syntax. The optional
`chargeCoordinates` enforces the caller's remaining budget before allocation. -/
def certificate (atom point body : Expr) (prove? : Prove) (maxCoordinates : Nat := 4096)
    (reduceSource : Expr → MetaM Expr := fun expression => Reduction.structural expression)
    (chargeCoordinates : Nat → MetaM Bool := fun _ => pure true) :
    MetaM (Except Expr.Error Application) :=
  checked (do
    if (← Expr.hasUnresolvedStrict atom) || (← Morew.Elab.Evidence.hasPlaceholders atom) then
      throwError "the supplied atom certificate contains unresolved terms or proof placeholders"
    let _ ← Registry.atom (← inferType atom)
    pure atom) point body prove? maxCoordinates reduceSource chargeCoordinates

/-- Instantiate exactly the selected declaration, registered or otherwise.
Reconstructed inputs allocate at most `maxCoordinates` holes. Source normalization
uses `reduceSource`; captured operands retain their original syntax. The optional
`chargeCoordinates` enforces the caller's remaining budget before allocation. -/
def declaration (name : Name) (point body : Expr) (prove? : Prove) (maxCoordinates : Nat := 4096)
    (reduceSource : Expr → MetaM Expr := fun expression => Reduction.structural expression)
    (chargeCoordinates : Nat → MetaM Bool := fun _ => pure true) :
    MetaM (Except Expr.Error Application) :=
  checked (mkConstWithFreshMVarLevels name) point body prove? maxCoordinates reduceSource chargeCoordinates

end Morew.Elab.DCP.Match
