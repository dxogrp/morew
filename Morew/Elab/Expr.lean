/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import Lean.Meta.LitValues
public import Morew.Core
public import Morew.Matrix.SymmMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Lean.Meta.Basic
public import Lean.Meta.Transform
public import Lean.Meta.Match.MatcherInfo
public import Qq

/-! Inspect dependencies, unresolved terms, presentation structure, and real-space shapes.
Structural reduction preserves arithmetic and user-function heads. -/

public section

namespace Morew.Elab.Expr

open Lean Lean.Meta Qq

/-- An unsupported expression together with a diagnostic retaining its context. -/
structure Error where
  /-- The smallest expression at which recognition failed. -/
  expression : Expr
  /-- Explanation, including the pretty-printing context of the expression. -/
  reason : MessageData

instance : ToMessageData Error := ⟨(·.reason)⟩

/-- Inspect decision dependence and unresolved metavariables through referenced local types and values. -/
partial def inspectLocals (expression : Expr) (point? : Option FVarId)
    (seen : FVarIdSet := {}) : MetaM (Bool × Bool) := do
  let expression ← instantiateMVars expression
  let mut dependent := false
  let mut unresolved := expression.hasMVar
  let mut seen := seen
  for id in (collectFVars {} expression).fvarIds do
    if point? == some id then dependent := true
    unless seen.contains id do
      seen := seen.insert id
      if let some declaration := (← getLCtx).find? id then
        let (dep, hole) ← inspectLocals declaration.type point? seen
        dependent := dependent || dep
        unresolved := unresolved || hole
        if let some value := declaration.value? (allowNondep := true) then
          let (dep, hole) ← inspectLocals value point? seen
          dependent := dependent || dep
          unresolved := unresolved || hole
  return (dependent, unresolved)

/-- Whether an expression depends on the decision free variable, following
local declaration values and types as well as resolved metavariables. -/
def depends (point expression : Expr) : MetaM Bool := do
  return (← inspectLocals expression (some point.fvarId!)).1

/-- Detect unresolved metavariables through referenced local types and values. -/
def hasUnresolved (expression : Expr) : MetaM Bool := do
  return (← inspectLocals expression none).2

/-- Detect unresolved metavariables through local types and values, requiring every
referenced free variable to be in the local context. Keep caller metavariables unassigned. -/
partial def hasUnresolvedStrict (expression : Expr) (seen : FVarIdSet := {}) :
    MetaM Bool := do
  let expression ← instantiateMVars expression
  if expression.hasMVar then return true
  let mut seen := seen
  for id in (collectFVars {} expression).fvarIds do
    unless seen.contains id do
      seen := seen.insert id
      let declaration ← id.getDecl
      if ← hasUnresolvedStrict declaration.type seen then return true
      if let some value := declaration.value? (allowNondep := true) then
        if ← hasUnresolvedStrict value seen then return true
  return false

/-- A mismatch before the mathematical operands of an operation. -/
inductive OperationPrefixMismatch where
  /-- Different function heads or arities, or too many requested operands. -/
  | shape
  /-- A type or instance argument is not definitionally equal. -/
  | argument

/-- Compare operation heads, arities, and arguments preceding the operands.
Leave structural reduction and metadata handling to the caller. Compare prefix
arguments in order and stop at the first mismatch. -/
def operationPrefixMismatch? (source expected : Expr) (operandCount : Nat) :
    MetaM (Option OperationPrefixMismatch) := do
  let sourceArgs := source.getAppArgs
  let expectedArgs := expected.getAppArgs
  unless source.getAppFn == expected.getAppFn &&
      sourceArgs.size == expectedArgs.size && operandCount ≤ sourceArgs.size do
    return some .shape
  for index in [:sourceArgs.size - operandCount] do
    unless ← isDefEq sourceArgs[index]! expectedArgs[index]! do return some .argument
  return none

/-- Move projection-operand lets outward while retaining their evidence scope. -/
def hoistProjectionLets : Expr → Expr
  | .proj name index value =>
    match hoistProjectionLets value with
    | .letE binding type value body nondep =>
      .letE binding type value (.proj name index body) nondep
    | value => .proj name index value
  | expression => expression

/-- Select one coordinate of an explicit vector when its index is a literal. -/
def literalVectorCoordinate? (expression : Expr) : MetaM (Option Expr) := do
  unless expression.getAppFn.isConstOf ``Matrix.vecCons do return none
  let args := expression.getAppArgs
  unless args.size ≥ 5 do return none
  let some index ← getNatValue? (← whnf (← mkAppM ``Fin.val #[args[4]!]))
    | return none
  let coordinate ← if index == 0 then pure args[2]! else do
    let tailSize := args[1]!
    let predecessor := mkNatLit (index - 1)
    let bound ← mkAppM ``Fin.isLt #[args[4]!]
    let tailBound ← mkAppOptM ``Nat.lt_of_succ_lt_succ #[some predecessor, some tailSize, some bound]
    let tailIndex ← mkAppOptM ``Fin.mk #[some tailSize, some predecessor, some tailBound]
    pure (mkApp args[3]! tailIndex)
  return some (mkAppN coordinate (args.extract 5 args.size))

/-- Contract a lambda application or a single-alternative product elimination.
Run the caller's accounting before constructing the beta result. -/
def reduceStructuralBeta? {m : Type → Type} [Monad m] [MonadLiftT MetaM m]
    (function : Expr) (arguments : Array Expr) (charge : Expr → Array Expr → m Unit) :
    m (Option Expr) := do
  if function.isLambda then
    charge function arguments
    return some (function.beta arguments)
  if (function.isConstOf ``Prod.casesOn || function.isConstOf ``Prod.rec) &&
      arguments.size >= 5 then
    let value := arguments[if function.isConstOf ``Prod.casesOn then 3 else 4]!
    let branch := arguments[if function.isConstOf ``Prod.casesOn then 4 else 3]!
    let fields := #[Expr.proj ``Prod 0 value, Expr.proj ``Prod 1 value]
    charge branch fields
    return some (mkAppN (branch.beta fields) (arguments.extract 5 arguments.size))
  let some name := function.constName? | return none
  let some matcher ← liftM (m := MetaM) (getMatcherInfo? name) | return none
  unless matcher.numAlts == 1 && arguments.size >= matcher.arity do return none
  let mut productsOnly := decide (matcher.numDiscrs > 0)
  for index in [matcher.getFirstDiscrPos:matcher.getFirstAltPos] do
    let type ← liftM (m := MetaM) do whnf (← inferType arguments[index]!)
    productsOnly := productsOnly && type.isAppOfArity ``Prod 2
  unless productsOnly do return none
  let declaration ← liftM (m := MetaM) (getConstInfo name)
  let some value := declaration.value? | return none
  charge value arguments
  let value := value.instantiateLevelParams declaration.levelParams function.constLevels!
  return some (value.beta arguments)

/-- Expose a product projection or an enabled subtype value projection. -/
def structuralProjection? (function : Expr) (arguments : Array Expr) (reduceSubtypes : Bool) :
    Option Expr := do
  guard (arguments.size >= 3)
  let (name, index) ← match function.constName? with
    | some ``Prod.fst => some (``Prod, 0)
    | some ``Prod.snd => some (``Prod, 1)
    | some ``Subtype.val => if reduceSubtypes then some (``Subtype, 0) else none
    | _ => none
  return mkAppN (.proj name index arguments[2]!) (arguments.extract 3 arguments.size)

/-- Reduce local lets, applications, projections, and tuple matches.
Named unfolding is limited to fields of problem definitions and single-alternative
product matchers. `preserveLets` stops at outer lets. `opaqueProblemDependencies?`
preserves named problems depending on that variable. `unfoldProblems` allows named
problem definitions to unfold. `reduceSubtypes` selects values of subtype constructors.
`check` lets callers bound structural traversal. `reduceVectors` selects literal
coordinates of explicit vectors. -/
partial def reduceStructure (expression : Expr) (preserveLets : Bool := false)
    (opaqueProblemDependencies? : Option Expr := none) (unfoldProblems : Bool := true)
    (reduceSubtypes : Bool := false) (check : MetaM Unit := pure ())
    (reduceVectors : Bool := false) : MetaM Expr := do
  check
  let reduce := fun expression =>
    reduceStructure expression preserveLets opaqueProblemDependencies? unfoldProblems
      reduceSubtypes check reduceVectors
  let expression := (← instantiateMVars expression).consumeMData
  match expression with
  | .letE _ _ value body _ =>
    if preserveLets then pure expression
    else reduce (body.instantiate1 value)
  | .fvar id =>
    if let some value := (← id.getDecl).value? (allowNondep := true) then
      reduce value
    else pure expression
  | .proj name index value =>
    let value ← reduce value
    if let .letE binding type value body nondep := value then
      -- Move projections through preserved lets while retaining evidence scope.
      pure (.letE binding type value (.proj name index body) nondep)
    else if value.isAppOf ``Prod.mk then
      reduce value.getAppArgs[index + 2]!
    else if reduceSubtypes && name == ``Subtype && value.isAppOf ``Subtype.mk then
      reduce value.getAppArgs[index + 2]!
    else pure (.proj name index value)
  | .app .. =>
    let arguments := expression.getAppArgs
    let function ← reduce expression.getAppFn
    if let .letE name type value body nondep := function then
      return ← reduce (.letE name type value
        (mkAppN body (arguments.map (·.liftLooseBVars 0 1))) nondep)
    if let some reduced ← reduceStructuralBeta? function arguments (fun _ _ => pure ()) then
      return ← reduce reduced
    if let some projection := structuralProjection? function arguments reduceSubtypes then
      return ← reduce projection
    if (function.isConstOf ``Morew.Problem.objective ||
        function.isConstOf ``Morew.Problem.feasible) && arguments.size >= 3 then
      -- Select model fields while preserving objective and constraint function heads.
      let problem ← if !unfoldProblems then reduce arguments[2]! else
        match opaqueProblemDependencies? with
        | some point =>
          if ← depends point arguments[2]! then reduce arguments[2]!
          else whnf arguments[2]!
        | none => whnf arguments[2]!
      if problem.isAppOf ``Morew.Problem.mk then
        let index := if function.isConstOf ``Morew.Problem.objective then 2 else 3
        return ← reduce (mkAppN problem.getAppArgs[index]! (arguments.extract 3 arguments.size))
    let application := mkAppN function arguments
    if reduceVectors then
      if let some coordinate ← literalVectorCoordinate? application then
        return ← reduce coordinate
    return application
  | _ => pure expression

/-- Recognize exactly a real Euclidean space indexed by `Fin n`, including aliases. -/
def euclideanDimension? (type : Expr) : MetaM (Option Expr) := do
  let shape ← whnf type
  unless shape.isAppOfArity ``WithLp 2 do return none
  unless ← isDefEq shape.getAppArgs[0]! q((2 : ENNReal)) do return none
  let coordinates ← whnf shape.getAppArgs[1]!
  let .forallE _ index body _ := coordinates | return none
  let body ← Core.betaReduce (← whnf body)
  if body.hasLooseBVars then return none
  unless body.isConstOf ``Real do return none
  let index ← whnf index
  unless index.isAppOfArity ``Fin 1 do return none
  return some index.getAppArgs[0]!

/-- Recognize a square real matrix indexed by `Fin n`, including aliases. -/
def squareRealMatrixDimension? (type : Expr) : MetaM (Option Expr) :=
  forallBoundedTelescope type (some 2) fun indices scalar => do
    unless indices.size == 2 do return none
    let row ← whnf (← inferType indices[0]!)
    let column ← whnf (← inferType indices[1]!)
    unless row.isAppOfArity ``Fin 1 && column.isAppOfArity ``Fin 1 &&
        (← isDefEq row column) && (← whnf scalar).isConstOf ``Real do return none
    return some row.getAppArgs[0]!

/-- Recognize the canonical symmetric-matrix subtype, including aliases. -/
def symmetricMatrixDimension? (type : Expr) : MetaM (Option Expr) := do
  let shape ← whnf type
  unless shape.isAppOfArity ``Subtype 2 do return none
  let coordinates ← whnf shape.getAppArgs[0]!
  let .forallE _ row _ _ := coordinates | return none
  let row ← whnf row
  unless row.isAppOfArity ``Fin 1 do return none
  let n := row.getAppArgs[0]!
  let expected ← mkAppM ``Morew.SymmMatrix #[n]
  unless ← isDefEq type expected do return none
  return some n

/-- Whether a type has the supported real/Euclidean/product/finite-function shape. -/
partial def isSupportedSpace (type : Expr) : MetaM Bool := do
  if (← symmetricMatrixDimension? type).isSome then return true
  let type ← whnf type
  if type.isConstOf ``Real then return true
  if (← euclideanDimension? type).isSome then return true
  if type.isAppOfArity ``Prod 2 then
    return (← isSupportedSpace type.getAppArgs[0]!) &&
      (← isSupportedSpace type.getAppArgs[1]!)
  if let .forallE _ index body _ := type then
    let body ← Core.betaReduce (← whnf body)
    if body.hasLooseBVars || (← isProp index) then return false
    -- Require finite indices; retain each operation's own `Fintype` instance.
    let finiteType ← mkAppM ``Finite #[index]
    unless (← synthInstance? finiteType).isSome do return false
    return ← isSupportedSpace body
  return false

/-- Collect independent `Finite` proofs from source `Finite` and `Fintype` instances.
Substitute local lets and keep named helpers closed. Preserve operation enumerations. -/
def sourceFiniteInstances (source : Expr) : MetaM (Array Expr) := do
  let mut pending := [source]
  let mut seen : ExprSet := {}
  let mut instances := #[]
  while let expression :: rest := pending do
    pending := rest
    if seen.contains expression then continue
    seen := seen.insert expression
    let expression ← if expression.hasLooseBVars then
        pure expression.consumeMData.headBeta
      else reduceStructure expression (preserveLets := true)
    unless expression.hasLooseBVars do
      -- Inspect elaborated instance types, including aliases and coefficient instances.
      let type ← whnf (← inferType expression)
      if type.isAppOfArity ``Finite 1 then
        unless instances.contains expression do
          instances := instances.push expression
      else if type.isAppOfArity ``Fintype 1 then
        let proof ← mkAppOptM ``Finite.of_fintype
          #[some type.getAppArgs[0]!, some expression]
        unless instances.contains proof do
          instances := instances.push proof
    match expression with
    | .letE _ _ value body _ => pending := value :: body.instantiate1 value :: pending
    | .lam _ _ body _ | .forallE _ _ body _ => pending := body :: pending
    | .app f a => pending := f :: a :: pending
    | .proj _ _ value => pending := value :: pending
    | .mdata _ value => pending := value :: pending
    | _ => pure ()
  return instances

/-- Inspect finite-index evidence without reducing source expressions. Open binders with
local variables, close independent lets in the collected proofs, and discard evidence
that depends on a bound variable. Named helpers remain closed. -/
partial def sourceFiniteInstancesSyntax (source : Expr) : MetaM (Array Expr) := do
  let seen ← IO.mkRef ({} : ExprSet)
  let instances ← IO.mkRef (#[] : Array Expr)
  visit seen instances #[] #[] source
  return ← instances.get
where
  visit (seen : IO.Ref ExprSet) (instances : IO.Ref (Array Expr))
      (bindings bound : Array Expr) (expression : Expr) : MetaM Unit := do
    if (← seen.get).contains expression then return
    seen.modify (·.insert expression)
    unless expression.hasLooseBVars do
      let type ← whnf (← inferType expression)
      let mut proof? : Option Expr := none
      if type.isAppOfArity ``Finite 1 then proof? := some expression
      else if type.isAppOfArity ``Fintype 1 then
        proof? := some (← mkAppOptM ``Finite.of_fintype
          #[some type.getAppArgs[0]!, some expression])
      if let some proof := proof? then
        let proof ← mkLetFVars bindings proof
        unless bound.any (fun binder => proof.containsFVar binder.fvarId!) do
          unless (← instances.get).contains proof do instances.modify (·.push proof)
    match expression with
    | .letE name type value body nondep =>
      visit seen instances bindings bound value
      withLetDecl name type value (nondep := nondep) fun binding =>
        visit seen instances (bindings.push binding) bound (body.instantiate1 binding)
    | .lam name type body info | .forallE name type body info =>
      withLocalDecl name info type fun binder =>
        visit seen instances bindings (bound.push binder) (body.instantiate1 binder)
    | .app function argument =>
      visit seen instances bindings bound function
      visit seen instances bindings bound argument
    | .proj _ _ value | .mdata _ value => visit seen instances bindings bound value
    | _ => pure ()

/-- Collect finite-index evidence from sources in order, keeping its first occurrence. -/
def collectSourceFiniteInstances (sources : Array Expr) : MetaM (List Expr) := do
  return (← sources.flatMapM sourceFiniteInstances).toList.eraseDups

end Morew.Elab.Expr
