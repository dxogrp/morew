/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Block
import Morew.Elab.Expr
public import Morew.Core
public import Lean.Meta.InferType
public import Lean.Meta.Match.MatcherInfo
public import Lean.Meta.RecExt
public import Lean.ProjFns

/-! Shared helper unfolding, resource accounting, and structural reduction.
Callers choose traversal and unfolding points. -/

public section

namespace Morew.Elab.Expansion

open Lean Lean.Meta

/-- Resource bounds and the option names used in exhaustion diagnostics. -/
structure Config where
  /-- Maximum number of nested helper unfoldings. -/
  depth : Nat
  /-- Maximum helper occurrences unfolded in one session. -/
  steps : Nat
  /-- Maximum cumulative size charged before substitutions. -/
  nodes : Nat
  /-- Locally scoped option controlling the depth limit. -/
  depthOption : Name
  /-- Locally scoped option controlling the occurrence limit. -/
  stepsOption : Name
  /-- Locally scoped option controlling the expression-size limit. -/
  nodesOption : Name
  /-- Certification family named in limit diagnostics. -/
  label : String

/-- Whether every helper-expansion budget is nonzero. -/
def enabled (config : Config) : Bool :=
  config.depth != 0 && config.steps != 0 && config.nodes != 0

/-- A limit failure before the over-budget expansion has been constructed. -/
structure LimitError where
  /-- Helper application responsible for the exhausted budget. -/
  expression : Expr
  /-- Option whose configured limit prevented further expansion. -/
  option : Name
  /-- Configured value of the exhausted option. -/
  limit : Nat
  /-- Preserve temporary binders after the expansion traversal unwinds. -/
  expressionMessage : MessageData := .ofExpr expression

/-- Format a limit error without losing the caller's certification family. -/
def LimitError.toMessageData (error : LimitError) (label : String) : MessageData :=
  m!"{label} helper expansion of {error.expressionMessage} exhausted {error.option} (limit {error.limit})"

/-- Accounting for one expansion session; cached expansions still incur occurrence and size costs. -/
structure Session where
  /-- Number of helper occurrences already unfolded, including cache hits. -/
  steps : Nat := 0
  /-- Cumulative expression size already charged to this session. -/
  nodes : Nat := 0
  /-- Instantiated helper bodies; reuse does not waive occurrence or size costs. -/
  cache : ExprMap Expr := {}

/-- Expansion actions share accounting and return structured limit failures. -/
abbrev ExpandM := StateRefT Session (ExceptT LimitError MetaM)

/-- Run a shared expansion action, returning its accounting on success. -/
def run (action : ExpandM α) (state : Session := {}) :
    MetaM (Except LimitError (α × Session)) :=
  (action.run state).run

/-- Run against persistent accounting. Failed alternatives retain their consumed resources;
callers may isolate proof state independently of this session. -/
def runWithSession (action : ExpandM α) (session : IO.Ref Session) :
    MetaM (Except LimitError α) :=
  (action session).run

/-- One helper expansion, including its actual application for diagnostics. -/
structure Step where
  /-- Expression after opening one eligible helper head. -/
  expression : Expr
  /-- Original helper application, retained for lexical depth and diagnostics. -/
  helper : Expr

-- Saturate cost estimates once they exceed the remaining budget.
private def cappedAdd (cap a b : Nat) : Nat := min (cap + 1) (a + b)

private partial def expressionSize (expression : Expr) (cap : Nat)
    (arguments : Array Nat := #[]) (offset : Nat := 0) : Nat :=
  if cap == 0 then 1 else
  match expression with
  | .bvar index =>
    if offset ≤ index && index - offset < arguments.size then
      min (cap + 1) arguments[arguments.size - 1 - (index - offset)]!
    else 1
  | .app f a =>
    let first := expressionSize f (cap - 1) arguments offset
    if first ≥ cap then cap + 1
    else 1 + first + expressionSize a (cap - 1 - first) arguments offset
  | .lam _ type body _ | .forallE _ type body _ =>
    let first := expressionSize type (cap - 1) arguments offset
    if first ≥ cap then cap + 1
    else 1 + first + expressionSize body (cap - 1 - first) arguments (offset + 1)
  | .letE _ type value body _ =>
    let first := expressionSize type (cap - 1) arguments offset
    if first ≥ cap then cap + 1 else
    let second := expressionSize value (cap - 1 - first) arguments offset
    if first + second ≥ cap then cap + 1
    else 1 + first + second +
      expressionSize body (cap - 1 - first - second) arguments (offset + 1)
  | .proj _ _ value | .mdata _ value =>
    1 + expressionSize value (cap - 1) arguments offset
  | _ => 1

-- Charge each substituted argument occurrence before constructing the beta result.
private def applicationSize (value : Expr) (arguments : Array Expr) (cap : Nat) : Nat := Id.run do
  if arguments.isEmpty then return expressionSize value cap
  let mut body := value.consumeMData
  let mut used := 0
  while used < arguments.size do
    match body with
    | .lam _ _ next _ =>
      used := used + 1
      body := next.consumeMData
    | _ => break
  let sizes := (arguments.extract 0 used).map (expressionSize · cap)
  let mut size := expressionSize body cap sizes
  for argument in arguments[used:] do
    if size > cap then return cap + 1
    size := cappedAdd cap (size + 1) (expressionSize argument cap)
  return size

private def nativeBoundary (name : Name) : Bool :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HSMul.hSMul,
    ``HPow.hPow, ``Neg.neg, ``Prod.mk, ``Matrix.vecCons, ``Matrix.vecEmpty, ``Fin.elim0,
    ``Finset.sum, ``Finset.univ, `Finset.sup', `Finset.inf',
    ``dotProduct, ``Matrix.mulVec, ``Matrix.vecMul, ``WithLp.toLp, ``WithLp.ofLp,
    ``Matrix.of, ``Matrix.transpose, ``Matrix.diagonal, ``Matrix.submatrix, `Matrix.trace,
    `Matrix.det,
    ``Matrix.reindex, ``Matrix.fromBlocks,
    `Matrix.fromBlocksFin, `Morew.SymmMatrix.toMatrix,
    `Morew.SymmMatrix.ofMatrix,
    `Morew.LowerTriangularEntries.toMatrix,
    `Morew.Fn.lambdaMax, `Morew.Fn.lambdaMin, `Morew.Fn.normNuc, `Morew.Fn.matFrac, `Morew.Fn.logDet,
    `Morew.Fn.quadForm, `Morew.Fn.sumLargest, `Morew.Fn.cvar,
    ``LE.le, ``GE.ge, ``LT.lt, ``Eq, ``And, ``Membership.mem,
    `ite, `dite, `cond, `Decidable.decide, `abs, ``Norm.norm, ``NNNorm.nnnorm, ``ENorm.enorm,
    `Inv.inv, `Min.min, `Max.max, `PosPart.posPart, `min, `max, `Finset.prod, `tsum,
    `Real.exp, `Real.log, `Real.sqrt, `Real.rpow, `Real.sin, `Real.cos,
    `Real.tan, `Real.arcsin, `Real.arccos, `Real.arctan, `Real.sinh,
    `Real.cosh, `Real.tanh, `Complex.exp, `Complex.log].contains name

private structure Helper where
  value : Expr
  levelParams : List Name
  levels : List Level

private def helperValue? (expression : Expr) : MetaM (Option Helper) := do
  let .const name levels := expression.getAppFn | return none
  if nativeBoundary name then return none
  let environment ← getEnv
  if environment.isProjectionFn name then return none
  if (← getMatcherInfo? name).isSome then return none
  if ← isRecursiveDefinition name then return none
  if (← getReducibilityStatus name) == .irreducible then return none
  -- Recognize standard transcendental operations without unfolding their definitions.
  if let some index := environment.getModuleIdxFor? name then
    let moduleName := environment.header.modules[index.toNat]!.module
    if (`Mathlib.Analysis.SpecialFunctions).isPrefixOf moduleName then return none
  let .defnInfo declaration ← getConstInfo name | return none
  unless declaration.safety == .safe do return none
  -- Leave predicates and proofs closed.
  let type ← inferType expression
  if ← isProp type then return none
  let returnsType ← forallTelescopeReducing type fun _ result => do
    return (← whnf result).isSort
  if returnsType then return none
  return some { value := declaration.value, levelParams := declaration.levelParams, levels }

/-- Inspect helper eligibility without unfolding or charging expansion resources. -/
def canUnfoldHead (expression : Expr) : MetaM Bool := do
  return (← helperValue? expression).isSome

private def exhausted (source : Expr) (option : Name) (limit : Nat) : ExpandM α := do
  let expressionMessage ← addMessageContext m!"{source}"
  throwThe LimitError { expression := source, option, limit, expressionMessage }

/-- Charge a structural substitution, attributing it to the helper that exposed it. -/
def chargeBeta (value : Expr) (arguments : Array Expr) (bounds : Config)
    (helper? : Option Expr := none) :
    ExpandM Unit := do
  let state ← get
  let cost := applicationSize value arguments (bounds.nodes - state.nodes)
  if cost > bounds.nodes - state.nodes then
    exhausted (helper?.getD value) bounds.nodesOption bounds.nodes
  modify fun state => { state with nodes := state.nodes + cost }

-- Use the same eligibility checks, limits, and cache for helpers defining values or structures.
private def unfoldHelper (expression : Expr) (helper : Helper) (bounds : Config)
    (depth : Nat) : ExpandM Expr := do
  if depth ≥ bounds.depth then
    exhausted expression bounds.depthOption bounds.depth
  let state ← get
  if state.steps ≥ bounds.steps then
    exhausted expression bounds.stepsOption bounds.steps
  let arguments := expression.getAppArgs
  let cost := applicationSize helper.value arguments (bounds.nodes - state.nodes)
  if cost > bounds.nodes - state.nodes then
    exhausted expression bounds.nodesOption bounds.nodes
  let expanded := match state.cache[expression]? with
    | some expanded => expanded
    | none =>
      let value := helper.value.instantiateLevelParams helper.levelParams helper.levels
      value.beta arguments
  modify fun state => { state with
    steps := state.steps + 1
    nodes := state.nodes + cost
    cache := state.cache.insert expression expanded }
  return expanded

/-- Unfold one eligible value-helper head after charging substitution cost.
Leave argument and result traversal to the caller. -/
def unfoldHead? (config : Config) (expression : Expr) (depth : Nat) :
    ExpandM (Option Step) := do
  unless enabled config do return none
  let some helper ← helperValue? expression | return none
  let expanded ← unfoldHelper expression helper config depth
  return some { expression := expanded, helper := expression }

-- Visit only the head and its projected container; callers schedule operand traversal.
private partial def visitProjected? {m : Type → Type} [Monad m]
    (visitHead : Expr → m (Option Step)) (expression : Expr) : m (Option Step) := do
  if let some result ← visitHead expression then return some result
  let head := expression.getAppFn
  let arguments := expression.getAppArgs
  if (head.isConstOf ``Morew.Problem.objective ||
      head.isConstOf ``Morew.Problem.feasible) && arguments.size ≥ 3 then
    return (← visitProjected? visitHead arguments[2]!).map fun step =>
      { step with expression := mkAppN head (arguments.set! 2 step.expression) }
  match expression with
  | .proj name index value =>
    return (← visitProjected? visitHead value).map fun step =>
      { step with expression := .proj name index step.expression }
  | .app function argument =>
    if !head.isConst then
      return (← visitProjected? visitHead function).map fun step =>
        { step with expression := mkApp step.expression argument }
  | _ => pure ()
  return none

/-- Inspect helper eligibility at the head or in its projected container without
unfolding, substituting, or charging expansion resources. -/
def canUnfoldProjected (expression : Expr) : MetaM Bool := do
  return (← visitProjected? (fun head => do
    return if ← canUnfoldHead head then some { expression := head, helper := head }
      else none) expression).isSome

/-- Unfold a helper at the head or in its projected container and retain its provenance. -/
def unfoldProjectedStep? (config : Config) (expression : Expr) (depth : Nat) :
    ExpandM (Option Step) :=
  visitProjected? (fun head => unfoldHead? config head depth) expression

/-- Unfold one helper at the head or in its projected container, preserving the
inner helper's accounting and diagnostics. Callers advance lexical depth afterward. -/
def unfoldProjected? (config : Config) (expression : Expr) (depth : Nat) :
    ExpandM (Option Expr) := do
  return (← unfoldProjectedStep? config expression depth).map (·.expression)

/-- In a helper's expanded body, preserve lets and named `Problem` definitions and
charge structural substitutions before construction. Native source uses `reduce`.
Callers visit operands of standard operations separately. -/
partial def reduceChecked (source : Expr) (reduce : Expr → Bool → MetaM Expr)
    (bounds : Config) (helper? : Option Expr := none) (reduceSubtypes : Bool := false)
    (check : MetaM Unit := pure ()) (reduceVectors : Bool := false) : ExpandM Expr := do
  if helper?.isNone then return ← reduce source true
  check
  let again := fun expression =>
    reduceChecked expression reduce bounds helper? reduceSubtypes check reduceVectors
  let expression := (← instantiateMVars source).consumeMData
  match expression with
  | .fvar id =>
    if let some value := (← id.getDecl).value? (allowNondep := true) then
      -- Charge duplicated local-alias bodies.
      chargeBeta value #[] bounds helper?
      return ← again value
    return expression
  | .letE .. => return expression
  | .proj name index value =>
    let value ← again value
    if let .letE binding type value body nondep := value then
      -- Retain the let's scope; its eventual substitution is charged by the caller.
      return .letE binding type value (.proj name index body) nondep
    if (name == ``Prod && value.isAppOf ``Prod.mk) ||
        (reduceSubtypes && name == ``Subtype && value.isAppOf ``Subtype.mk) then
      return ← again value.getAppArgs[index + 2]!
    return .proj name index value
  | .app .. =>
    let arguments := expression.getAppArgs
    let function ← again expression.getAppFn
    if let .letE name type value body nondep := function then
      return .letE name type value
        (mkAppN body (arguments.map (·.liftLooseBVars 0 1))) nondep
    if function.isLambda then
      chargeBeta function arguments bounds helper?
      return ← again (function.beta arguments)
    if (function.isConstOf ``Prod.casesOn || function.isConstOf ``Prod.rec) &&
        arguments.size ≥ 5 then
      let value := arguments[if function.isConstOf ``Prod.casesOn then 3 else 4]!
      let branch := arguments[if function.isConstOf ``Prod.casesOn then 4 else 3]!
      let fields := #[Expr.proj ``Prod 0 value, Expr.proj ``Prod 1 value]
      chargeBeta branch fields bounds helper?
      return ← again (mkAppN (branch.beta fields) (arguments.extract 5 arguments.size))
    if let some name := function.constName? then
      if let some matcher ← getMatcherInfo? name then
        if matcher.numAlts == 1 && arguments.size ≥ matcher.arity then
          let mut productsOnly := decide (matcher.numDiscrs > 0)
          for i in [matcher.getFirstDiscrPos:matcher.getFirstAltPos] do
            let type ← whnf (← inferType arguments[i]!)
            productsOnly := productsOnly && type.isAppOfArity ``Prod 2
          if productsOnly then
            let declaration ← getConstInfo name
            if let some value := declaration.value? then
              chargeBeta value arguments bounds helper?
              let value := value.instantiateLevelParams
                declaration.levelParams function.constLevels!
              return ← again (value.beta arguments)
    if (function.isConstOf ``Prod.fst || function.isConstOf ``Prod.snd) &&
        arguments.size ≥ 3 then
      let projection := Expr.proj ``Prod
        (if function.isConstOf ``Prod.fst then 0 else 1) arguments[2]!
      return ← again (mkAppN projection (arguments.extract 3 arguments.size))
    if reduceSubtypes && function.isConstOf ``Subtype.val && arguments.size ≥ 3 then
      return ← again (mkAppN (.proj ``Subtype 0 arguments[2]!)
        (arguments.extract 3 arguments.size))
    if (function.isConstOf ``Morew.Problem.objective ||
        function.isConstOf ``Morew.Problem.feasible) && arguments.size ≥ 3 then
      -- Select fields of constructors; unfold named structures within the helper expansion limits.
      let problem ← again arguments[2]!
      if let .letE name type value body nondep := problem then
        -- Keep the structure's proofs and instances in scope around the selected field.
        let inner := (arguments.map (·.liftLooseBVars 0 1)).set! 2 body
        return .letE name type value (mkAppN function inner) nondep
      if problem.isAppOfArity ``Morew.Problem.mk 4 then
        let index := if function.isConstOf ``Morew.Problem.objective then 2 else 3
        return ← again (mkAppN problem.getAppArgs[index]! (arguments.extract 3 arguments.size))
      return mkAppN function (arguments.set! 2 problem)
    let application := mkAppN function arguments
    if reduceVectors then
      if let some coordinate ← Expr.literalVectorCoordinate? application then
        return ← again coordinate
    return application
  | _ => return expression

end Morew.Elab.Expansion
