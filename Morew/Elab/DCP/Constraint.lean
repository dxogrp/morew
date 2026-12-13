/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.DCP.Check
public import Morew.DCP.Matrix
public meta import Morew.Elab.Rewrite.Decomposition
public meta import Morew.Elab.State

/-! Certify exact constraint predicates and decompose their structural guards.
Named predicates remain closed. Only global affine certificates and constants
can establish scalar comparisons during independent guard admission. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

namespace Constraint

/-- Ordered closed guards and their exact equivalence with the source predicate. -/
structure Guards where
  /-- Guards in source order, retaining finite binders and local lets. -/
  predicates : Array Expr
  /-- `∀ x, source x ↔` the ordered conjunction of the guards at `x`. -/
  equivalence : Expr

private abbrev CheckM := ExceptT Expr.Error MetaM

private def reject {α : Type} (expression : Expr) (reason : MessageData) : CheckM α := do
  let reason ← addMessageContext m!"cannot certify DCP constraint {expression}: {reason}"
  throwThe Expr.Error { expression, reason }

private def tick (session : AnalysisContext) (expression : Expr) : CheckM Unit := do
  unless ← session.spend do
    throwThe Expr.Error (← session.limitError expression)

private def finiteInstance? (index : Expr) : MetaM (Option Expr) := do
  if ← isProp index then return none
  if let some inst ← synthInstance? (← mkAppM ``Fintype #[index]) then return some inst
  let some finite ← synthInstance? (← mkAppM ``Finite #[index]) | return none
  return some (← mkAppOptM ``Fintype.ofFinite #[some index, some finite])

-- Comparing a nonempty universe with ∅ can enumerate the entire index type.
private def emptySupport (point index set : Expr) : MetaM Bool := do
  let set ← Normalize.reduce point set false
  if set.isAppOf ``Finset.univ && (← synthInstance? (← mkAppM ``Nonempty #[index])).isSome then
    return false
  isDefEq set (← mkAppOptM ``Finset.empty #[some index])

-- Preserve the actual finite carrier and membership instance before any unfolding.
private partial def support? (session : AnalysisContext) (point index body : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let body ← Normalize.reduce point body
  if let .letE name type value rest _ := body then
    unless ← session.spend do
      throwError (session.evidenceFailure .steps)
    return ← withLetDecl name type value fun binding => do
      let some (set, .forallE name membership child info) ←
          support? session point index (rest.instantiate1 binding) | return none
      -- Move the let into the child while closing it in the support and premise.
      let close := fun expression => mkLetFVars #[binding] expression (generalizeNondepLet := false)
      let set ← close set
      let membership ← close membership
      let family ← withLocalDecl name info membership fun hi => do
        let child ← mkLetFVars #[binding] (child.instantiate1 hi)
          (usedLetOnly := false) (generalizeNondepLet := false)
        mkForallFVars #[hi] child
      return some (set, family)
  let .forallE _ membership _ _ := body | return none
  let membership ← Normalize.reduce point membership false
  unless membership.isAppOfArity ``Membership.mem 5 do return none
  let args := membership.getAppArgs
  unless (← whnf args[1]!).isAppOfArity ``Finset 1 do return none
  unless ← isDefEq args[4]! index do return none
  if ← Expr.depends point args[3]! then return none
  let native ← mkAppOptM ``Finset.mem_def #[some args[0]!, some index, some args[3]!]
  let expected := (← inferType native).getAppArgs[0]!
  unless ← isDefEq args[2]! expected.getAppArgs[2]! do return none
  return some (args[3]!, body)

private partial def canonicalLE? (type : Expr) : MetaM (Option Expr) := do
  if ← isDefEq type q(ℝ) then return some q(inferInstance : LE ℝ)
  let .forallE _ index target _ ← whnf type | return none
  unless !target.hasLooseBVars && (← finiteInstance? index).isSome do
    return none
  let some order ← canonicalLE? target | return none
  let family ← withLocalDeclD `i index fun i => mkLambdaFVars #[i] target
  let orders ← withLocalDeclD `i index fun i => mkLambdaFVars #[i] order
  return some (← mkAppOptM ``Pi.hasLe #[some index, some family, some orders])

private inductive Relation where
  | le | ge | lt | gt | eq

private def relation? (body : Expr) : Option (Relation × Expr × Expr × Expr) := do
  let args := body.getAppArgs
  if body.isAppOfArity ``Eq 3 then return (.eq, args[0]!, args[1]!, args[2]!)
  if body.isAppOfArity ``LE.le 4 then return (.le, args[0]!, args[2]!, args[3]!)
  if body.isAppOfArity ``GE.ge 4 then return (.ge, args[0]!, args[2]!, args[3]!)
  if body.isAppOfArity ``LT.lt 4 then return (.lt, args[0]!, args[2]!, args[3]!)
  if body.isAppOfArity ``GT.gt 4 then return (.gt, args[0]!, args[2]!, args[3]!)
  none

private def matrixDomain? (body : Expr) : Option Name :=
  match body.getAppFn.constName? with
  | some ``Matrix.IsSymm => some ``Morew.DCP.convex_isSymm
  | some ``Matrix.PosSemidef => some ``Morew.DCP.convex_posSemidef
  | some ``Matrix.PosDef => some ``Morew.DCP.convex_posDef
  | _ => none

private def canonicalRelation (body : Expr) (relation : Relation) (type : Expr) : MetaM Bool := do
  match relation with
  | .eq => return true
  | .le | .ge =>
    let some canonical ← canonicalLE? type | return false
    isDefEq body.getAppArgs[1]! canonical
  | .lt | .gt =>
    return (← isDefEq type q(ℝ)) &&
      (← isDefEq body.getAppArgs[1]! q(inferInstance : LT ℝ))

private def interval? (point body : Expr) : MetaM (Option Expr) := do
  unless body.isAppOfArity ``Membership.mem 5 do return none
  let args := body.getAppArgs
  let set ← Normalize.reduce point args[3]! false
  unless #[``Set.Icc, ``Set.Ico, ``Set.Ioc, ``Set.Ioo,
      ``Set.Ici, ``Set.Iic, ``Set.Ioi, ``Set.Iio].contains
        (set.getAppFn.constName?.getD Name.anonymous) do
    return none
  let expected ← mkAppOptM ``Set.instMembership #[some args[0]!]
  unless ← isDefEq args[2]! expected do return none
  -- Keep comparison heads visible, including the interval's actual order operations.
  let values := set.getAppArgs
  let order := values[1]!
  let le ← mkAppOptM ``Preorder.toLE #[some args[0]!, some order]
  let lt ← mkAppOptM ``Preorder.toLT #[some args[0]!, some order]
  let compare := fun (strict : Bool) left right =>
    mkAppOptM (if strict then ``LT.lt else ``LE.le)
      #[some args[0]!, some (if strict then lt else le), some left, some right]
  let value := args[4]!
  let name := set.getAppFn.constName?.getD Name.anonymous
  if name == ``Set.Ici then return some (← compare false values[2]! value)
  if name == ``Set.Ioi then return some (← compare true values[2]! value)
  if name == ``Set.Iic then return some (← compare false value values[2]!)
  if name == ``Set.Iio then return some (← compare true value values[2]!)
  let left ← compare (name == ``Set.Ioc || name == ``Set.Ioo) values[2]! value
  let right ← compare (name == ``Set.Ico || name == ``Set.Ioo) value values[3]!
  return some (mkApp2 (mkConst ``And) left right)

-- Expose scalar arithmetic under the coordinate applications introduced by pointwise guards.
private def pointwiseCoordinates (lhs rhs index target : Expr) :
    MetaM (Expr × Expr) := do
  let left := mkApp lhs index
  let right := mkApp rhs index
  unless ← isDefEq target q(ℝ) do return (left, right)
  return (← Evidence.Comparison.exposeCoordinate left, ← Evidence.Comparison.exposeCoordinate right)

private def expandPointwise (body : Expr) (relation : Relation)
    (lhs rhs index target : Expr) : MetaM (Expr × Expr) :=
  withLocalDeclD `i index fun i => do
    let (left, right) ← pointwiseCoordinates lhs rhs i target
    let term ← match relation with
      | .eq => mkEq left right
      | .le | .ge => do
        let some order ← canonicalLE? target | throwError "unsupported pointwise order"
        let (left, right) := if let .ge := relation then (right, left) else (left, right)
        mkAppOptM ``LE.le #[some target, some order, some left, some right]
      | _ => throwError "strict pointwise comparisons are unsupported"
    let expanded ← mkForallFVars #[i] term
    let equivalence ← if let .eq := relation then
        mkAppOptM ``funext_iff #[some index, some (← mkLambdaFVars #[i] target),
          some lhs, some rhs]
      else pure (mkApp (mkConst ``Iff.rfl) body)
    return (expanded, equivalence)

private def transport (point original certificate equivalence : Expr) : MetaM Expr := do
  let original ← mkLambdaFVars #[point] original
  let equivalence ← mkLambdaFVars #[point] equivalence
  let result ← mkAppM ``Morew.DCP.ConstraintDerivation.transport #[certificate, equivalence]
  let expected := (← inferType result).getAppArgs.back!
  unless ← isDefEq expected original do
    throwError "constraint transport changed the original predicate"
  return result

-- Recognize both sides independently of other constraints. A domain-relative
-- affine derivation cannot establish a guard used to construct that domain.
private def scalar (session : AnalysisContext) (prepared : PreparedDomain)
    (affineOnly : Bool) (point body : Expr) (required : Curvature) : CheckM Expr := do
  unless affineOnly do
    let source ← mkLambdaFVars #[point] body
    return ← ExceptT.mk (session.derivePrepared source prepared required)
  let ctx ← Check.Context.create session prepared.domain (collect := false)
  let proof ← if ← Expr.depends point body then do
      -- Expose the same reducible aliases and literal coordinates as the guard index.
      let operand ← Evidence.Comparison.normalizeComparisonOperand body session.spend
      let source ← mkLambdaFVars #[point] operand
      let certificate ← ExceptT.mk (Check.affine ctx source)
      mkAppM ``Morew.DCP.Derivation.ofAffine #[certificate, prepared.domain.convexity]
    else
      mkAppM ``Morew.DCP.Derivation.const #[prepared.domain.convexity, body]
  (← Check.finish ctx point body ⟨pure proof⟩ required).build

private partial def certify (session : AnalysisContext) (prepared : PreparedDomain)
    (affineOnly : Bool) (point original : Expr) : CheckM Expr := do
  let domain := prepared.domain
  tick session original
  let body ← Normalize.reduce point original
  if let .letE name type value rest _ := body then
    if (← Expr.depends point type) || (← Expr.depends point value) then
      return ← certify session prepared affineOnly point (← Normalize.reduce point body false)
    return ← withLetDecl name type value fun binding => do
      let result ← certify session prepared affineOnly point (rest.instantiate1 binding)
      mkLetFVars #[binding] result (generalizeNondepLet := false)
  if body.isConstOf ``True then
    return ← mkAppM ``Morew.DCP.ConstraintDerivation.truth #[domain.convexity]
  if body.isAppOfArity ``And 2 then
    let args := body.getAppArgs
    let left ← certify session prepared affineOnly point args[0]!
    let right ← certify session prepared affineOnly point args[1]!
    return ← mkAppM ``Morew.DCP.ConstraintDerivation.and #[left, right]
  if let some expanded ← interval? point body then
    return ← certify session prepared affineOnly point expanded
  if let some convexity := matrixDomain? body then
    let matrix ← Evidence.Comparison.normalizeComparisonOperand body.appArg! session.spend
    let some n ← Expr.squareRealMatrixDimension? (← inferType matrix)
      | reject body "expected a real square matrix indexed by Fin"
    let convex ← mkAppOptM convexity #[some n]
    let target := (← inferType convex).appArg!
    unless ← isDefEq (← mkAppM ``Membership.mem #[target, matrix]) body do
      reject body "unsupported matrix predicate instance"
    let ctx ← Check.Context.create session domain (collect := false)
    return ← Check.withMatrixAffine ctx (← mkLambdaFVars #[point] matrix) matrix fun certificate =>
      mkAppM ``Morew.DCP.ConstraintDerivation.certifiedAffineMem
        #[certificate, target, domain.convexity, convex]
  if let some (relation, type, lhs, rhs) := relation? body then
    unless ← canonicalRelation body relation type do
      reject body (match relation with
        | .lt | .gt => "strict comparisons require canonical real order"
        | _ => "unsupported pointwise order instance")
    if ← isDefEq type q(ℝ) then
      let (left, right, curvature, constructor) := match relation with
        | .le => (lhs, rhs, Curvature.convex, ``Morew.DCP.ConstraintDerivation.le)
        | .ge => (rhs, lhs, Curvature.convex, ``Morew.DCP.ConstraintDerivation.le)
        | .lt => (lhs, rhs, Curvature.convex, ``Morew.DCP.ConstraintDerivation.lt)
        | .gt => (rhs, lhs, Curvature.convex, ``Morew.DCP.ConstraintDerivation.lt)
        | .eq => (lhs, rhs, Curvature.affine, ``Morew.DCP.ConstraintDerivation.eq)
      let left ← scalar session prepared affineOnly point left curvature
      let right ← scalar session prepared affineOnly point right
        (if curvature == .affine then .affine else .concave)
      return ← mkAppM constructor #[left, right]
    let .forallE _ index target _ ← whnf type
      | reject body "expected a real scalar or finite pointwise comparison"
    unless !target.hasLooseBVars do reject body "dependent pointwise comparisons are unsupported"
    let some finite ← finiteInstance? index
      | reject body "pointwise comparisons require a finite index type"
    let (expanded, equivalence) ← expandPointwise body relation lhs rhs index target
    let result ← Check.withInstances `_dcpConstraintFinite [finite] <|
      certify session prepared affineOnly point expanded
    transport point original result (← mkAppM ``Iff.symm #[equivalence])
  else if let .forallE name index rest info := body then
    if ← Expr.depends point index then reject body "the family index type depends on a decision"
    withLocalDecl name info index fun i => do
      if let some (set, supported) ← support? session point i (rest.instantiate1 i) then
        let .forallE name membership child info := supported | unreachable!
        let terms ← withLocalDecl name info membership fun hi => do
          let child := child.instantiate1 hi
          if ← emptySupport point index set then
            let contradiction ← mkAppM ``Finset.notMem_empty #[i, hi]
            let target ← mkAppM ``Morew.DCP.ConstraintDerivation
              #[domain.domain, ← mkLambdaFVars #[point] child]
            let result ← mkAppOptM ``False.elim #[some target, some contradiction]
            return ← mkLambdaFVars #[i, hi] result
          if ← Expr.depends hi child then
            reject body "finite-support predicates may not depend on the membership proof"
          let result ← certify session prepared affineOnly point child
          mkLambdaFVars #[i, hi] result
        return ← mkAppM ``Morew.DCP.ConstraintDerivation.all #[set, domain.convexity, terms]
      let some finite ← finiteInstance? index
        | reject body "constraint families require a finite index or an independent finite support"
      let term ← if let some empty ← synthInstance? (← mkAppM ``IsEmpty #[index]) then do
          let target ← mkAppM ``Morew.DCP.ConstraintDerivation
            #[domain.domain, ← mkLambdaFVars #[point] (rest.instantiate1 i)]
          let motive ← mkLambdaFVars #[i] target
          mkAppOptM ``isEmptyElim #[some index, some empty, some motive, some i]
        else certify session prepared affineOnly point (rest.instantiate1 i)
      let terms ← mkLambdaFVars #[i] term
      return ← Check.withInstances `_dcpConstraintFinite [finite] <|
        mkAppM ``Morew.DCP.ConstraintDerivation.allOfFintype #[domain.convexity, terms]
  else
    reject body "expected True, conjunctions, comparisons, intervals, matrix domains, or finite families"

private def conjunction (proofs : List Expr) : MetaM Expr := do
  match proofs with
  | [] => pure (mkConst ``True.intro)
  | [proof] => pure proof
  | proof :: rest => mkAppM ``And.intro #[proof, ← conjunction rest]

-- Distribute finite binders over the ordered conjunction without enumerating indices.
private def quantify (bindings : Array Expr) (rows : List Expr) (proof : Expr) :
    MetaM (List Expr × Expr) := do
  let quantified ← rows.mapM (mkForallFVars bindings)
  let mut proof := proof
  for binding in bindings.reverse do
    proof ← mkAppM ``forall_congr' #[← mkLambdaFVars #[binding] proof]
  if let [_] := rows then return (quantified, proof)
  let source ← mkForallFVars bindings (mkAndN rows)
  let target := mkAndN quantified
  let forward ← withLocalDeclD `h source fun h => do
    let parts ← Rewrite.Decomposition.conjunctionParts rows.length (mkAppN h bindings)
    let parts ← parts.toList.mapM (mkLambdaFVars bindings)
    mkLambdaFVars #[h] (← conjunction parts)
  let backward ← withLocalDeclD `h target fun h => do
    let parts ← Rewrite.Decomposition.conjunctionParts rows.length h
    let joined ← conjunction (parts.toList.map (mkAppN · bindings))
    mkLambdaFVars #[h] (← mkLambdaFVars bindings joined)
  let distributed ← mkAppM ``Iff.intro #[forward, backward]
  return (quantified, ← mkAppM ``Iff.trans #[proof, distributed])

private partial def split (session : AnalysisContext) (point original : Expr) :
    CheckM (List Expr × Expr) := do
  tick session original
  let body ← Normalize.reduce point original
  if let .letE name type value rest _ := body then
    return ← withLetDecl name type value fun binding => do
      let (rows, proof) ← split session point (rest.instantiate1 binding)
      let rows ← rows.mapM fun row =>
        mkLetFVars #[binding] row (usedLetOnly := false) (generalizeNondepLet := false)
      let proof ← mkLetFVars #[binding] proof
        (usedLetOnly := false) (generalizeNondepLet := false)
      return (rows, proof)
  if let some expanded ← interval? point body then
    return ← split session point expanded
  if let some (relation, type, lhs, rhs) := relation? body then
    if let .forallE _ index target _ ← whnf type then
      let supported ← if let .eq := relation then Option.isSome <$> canonicalLE? type
        else canonicalRelation body relation type
      if supported && !target.hasLooseBVars then
        let (expanded, equivalence) ← expandPointwise body relation lhs rhs index target
        let (rows, proof) ← split session point expanded
        return (rows, ← mkAppM ``Iff.trans #[equivalence, proof])
  if body.isConstOf ``True then return ([], mkApp (mkConst ``Iff.rfl) body)
  if body.isAppOfArity ``And 2 then
    let args := body.getAppArgs
    let (left, hl) ← split session point args[0]!
    let (right, hr) ← split session point args[1]!
    let proof ← mkAppM ``and_congr #[hl, hr]
    return (left ++ right, ← mkAppM ``Iff.trans
      #[proof, ← Rewrite.Decomposition.appendIff left right])
  if let .forallE name index rest info := body then
    unless ← Expr.depends point index do
      let supported ← withLocalDecl name info index fun i => do
        if let some (_, bounded) ← support? session point i (rest.instantiate1 i) then
          let .forallE name membership child info := bounded | unreachable!
          return ← withLocalDecl name info membership fun hi => do
            let (rows, proof) ← split session point (child.instantiate1 hi)
            return some (← quantify #[i, hi] rows proof)
        if (← finiteInstance? index).isSome then
          let (rows, proof) ← split session point (rest.instantiate1 i)
          return some (← quantify #[i] rows proof)
        return none
      if let some result := supported then return result
  return ([body], mkApp (mkConst ``Iff.rfl) body)

private def predicateInput (predicate : Expr) : MetaM Expr := do
  unless ← Morew.Elab.Evidence.complete predicate do
    throwError "constraint predicate contains unresolved terms or proof placeholders"
  let .forallE _ input output _ ← whnf (← inferType predicate)
    | throwError "expected a predicate on the decision space"
  unless !output.hasLooseBVars && (← isDefEq output q(Prop)) do
    throwError "expected a predicate on the decision space"
  checkWithKernel predicate
  return input

private def withGuardInstances (instances : List Expr)
    (action : MetaM (Except Expr.Error Guards)) : MetaM (Except Expr.Error Guards) := do
  match instances with
  | [] => action
  | inst :: rest =>
    withLetDecl `_dcpConstraintFinite (← inferType inst) inst fun binding => do
      let result ← withGuardInstances rest action
      return result.map fun guards => {
        predicates := guards.predicates.map (fun p => p.replaceFVar binding inst)
        equivalence := guards.equivalence.replaceFVar binding inst }

end Constraint

/-- Certify a constraint on the supplied convex domain. Guard admission requires
global affine certificates before the common domain is available. -/
def AnalysisContext.deriveConstraint (session : AnalysisContext) (predicate : Expr)
    (domain : DomainContext) (affineOnly : Bool := false) : MetaM (Except Expr.Error Expr) :=
    State.withIsolatedMVars do
  try
    let prepared ← prepareDomain predicate domain
    let .ok prepared := prepared | return prepared.map fun _ => predicate
    let instances := ((← Expr.sourceFiniteInstancesSyntax predicate) ++
      (← session.finiteInstances domain.domain)).toList.eraseDups
    let result ← (prepared.withAlgebra (m := Constraint.CheckM) do
      Check.withInstances `_dcpConstraintFinite instances do
        withLocalDeclD `point prepared.input fun point =>
          Constraint.certify session prepared affineOnly point (mkApp predicate point)).run
    if ← session.exhausted then return .error (← session.limitError predicate)
    let .ok result := result | return result
    let result ← instantiateMVars result
    unless (← isDefEq (← inferType result) (← prepared.constraintType predicate)) &&
        (← Morew.Elab.Evidence.complete result) do
      throwError "constraint analysis returned incomplete or mismatched evidence"
    checkWithKernel result
    return .ok result
  catch error =>
    if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
    return .error { expression := predicate, reason := ← addMessageContext error.toMessageData }

/-- Certify the exact predicate without inferring or adding constraints. -/
def deriveConstraint (predicate : Expr) (domain : DomainContext)
    (config? : Option Config := none) :
    MetaM (Except Expr.Error Expr) := do
  (← AnalysisContext.create config?).deriveConstraint predicate domain

/-- Split conjunctions under finite binders, preserving exact predicates and source order. -/
def AnalysisContext.decomposeConstraint (session : AnalysisContext) (predicate : Expr) :
    MetaM (Except Expr.Error Constraint.Guards) := State.withIsolatedMVars do
  try
    let input ← Constraint.predicateInput predicate
    let instances ← Expr.sourceFiniteInstancesSyntax predicate
    Constraint.withGuardInstances instances.toList <| withLocalDeclD `point input fun point => do
      let result ← (Constraint.split session point (mkApp predicate point)).run
      let .ok (bodies, proof) := result | do
        let .error error := result | unreachable!
        return .error error
      let predicates ← bodies.toArray.mapM (mkLambdaFVars #[point])
      let equivalence ← instantiateMVars (← mkLambdaFVars #[point] proof)
      let expected ← mkForallFVars #[point] (mkApp2 (mkConst ``Iff)
        (mkApp predicate point) (mkAndN bodies))
      unless (← isDefEq (← inferType equivalence) expected) &&
          (← Morew.Elab.Evidence.complete equivalence) do
        throwError "constraint decomposition changed the original predicate"
      checkWithKernel equivalence
      return .ok { predicates, equivalence }
  catch error =>
    if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
    return .error { expression := predicate, reason := ← addMessageContext error.toMessageData }

end Morew.Elab.DCP
