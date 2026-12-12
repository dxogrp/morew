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
Named predicates remain closed. Scalar expression analysis shares the caller's
search and expansion budgets. -/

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

private def tick (session : AnalysisSession) (expression : Expr) : CheckM Unit := do
  unless ← session.spend do
    reject expression m!"exhausted morew.dcp.maxSearchSteps (limit {session.config.maxSearchSteps})"

private def withInstances (instances : List Expr) (action : CheckM Expr) : CheckM Expr := do
  match instances with
  | [] => action
  | inst :: rest =>
    mapLetDeclZeta `_dcpConstraintFinite (← inferType inst) inst fun _ =>
      withInstances rest action

private def finiteInstance? (index : Expr) : MetaM (Option Expr) := do
  if ← isProp index then return none
  if let some inst ← synthInstance? (← mkAppM ``Fintype #[index]) then return some inst
  let some finite ← synthInstance? (← mkAppM ``Finite #[index]) | return none
  return some (← mkAppOptM ``Fintype.ofFinite #[some index, some finite])

-- Preserve the actual finite carrier and membership instance before any unfolding.
private partial def support? (session : AnalysisSession) (point index body : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let body ← session.reduce point body
  if let .letE name type value rest _ := body then
    unless ← session.spend do
      throwError "exhausted morew.dcp.maxSearchSteps (limit {session.config.maxSearchSteps})"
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
  let membership ← session.reduce point membership false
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

-- Rank zero means decision-independent. Other ranks are one more than the
-- nesting depth of operations outside the elementary affine syntax.
private partial def guardRank (point : Expr) (ranks : IO.Ref (ExprMap Nat))
    (original : Expr) : MetaM Nat := do
  if let some rank := (← ranks.get)[original]? then return rank
  let rank ← visit (← Expr.reduceStructure original)
  ranks.modify (·.insert original rank)
  return rank
where
  visit (expression : Expr) : MetaM Nat := do
    if expression == point then return 1
    if let .proj _ _ value := expression then return ← guardRank point ranks value
    unless expression.isApp do
      -- Local values and types can carry decision dependencies, including proofs.
      return if ← Expr.depends point expression then 2 else 0
    let head := expression.getAppFn
    let args ← expression.getAppArgs.mapM (guardRank point ranks)
    let argRank := args.foldl max 0
    let rank := max argRank (← guardRank point ranks head)
    if rank == 0 then return 0
    let elementary := match head.constName? with
      | some ``Prod.fst | some ``Prod.snd | some ``Neg.neg =>
        args.size == 3 && (args.extract 0 2).all (· == 0)
      | some ``HAdd.hAdd | some ``HSub.hSub =>
        args.size == 6 && (args.extract 0 4).all (· == 0)
      | some ``HMul.hMul | some ``HSMul.hSMul =>
        args.size == 6 && (args.extract 0 4).all (· == 0) && (args[4]! == 0 || args[5]! == 0)
      | some ``HDiv.hDiv => args.size == 6 && (args.extract 0 4).all (· == 0) && args[5]! == 0
      -- Coordinate applications use decision-independent index expressions.
      | none => argRank == 0
      | _ => false
    return if elementary then rank else rank + 1

private def matrixDomain? (body : Expr) : Option Name :=
  match body.getAppFn.constName? with
  | some ``Matrix.IsSymm => some ``Morew.DCP.convex_isSymm
  | some ``Matrix.PosSemidef => some ``Morew.DCP.convex_posSemidef
  | some ``Matrix.PosDef => some ``Morew.DCP.convex_posDef
  | _ => none

private partial def comparisonDepth? (point body : Expr) : MetaM (Option Nat) := do
  let body ← Expr.reduceStructure body
  if (matrixDomain? body).isSome then return some 0
  if let .forallE name type rest info := body then
    withLocalDecl name info type fun binding => comparisonDepth? point (rest.instantiate1 binding)
  else if let some (_, _, left, right) := relation? body then
    let ranks ← IO.mkRef ({} : ExprMap Nat)
    return some (max (← guardRank point ranks left) (← guardRank point ranks right) - 1)
  else return none

/-- Use the depth of decision-dependent operations as a guard scheduling hint.
Basic affine expressions have depth zero. Ordinary certification still checks
canonical operations, support and domain conditions. -/
def guardDepth? (predicate : Expr) : MetaM (Option Nat) := do
  try
    lambdaTelescope predicate fun parameters body => do
      let some point := parameters[0]? | return none
      comparisonDepth? point body
  catch error =>
    if error.isInterrupt || error.isMaxRecDepth || error.isMaxHeartbeat then throw error
    return none

private def canonicalRelation (body : Expr) (relation : Relation) (type : Expr) : MetaM Bool := do
  match relation with
  | .eq => return true
  | .le | .ge =>
    let some canonical ← canonicalLE? type | return false
    isDefEq body.getAppArgs[1]! canonical
  | .lt | .gt =>
    return (← isDefEq type q(ℝ)) &&
      (← isDefEq body.getAppArgs[1]! q(inferInstance : LT ℝ))

private def interval? (session : AnalysisSession) (point body : Expr) : MetaM (Option Expr) := do
  unless body.isAppOfArity ``Membership.mem 5 do return none
  let args := body.getAppArgs
  let set ← session.reduce point args[3]! false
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
private def pointwiseCoordinates (session : AnalysisSession) (lhs rhs index target : Expr) :
    MetaM (Expr × Expr) := do
  let left := mkApp lhs index
  let right := mkApp rhs index
  unless ← isDefEq target q(ℝ) do return (left, right)
  let theorems ← session.pointwiseTheorems
  let context ← Simp.mkContext (config := { zeta := false }) (simpTheorems := #[theorems])
  let expose (coordinate : Expr) : MetaM Expr := do
    let (scalar, _) ← dsimp coordinate context
    if ← isDefEq coordinate scalar then return scalar
    return coordinate
  return (← expose left, ← expose right)

private def expandPointwise (session : AnalysisSession) (body : Expr) (relation : Relation)
    (lhs rhs index target : Expr) : MetaM (Expr × Expr) :=
  withLocalDeclD `i index fun i => do
    let (left, right) ← pointwiseCoordinates session lhs rhs i target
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

private partial def certify (session : AnalysisSession) (prepared : PreparedDomain)
    (point original : Expr) : CheckM Expr := do
  let domain := prepared.domain
  tick session original
  let body ← session.reduce point original
  if let .letE name type value rest _ := body then
    if (← Expr.depends point type) || (← Expr.depends point value) then
      return ← certify session prepared point (← session.reduce point body false)
    return ← withLetDecl name type value fun binding => do
      let result ← certify session prepared point (rest.instantiate1 binding)
      mkLetFVars #[binding] result (generalizeNondepLet := false)
  if body.isConstOf ``True then
    return ← mkAppM ``Morew.DCP.ConstraintDerivation.truth #[domain.convexity]
  if body.isAppOfArity ``And 2 then
    let args := body.getAppArgs
    let left ← certify session prepared point args[0]!
    let right ← certify session prepared point args[1]!
    return ← mkAppM ``Morew.DCP.ConstraintDerivation.and #[left, right]
  if let some expanded ← interval? session point body then
    return ← certify session prepared point expanded
  if let some convexity := matrixDomain? body then
    let matrix := body.appArg!
    let matrixType ← inferType matrix
    let some n ← Expr.squareRealMatrixDimension? matrixType
      | reject body "expected a real square matrix indexed by Fin"
    let convex ← mkAppOptM convexity #[some n]
    let target := (← inferType convex).appArg!
    unless ← isDefEq (← mkAppM ``Membership.mem #[target, matrix]) body do
      reject body "unsupported matrix predicate instance"
    let ctx ← Check.Context.create session domain
    let certifyMatrix : CheckM Expr := do
      let certificate ← Check.matrixAffine ctx (← mkLambdaFVars #[point] matrix) matrix 0
      mkAppM ``Morew.DCP.ConstraintDerivation.certifiedAffineMem
        #[certificate, target, domain.convexity, convex]
    if matrixType.isAppOf ``Matrix then return ← certifyMatrix
    -- Typeclass search cannot unfold every alias for the matrix codomain.
    let (group, module) ← Affine.Space.canonicalSpace matrixType
    return ← withInstances [group, module] certifyMatrix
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
      let leftSource ← mkLambdaFVars #[point] left
      let rightSource ← mkLambdaFVars #[point] right
      let left ← ExceptT.mk (session.derivePrepared leftSource prepared curvature)
      let right ← ExceptT.mk (session.derivePrepared rightSource prepared
        (if curvature == .affine then .affine else .concave))
      return ← mkAppM constructor #[left, right]
    let .forallE _ index target _ ← whnf type
      | reject body "expected a real scalar or finite pointwise comparison"
    unless !target.hasLooseBVars do reject body "dependent pointwise comparisons are unsupported"
    let some finite ← finiteInstance? index
      | reject body "pointwise comparisons require a finite index type"
    let (expanded, equivalence) ← expandPointwise session body relation lhs rhs index target
    let result ← withInstances [finite] (certify session prepared point expanded)
    transport point original result (← mkAppM ``Iff.symm #[equivalence])
  else if let .forallE name index rest info := body then
    if ← Expr.depends point index then reject body "the family index type depends on a decision"
    withLocalDecl name info index fun i => do
      if let some (set, supported) ← support? session point i (rest.instantiate1 i) then
        let .forallE name membership child info := supported | unreachable!
        let terms ← withLocalDecl name info membership fun hi => do
          let child := child.instantiate1 hi
          if ← isDefEq set (← mkAppOptM ``Finset.empty #[some index]) then
            let contradiction ← mkAppM ``Finset.notMem_empty #[i, hi]
            let target ← mkAppM ``Morew.DCP.ConstraintDerivation
              #[domain.domain, ← mkLambdaFVars #[point] child]
            let result ← mkAppOptM ``False.elim #[some target, some contradiction]
            return ← mkLambdaFVars #[i, hi] result
          if ← Expr.depends hi child then
            reject body "finite-support predicates may not depend on the membership proof"
          let result ← certify session prepared point child
          mkLambdaFVars #[i, hi] result
        return ← mkAppM ``Morew.DCP.ConstraintDerivation.all #[set, domain.convexity, terms]
      let some finite ← finiteInstance? index
        | reject body "constraint families require a finite index or an independent finite support"
      let term ← if let some empty ← synthInstance? (← mkAppM ``IsEmpty #[index]) then do
          let target ← mkAppM ``Morew.DCP.ConstraintDerivation
            #[domain.domain, ← mkLambdaFVars #[point] (rest.instantiate1 i)]
          let motive ← mkLambdaFVars #[i] target
          mkAppOptM ``isEmptyElim #[some index, some empty, some motive, some i]
        else certify session prepared point (rest.instantiate1 i)
      let terms ← mkLambdaFVars #[i] term
      return ← withInstances [finite] <|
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

private partial def split (session : AnalysisSession) (point original : Expr) :
    CheckM (List Expr × Expr) := do
  tick session original
  let body ← session.reduce point original
  if let .letE name type value rest _ := body then
    return ← withLetDecl name type value fun binding => do
      let (rows, proof) ← split session point (rest.instantiate1 binding)
      let rows ← rows.mapM fun row =>
        mkLetFVars #[binding] row (usedLetOnly := false) (generalizeNondepLet := false)
      let proof ← mkLetFVars #[binding] proof
        (usedLetOnly := false) (generalizeNondepLet := false)
      return (rows, proof)
  if let some expanded ← interval? session point body then
    return ← split session point expanded
  if let some (relation, type, lhs, rhs) := relation? body then
    if let .forallE _ index target _ ← whnf type then
      let supported ← if let .eq := relation then Option.isSome <$> canonicalLE? type
        else canonicalRelation body relation type
      if supported && !target.hasLooseBVars then
        let (expanded, equivalence) ← expandPointwise session body relation lhs rhs index target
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

/-- Certify a constraint on the supplied convex domain using the shared analysis budget. -/
def AnalysisSession.deriveConstraint (session : AnalysisSession) (predicate : Expr)
    (domain : DomainContext) : MetaM (Except Expr.Error Expr) := State.withIsolatedMVars do
  try
    let prepared ← prepareDomain predicate domain
    let .ok prepared := prepared | return prepared.map fun _ => predicate
    let instances := ((← Expr.sourceFiniteInstancesSyntax predicate) ++
      (← session.finiteInstances domain.domain)).toList.eraseDups
    let result ← (prepared.withAlgebra (m := Constraint.CheckM) do
      Constraint.withInstances instances do
        withLocalDeclD `point prepared.input fun point =>
          Constraint.certify session prepared point (mkApp predicate point)).run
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
    (config? : Option Config := none) (evidence : EvidenceProvider := {}) :
    MetaM (Except Expr.Error Expr) := do
  (← AnalysisSession.create config? evidence).deriveConstraint predicate domain

/-- Split conjunctions under finite binders, preserving exact predicates and source order. -/
def AnalysisSession.decomposeConstraint (session : AnalysisSession) (predicate : Expr) :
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
