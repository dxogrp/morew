/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Conic.Basic
public import Morew.Elab.Affine.DecisionSpace
public meta import Morew.Elab.Expr
public meta import Morew.Elab.State
public import Lean.Meta.Basic
public import Qq

/-! Canonical normed and ordered structures for cone coordinates. -/

public section

namespace Morew.Elab.Cone.Space

open Lean Lean.Meta Qq

-- Keep the original names available to callers importing cone spaces.
export Morew.Elab.Affine.DecisionSpace
  (Domain structuralDomain withCanonicalDomain withCanonicalDomainPair)

namespace Domain

export Morew.Elab.Affine.DecisionSpace.Domain
  (mk algebra finite real euclidean symmetricMatrix prod pi
   rec recOn casesOn ctorIdx noConfusion noConfusionType
   mk.inj mk.injEq mk.noConfusion mk.sizeOf_spec)

end Domain

/-- The canonical normed structures chosen for cone coordinates. -/
structure Structure (X : Type*) where
  /-- The chosen normed additive group. -/
  group : NormedAddCommGroup X
  /-- Real scalar multiplication for the chosen normed group. -/
  space : @NormedSpace ℝ X inferInstance group.toSeminormedAddCommGroup
  /-- Finite dimension for precisely the chosen additive and scalar structures. -/
  finite : @FiniteDimensional ℝ X inferInstance group.toAddCommGroup space.toModule

namespace Structure

-- Coordinate instances must remain recognizable by instance search.

/-- Standard real normed structures, resolved in this fixed context. -/
noncomputable abbrev real : Structure ℝ := ⟨inferInstance, inferInstance, inferInstance⟩

/-- Standard finite Euclidean normed structures, independent of ambient instances. -/
noncomputable abbrev euclidean (n : ℕ) : Structure (EuclideanSpace ℝ (Fin n)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The symmetric submodule inherits the fixed nested-function matrix norm. -/
noncomputable abbrev symmetricMatrix (n : ℕ) : Structure (Morew.SymmMatrix n) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Product normed structures from two explicitly supplied factors. -/
noncomputable abbrev prod {X Y : Type*} (a : Structure X) (b : Structure Y) :
    Structure (X × Y) := by
  letI := a.group
  letI := a.space
  letI := a.finite
  letI := b.group
  letI := b.space
  letI := b.finite
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Finite function-space normed structures from the supplied range. -/
noncomputable abbrev pi (ι : Type*) [Fintype ι] {Y : Type*} (a : Structure Y) :
    Structure (ι → Y) := by
  letI := a.group
  letI := a.space
  letI := a.finite
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end Structure

-- Preserve `Matrix` aliases in local instance types for typeclass matching.
private meta def finishSpace (type data : Expr) : MetaM Expr := do
  let dataType ← mkAppM ``Structure #[type]
  mkAppOptM ``id #[some dataType, some data]

private meta partial def buildSpace (type : Expr) : MetaM Expr := do
  if let some n ← Expr.symmetricMatrixDimension? type then
    return ← finishSpace type (← mkAppM ``Structure.symmetricMatrix #[n])
  let shape ← whnf type
  if shape.isConstOf ``Real then
    finishSpace type (mkConst ``Structure.real)
  else if let some n ← Expr.euclideanDimension? shape then
    finishSpace type (← mkAppM ``Structure.euclidean #[n])
  else if shape.isAppOfArity ``Prod 2 then
    let left ← buildSpace shape.getAppArgs[0]!
    let right ← buildSpace shape.getAppArgs[1]!
    finishSpace type (← mkAppM ``Structure.prod #[left, right])
  else if let .forallE _ index body _ := shape then
    let body ← Core.betaReduce (← whnf body)
    if body.hasLooseBVars || (← isProp index) then
      throwError "affine rows require a nondependent function space, got {type}"
    let target ← buildSpace body
    let fintypeType ← mkAppM ``Fintype #[index]
    let fintype ← match ← trySynthInstance fintypeType with
      | .some inst => pure inst
      | _ => mkAppOptM ``Fintype.ofFinite #[some index, none]
    let data ← mapLetDeclZeta `_rowIndex fintypeType fintype fun _ =>
      mkAppM ``Structure.pi #[index, target]
    finishSpace type data
  else
    throwError "unsupported affine row domain {type}"

private meta def realInstances : Array Expr := #[
  q(inferInstance : NormedAddCommGroup ℝ),
  q(inferInstance : NormedSpace ℝ ℝ),
  q(inferInstance : FiniteDimensional ℝ ℝ),
  q(inferInstance : PartialOrder ℝ),
  q(inferInstance : IsOrderedAddMonoid ℝ),
  q(inferInstance : PosSMulMono ℝ ℝ)]

private meta def targetInstances (type : Expr) : MetaM (Array Expr) := do
  let shape ← whnf type
  if shape.isConstOf ``Real then return realInstances
  let .forallE _ index body _ := shape | throwError "unsupported affine row target {type}"
  unless (← whnf body).isConstOf ``Real do
    throwError "unsupported affine row target {type}"
  let index ← whnf index
  unless index.isAppOfArity ``Fin 1 do
    throwError "unsupported affine row target {type}"
  let n : Q(Nat) := index.getAppArgs[0]!
  return #[
    q(inferInstance : NormedAddCommGroup (Fin $n → ℝ)),
    q(inferInstance : NormedSpace ℝ (Fin $n → ℝ)),
    q(inferInstance : FiniteDimensional ℝ (Fin $n → ℝ)),
    q(inferInstance : PartialOrder (Fin $n → ℝ)),
    q(inferInstance : IsOrderedAddMonoid (Fin $n → ℝ)),
    q(inferInstance : PosSMulMono ℝ (Fin $n → ℝ))]

/-- Construct a row with canonical decision algebra and normed, ordered targets.
Substitute temporary instances into the result. -/
meta def withCanonicalSpaces (domain target : Expr)
    (action : MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
  let (group, module) ← Affine.Space.canonicalSpace domain
  let instances := realInstances ++ #[group, module] ++ (← targetInstances target)
  State.withInstancesPair `_rowCanonical instances.toList action

/-- Construct a cone-membership row using canonical normed structures on its
coordinate space. Cone coordinates need no order structure. -/
meta def withCanonicalConeSpaces (domain target : Expr)
    (action : MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
  let (group, module) ← Affine.Space.canonicalSpace domain
  let targetData ← buildSpace target
  let instances := realInstances ++ #[
    group, module,
    ← mkAppM ``Structure.group #[targetData],
    ← mkAppM ``Structure.space #[targetData],
    ← mkAppM ``Structure.finite #[targetData]]
  State.withInstancesPair `_rowCanonical instances.toList action

end Morew.Elab.Cone.Space
