/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.Elab.Affine.Space
public meta import Morew.Elab.Expr
public meta import Morew.Elab.State
public import Lean.Meta.Basic
public import Qq

/-! Finite-dimensional decision algebra shared by DCP and conic forms. -/

public section

namespace Morew.Elab.Affine.DecisionSpace

open Lean Lean.Meta Qq

/-- Canonical finite-dimensional algebra for a form's decision domain. -/
structure Domain (X : Type*) where
  /-- Exactly the algebra used by certified affine maps. -/
  algebra : Affine.Space.Structure X
  /-- Finite dimension for this additive group and scalar multiplication. -/
  finite : @FiniteDimensional ℝ X inferInstance algebra.group algebra.module

namespace Domain

/-- Standard real algebra and its finite dimension. -/
abbrev real : Domain ℝ := ⟨Affine.Space.Structure.real, inferInstance⟩

/-- Standard finite Euclidean algebra. -/
abbrev euclidean (n : ℕ) : Domain (EuclideanSpace ℝ (Fin n)) :=
  ⟨Affine.Space.Structure.euclidean n, inferInstance⟩

/-- Algebra on the named symmetric-matrix submodule. -/
abbrev symmetricMatrix (n : ℕ) : Domain (Morew.SymmMatrix n) :=
  ⟨Affine.Space.Structure.symmetricMatrix n, inferInstance⟩

/-- Product algebra with finiteness proved for the supplied component structures. -/
abbrev prod {X Y : Type*} (a : Domain X) (b : Domain Y) :
    Domain (X × Y) where
  algebra := Affine.Space.Structure.prod a.algebra b.algebra
  finite := by
    let := a.algebra.group
    let := a.algebra.module
    let := a.finite
    let := b.algebra.group
    let := b.algebra.module
    let := b.finite
    exact inferInstance

/-- Finite function-space algebra requires no enumeration or ambient norm. -/
abbrev pi (ι : Type*) [Finite ι] {Y : Type*} (a : Domain Y) :
    Domain (ι → Y) where
  algebra := Affine.Space.Structure.pi ι a.algebra
  finite := by
    let := a.algebra.group
    let := a.algebra.module
    let := a.finite
    exact inferInstance

end Domain

private meta def finishDomain (type data : Expr) : MetaM Expr := do
  let dataType ← mkAppM ``Domain #[type]
  mkAppOptM ``id #[some dataType, some data]

private meta partial def buildDomain (type : Expr) : MetaM Expr := do
  if let some n ← Expr.symmetricMatrixDimension? type then
    return ← finishDomain type (← mkAppM ``Domain.symmetricMatrix #[n])
  let shape ← whnf type
  if shape.isConstOf ``Real then
    finishDomain type (mkConst ``Domain.real)
  else if let some n ← Expr.euclideanDimension? shape then
    finishDomain type (← mkAppM ``Domain.euclidean #[n])
  else if shape.isAppOfArity ``Prod 2 then
    let left ← buildDomain shape.getAppArgs[0]!
    let right ← buildDomain shape.getAppArgs[1]!
    finishDomain type (← mkAppM ``Domain.prod #[left, right])
  else if let .forallE _ index body _ := shape then
    let body ← Core.betaReduce (← whnf body)
    if body.hasLooseBVars || (← isProp index) then
      throwError "affine rows require a nondependent function space, got {type}"
    let target ← buildDomain body
    finishDomain type (← mkAppM ``Domain.pi #[index, target])
  else
    throwError "unsupported affine row domain {type}"

/-- Expose decision-space aliases in persisted instance types for typeclass synthesis. -/
meta partial def structuralDomain (type : Expr) : MetaM Expr := do
  if let some n ← Expr.symmetricMatrixDimension? type then
    return ← mkAppM ``Morew.SymmMatrix #[n]
  let shape ← whnf type
  if shape.isConstOf ``Real then
    return shape
  if let some dimension ← Expr.euclideanDimension? shape then
    let n : Q(Nat) := dimension
    return q(EuclideanSpace ℝ (Fin $n))
  if shape.isAppOfArity ``Prod 2 then
    return ← mkAppM ``Prod #[← structuralDomain shape.getAppArgs[0]!,
      ← structuralDomain shape.getAppArgs[1]!]
  if let .forallE _ index body _ := shape then
    let body ← Core.betaReduce (← whnf body)
    if body.hasLooseBVars || (← isProp index) then
      throwError "affine rows require a nondependent function space, got {type}"
    -- Index aliases can carry their own finiteness evidence. Preserve that spelling.
    return ← mkArrow index (← structuralDomain body)
  throwError "unsupported affine row domain {type}"

private meta def domainInstances (domain : Expr) : MetaM (List Expr) := do
  let data ← buildDomain domain
  let algebra ← mkAppM ``Domain.algebra #[data]
  return [
    q(inferInstance : AddCommGroup ℝ), q(inferInstance : Module ℝ ℝ),
    ← mkAppM ``Affine.Space.Structure.group #[algebra],
    ← mkAppM ``Affine.Space.Structure.module #[algebra],
    ← mkAppM ``Domain.finite #[data]]

/-- Build data and its proof using canonical finite-dimensional decision structures. -/
meta def withCanonicalDomainPair (domain : Expr)
    (action : MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
  State.withInstancesPair `_rowCanonical (← domainInstances domain) action

/-- Build a form using the affine maps' canonical finite-dimensional structures. -/
meta def withCanonicalDomain (domain : Expr) (action : MetaM Expr) : MetaM Expr := do
  State.withInstances `_rowCanonical (← domainInstances domain) action

end Morew.Elab.Affine.DecisionSpace
