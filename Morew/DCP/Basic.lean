/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Core
public import Morew.DCP.Derivation
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Certified disciplined convex programs

DCP data records an objective and constraint derivations on a common convex
domain. The original constraints imply membership in that domain; the domain
does not add a constraint. `Form` certifies equality of the entire problem,
including objective values outside the domain.
-/

@[expose] public section

namespace Morew

universe u

namespace DCP

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- A convex evaluation domain containing every feasible decision. -/
structure CertifiedDomain (feasible : X → Prop) where
  /-- The set on which to certify the objective and all rows. -/
  domain : Set X
  /-- The evaluation domain is convex. -/
  domain_convex : Convex ℝ domain
  /-- Every feasible point belongs to the domain. -/
  feasible_mem_domain : ∀ x, feasible x → x ∈ domain

namespace CertifiedDomain

variable {feasible : X → Prop}

/-- Every feasible decision lies in the entire decision space. -/
def univ : CertifiedDomain feasible :=
  ⟨Set.univ, convex_univ, fun x _ => Set.mem_univ x⟩

/-- Combine two domains for the same feasible predicate. -/
def inter (a b : CertifiedDomain feasible) : CertifiedDomain feasible where
  domain := a.domain ∩ b.domain
  domain_convex := a.domain_convex.inter b.domain_convex
  feasible_mem_domain x hx := ⟨a.feasible_mem_domain x hx, b.feasible_mem_domain x hx⟩

/-- Intersect an indexed family of domains without enumerating the indices. -/
def all {ι : Sort*} (d : ι → CertifiedDomain feasible) : CertifiedDomain feasible where
  domain := {x | ∀ i, x ∈ (d i).domain}
  domain_convex := by
    intro x hx y hy a b ha hb hab i
    exact (d i).domain_convex (hx i) (hy i) ha hb hab
  feasible_mem_domain x hx i := (d i).feasible_mem_domain x hx

/-- Certify a convex restriction on an affine image of a feasible decision. -/
def affinePreimage {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (f : X →ᵃ[ℝ] Y) (s : Set Y)
    (hs : Convex ℝ s) (h : ∀ x, feasible x → f x ∈ s) : CertifiedDomain feasible :=
  ⟨f ⁻¹' s, hs.affine_preimage f, h⟩

/-- A weak affine lower bound on feasible decisions. -/
def lowerBound (f : X →ᵃ[ℝ] ℝ) (a : ℝ) (h : ∀ x, feasible x → a ≤ f x) :
    CertifiedDomain feasible :=
  affinePreimage f (Set.Ici a) (convex_Ici a) h

/-- A strict affine lower bound on feasible decisions. -/
def strictLowerBound (f : X →ᵃ[ℝ] ℝ) (a : ℝ) (h : ∀ x, feasible x → a < f x) :
    CertifiedDomain feasible :=
  affinePreimage f (Set.Ioi a) (convex_Ioi a) h

/-- A weak affine upper bound on feasible decisions. -/
def upperBound (f : X →ᵃ[ℝ] ℝ) (a : ℝ) (h : ∀ x, feasible x → f x ≤ a) :
    CertifiedDomain feasible :=
  affinePreimage f (Set.Iic a) (convex_Iic a) h

/-- A strict affine upper bound on feasible decisions. -/
def strictUpperBound (f : X →ᵃ[ℝ] ℝ) (a : ℝ) (h : ∀ x, feasible x → f x < a) :
    CertifiedDomain feasible :=
  affinePreimage f (Set.Iio a) (convex_Iio a) h

/-- An affine expression is strictly positive on all feasible decisions. -/
def positive (f : X →ᵃ[ℝ] ℝ) (h : ∀ x, feasible x → 0 < f x) :
    CertifiedDomain feasible :=
  strictLowerBound f 0 h

end CertifiedDomain

/-- A manual minimization certificate on its own convex evaluation domain. -/
structure CertifiedMin (f : X → ℝ) where
  /-- The domain on which the objective is certified. -/
  domain : Set X
  /-- The evaluation domain is convex. -/
  domain_convex : Convex ℝ domain
  /-- A derivation of convexity on the domain. -/
  derivation : Derivation domain .convex f

/-- A manual maximization certificate on its own convex evaluation domain. -/
structure CertifiedMax (f : X → ℝ) where
  /-- The domain on which the objective is certified. -/
  domain : Set X
  /-- The evaluation domain is convex. -/
  domain_convex : Convex ℝ domain
  /-- A derivation of concavity on the domain. -/
  derivation : Derivation domain .concave f

/-- A manual constraint certificate on its own convex evaluation domain. -/
structure CertifiedConstraint (predicate : X → Prop) where
  /-- The domain on which the constraint is certified. -/
  domain : Set X
  /-- The evaluation domain is convex. -/
  domain_convex : Convex ℝ domain
  /-- A derivation of convexity of the constraint set within the domain. -/
  derivation : ConstraintDerivation domain predicate

/-- A total constraint predicate certified on an evaluation domain. -/
structure Row (X : Type u) [AddCommGroup X] [Module ℝ X] (domain : Set X) where
  /-- The original constraint predicate. -/
  predicate : X → Prop
  /-- A derivation of convexity of the constraint set within the domain. -/
  derivation : ConstraintDerivation domain predicate

/-- A row holds exactly when its original predicate holds. -/
def Row.Holds {domain : Set X} (row : Row X domain) (x : X) : Prop :=
  row.predicate x

/-- Finite-dimensional disciplined convex-program data.

The rows define feasibility and imply membership in the convex evaluation
domain. Maximization retains the original objective and uses sense `.maximize`.
The sense is stored separately because `OrderDual ℝ` is definitionally equal
to `ℝ`. -/
structure Data (X : Type u) [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] where
  /-- The optimization direction. -/
  sense : ObjectiveSense
  /-- The common domain on which all stored derivations apply. -/
  domain : Set X
  /-- The evaluation domain is convex. -/
  domain_convex : Convex ℝ domain
  /-- The total real-valued objective, with no sign change for maximization. -/
  objective : X → ℝ
  /-- The objective has the curvature required by the stored direction. -/
  objective_dcp : Derivation domain
    (match sense with | .minimize => .convex | .maximize => .concave) objective
  /-- The number of constraint rows. -/
  rowCount : Nat
  /-- Every row uses the same evaluation domain. -/
  rows : Fin rowCount → Row X domain
  /-- Row feasibility supplies the domain needed by the derivations. -/
  feasible_mem_domain : ∀ x, (∀ i, (rows i).Holds x) → x ∈ domain

-- Retain the certificate field naming used by the other problem representations.
attribute [nolint defsWithUnderscore] Data.objective_dcp

variable [FiniteDimensional ℝ X]

namespace Data

/-- The problem with the original objective and the conjunction of the stored rows.
Objective sense is supplied by the declaration's value type, as described in `Data`. -/
def toProblem (data : Data X) : Problem X ℝ where
  objective := data.objective
  feasible x := ∀ i, (data.rows i).Holds x

/-- Conversion preserves objective values at every point. -/
@[simp]
theorem toProblem_objective (data : Data X) (x : X) :
    data.toProblem.objective x = data.objective x := rfl

/-- Feasibility is exactly the conjunction of the stored rows. -/
@[simp]
theorem toProblem_feasible (data : Data X) (x : X) :
    data.toProblem.feasible x ↔ ∀ i, (data.rows i).Holds x := Iff.rfl

/-- The feasible set is convex because every row is convex within the common domain. -/
theorem feasibleSetConvex (data : Data X) :
    Convex ℝ {x | data.toProblem.feasible x} := by
  intro x hx y hy a b ha hb hab i
  exact ((data.rows i).derivation.sound
    ⟨data.feasible_mem_domain x hx, hx i⟩
    ⟨data.feasible_mem_domain y hy, hy i⟩ ha hb hab).2

/-- A minimizing DCP objective is convex on its evaluation domain. -/
theorem obj_convexOn (data : Data X) (sense : data.sense = .minimize) :
    ConvexOn ℝ data.domain data.objective := by
  simpa only [sense, Curvature.Holds] using data.objective_dcp.sound

/-- A maximizing DCP objective is concave on its evaluation domain. -/
theorem obj_concaveOn (data : Data X) (sense : data.sense = .maximize) :
    ConcaveOn ℝ data.domain data.objective := by
  simpa only [sense, Curvature.Holds] using data.objective_dcp.sound

/-- A minimizing DCP objective is convex on the original feasible set. -/
theorem obj_convexOn_feasible (data : Data X) (sense : data.sense = .minimize) :
    ConvexOn ℝ {x | data.toProblem.feasible x} data.objective :=
  (data.obj_convexOn sense).subset (fun x hx => data.feasible_mem_domain x hx)
    data.feasibleSetConvex

/-- A maximizing DCP objective is concave on the original feasible set. -/
theorem obj_concaveOn_feasible (data : Data X) (sense : data.sense = .maximize) :
    ConcaveOn ℝ {x | data.toProblem.feasible x} data.objective :=
  (data.obj_concaveOn sense).subset (fun x hx => data.feasible_mem_domain x hx)
    data.feasibleSetConvex

end Data

/-- A DCP representation with the same objective and feasible set as `p`.
Equality includes objective values outside the evaluation domain. The stored
optimization direction is separate from the equality `represents`. -/
structure Form (p : Problem X ℝ) where
  /-- The DCP data, including its derivations and evaluation domain. -/
  data : Data X
  /-- The objective and feasible predicate represent the entire problem exactly. -/
  represents : data.toProblem = p

/-- Assemble a form from exact row predicates and an independent feasible-domain inclusion. -/
def Form.ofRows (p : Problem X ℝ) (sense : ObjectiveSense) (domain : Set X)
    (domain_convex : Convex ℝ domain)
    (objective : Derivation domain
      (match sense with | .minimize => .convex | .maximize => .concave) p.objective)
    {n : Nat} (rows : Fin n → Row X domain)
    (feasible_iff : ∀ x, (∀ i, (rows i).Holds x) ↔ p.feasible x)
    (included : ∀ x, p.feasible x → x ∈ domain) : Form p where
  data := {
    sense, domain, domain_convex
    objective := p.objective
    objective_dcp := objective
    rowCount := n
    rows
    feasible_mem_domain := fun x hx => included x ((feasible_iff x).mp hx) }
  represents := Problem.ext _ _ (fun _ => rfl) feasible_iff

/-- A represented DCP problem has a convex feasible set. -/
theorem Form.feasibleSetConvex {p : Problem X ℝ} (form : Form p) :
    Convex ℝ {x | p.feasible x} := by
  rw [← form.represents]
  exact form.data.feasibleSetConvex

/-- A representation with minimizing sense certifies convexity on its domain. -/
theorem Form.obj_convexOn {p : Problem X ℝ} (form : Form p)
    (sense : form.data.sense = .minimize) :
    ConvexOn ℝ form.data.domain p.objective := by
  have h := form.data.obj_convexOn sense
  change ConvexOn ℝ form.data.domain form.data.toProblem.objective at h
  simpa only [form.represents] using h

/-- A representation with maximizing sense certifies concavity on its domain. -/
theorem Form.obj_concaveOn {p : Problem X ℝ} (form : Form p)
    (sense : form.data.sense = .maximize) :
    ConcaveOn ℝ form.data.domain p.objective := by
  have h := form.data.obj_concaveOn sense
  change ConcaveOn ℝ form.data.domain form.data.toProblem.objective at h
  simpa only [form.represents] using h

/-- A minimizing representation certifies convexity on the original feasible set. -/
theorem Form.obj_convexOn_feasible {p : Problem X ℝ} (form : Form p)
    (sense : form.data.sense = .minimize) :
    ConvexOn ℝ {x | p.feasible x} p.objective := by
  rw [← form.represents]
  exact form.data.obj_convexOn_feasible sense

/-- A maximizing representation certifies concavity on the original feasible set. -/
theorem Form.obj_concaveOn_feasible {p : Problem X ℝ} (form : Form p)
    (sense : form.data.sense = .maximize) :
    ConcaveOn ℝ {x | p.feasible x} p.objective := by
  rw [← form.represents]
  exact form.data.obj_concaveOn_feasible sense

end DCP

variable {X : Type u} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- Existence of a certified DCP representation. `DCP.Form` carries the derivations;
its stored sense determines which objective-curvature theorem applies. -/
def IsDCP (p : Problem X ℝ) : Prop :=
  Nonempty (DCP.Form p)

/-- A DCP representation implies `IsDCP`. -/
theorem DCP.Form.isDCP {p : Problem X ℝ} (form : DCP.Form p) : IsDCP p := ⟨form⟩

end Morew
