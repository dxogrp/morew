/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Derivation
public import Morew.Affine
public import Morew.QuadConic.Objective

/-!
# DCP certificate adapters

These constructions reuse affine and quadratic certificates and the primitive
DCP rules. Pointwise equality preserves the original total expressions and
predicates, including their values outside the evaluation domain.
-/

@[expose] public section

namespace Morew.DCP

universe u

variable {X : Type u} [AddCommGroup X] [Module ℝ X]
variable {domain : Set X} {curvature : Curvature} {f g : X → ℝ}

namespace Derivation

/-- Every expression derivation supplies convexity of its evaluation domain. -/
theorem domainConvex (derivation : Derivation domain curvature f) : Convex ℝ domain :=
  derivation.sound.domainConvex

/-- Use an existing exact affine certificate. -/
def ofAffine (certificate : Affine.Certified f) (domain_convex : Convex ℝ domain) :
    Derivation domain .affine f :=
  (Derivation.affine domain_convex certificate.map).transport certificate.correct

/-- Multiplication by a fixed nonpositive scalar reverses curvature. -/
def smulNonpos (derivation : Derivation domain curvature f) (a : ℝ) (nonpos : a ≤ 0) :
    Derivation domain curvature.neg (fun x => a * f x) :=
  (derivation.smulNonneg (-a) (neg_nonneg.mpr nonpos)).neg.transport (fun x => by ring)

/-- Multiplication by any fixed scalar preserves affine curvature. -/
noncomputable def smulAffine (derivation : Derivation domain .affine f) (a : ℝ) :
    Derivation domain .affine (fun x => a * f x) := by
  classical
  exact if h : 0 ≤ a then derivation.smulNonneg a h
    else derivation.smulNonpos a (le_of_not_ge h)

/-- Multiplication by any fixed scalar preserves constant curvature. -/
noncomputable def smulConstant (derivation : Derivation domain .constant f) (a : ℝ) :
    Derivation domain .constant (fun x => a * f x) := by
  classical
  exact if h : 0 ≤ a then derivation.smulNonneg a h
    else derivation.smulNonpos a (le_of_not_ge h)

/-- Subtract an expression of the opposite curvature. -/
def sub (left : Derivation domain curvature f) (right : Derivation domain curvature.neg g) :
    Derivation domain curvature (fun x => f x - g x) := by
  cases curvature <;>
    exact (left.add right.neg).transport (fun x => (sub_eq_add_neg (f x) (g x)).symm)

/-- Sum a family indexed by a finite type. -/
def sumAll {ι : Type} [Fintype ι] {f : ι → X → ℝ}
    (domain_convex : Convex ℝ domain) (terms : ∀ i, Derivation domain curvature (f i)) :
    Derivation domain curvature (fun x => ∑ i, f i x) :=
  .sum Finset.univ domain_convex (fun i _ => terms i)

/-- Precompose an atom with a function carrying an exact affine certificate. -/
def compCertifiedAffine {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {atomDomain : Set Y} {outer : Y → ℝ} {inner : X → Y}
    (atom : Atom atomDomain curvature outer) (argument : Affine.Certified inner)
    (domain_convex : Convex ℝ domain) (range : Set.MapsTo inner domain atomDomain) :
    Derivation domain curvature (fun x => outer (inner x)) :=
  (Derivation.compAffine atom argument.map domain_convex
    (fun x hx => by simpa only [argument.correct x] using range hx)).transport
      (fun x => congrArg outer (argument.correct x))

/-- Use an exact affine certificate for the first input in a decreasing convex composition. -/
def compCertifiedProdAntitone {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {atomDomain : Set (Y × ℝ)} {outer : Y × ℝ → ℝ} {first : X → Y} {second : X → ℝ}
    (atom : Atom atomDomain .convex outer) (certificate : Affine.Certified first)
    (argument : Derivation domain .concave second)
    (range : Set.MapsTo (fun x => (first x, second x)) domain atomDomain)
    (antitone : AntitoneRightOn outer atomDomain) :
    Derivation domain .convex (fun x => outer (first x, second x)) :=
  (Derivation.compConvexProdAntitone atom certificate.map argument
    (fun x hx => by simpa only [certificate.correct x] using range hx) antitone).transport
      (fun x => congrArg (fun y => outer (y, second x)) (certificate.correct x))

/-- Reuse a certified convex quadratic objective on a convex evaluation domain. -/
def ofQuadraticMin (certificate : QuadConic.CertifiedMin f)
    (domain_convex : Convex ℝ domain) : Derivation domain .convex f :=
  ((Derivation.atom (curvature := .convex)
    { sound := (QuadConic.convexOn_quadratic certificate.quadratic certificate.curvature).subset
        (fun _ _ => Set.mem_univ _) domain_convex }).add
    ((Derivation.affine domain_convex certificate.affine).weaken .affineConvex)).transport
      certificate.correct

/-- Reuse a certified concave quadratic objective on a convex evaluation domain. -/
def ofQuadraticMax (certificate : QuadConic.CertifiedMax f)
    (domain_convex : Convex ℝ domain) : Derivation domain .concave f :=
  ((Derivation.atom (curvature := .concave)
    { sound := (QuadConic.concaveOn_quadratic certificate.quadratic certificate.curvature).subset
        (fun _ _ => Set.mem_univ _) domain_convex }).add
    ((Derivation.affine domain_convex certificate.affine).weaken .affineConcave)).transport
      certificate.correct

end Derivation

namespace ConstraintDerivation

/-- The unconstrained predicate is convex on every convex evaluation domain. -/
def truth (domain_convex : Convex ℝ domain) : ConstraintDerivation domain (fun _ => True) :=
  .convexSet (by simpa only [Set.ofPred_true, Set.inter_univ] using domain_convex)

/-- Conjoin a family indexed by a finite type. -/
def allOfFintype {ι : Type} [Fintype ι] {predicate : ι → X → Prop}
    (domain_convex : Convex ℝ domain)
    (derivations : ∀ i, ConstraintDerivation domain (predicate i)) :
    ConstraintDerivation domain (fun x => ∀ i, predicate i x) :=
  (ConstraintDerivation.all Finset.univ domain_convex (fun i _ => derivations i)).transport
    (fun _ => by simp only [Finset.mem_univ, forall_true_left])

/-- Membership in a convex set through an exact affine certificate. -/
def certifiedAffineMem {Y : Type} [AddCommGroup Y] [Module ℝ Y] {f : X → Y}
    (certificate : Affine.Certified f) (target : Set Y)
    (domain_convex : Convex ℝ domain) (target_convex : Convex ℝ target) :
    ConstraintDerivation domain (fun x => f x ∈ target) :=
  (ConstraintDerivation.affineMem certificate.map target domain_convex target_convex).transport
    (fun x => by rw [certificate.correct x])

end ConstraintDerivation

end Morew.DCP
