/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Composition

/-!
# DCP derivations

Expression derivations retain arithmetic, composition, and domain restriction as
inspectable data. Composition uses a proved atom on an explicit convex domain
and a proof that its arguments belong to that domain.

Constraint derivations retain expression and constraint premises. Their soundness
certifies convexity within the evaluation domain. Membership of original feasible
points in that domain remains a separate obligation of a problem representation.
-/

@[expose] public section

namespace Morew.DCP

universe u

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- An expression derivation indexed by its domain, curvature, and total function.
Atom argument spaces and finite index types live in `Type`; the decision space
may live in any universe. -/
inductive Derivation : Set X → Curvature → (X → ℝ) → Type (max u 1) where
  /-- Use a proved atom for the exact indexed function. -/
  | atom {domain : Set X} {curvature : Curvature} {f : X → ℝ}
      (atom : Atom domain curvature f) : Derivation domain curvature f
  /-- Transfer along equality of the total functions. -/
  | transport {domain : Set X} {curvature : Curvature} {f g : X → ℝ}
      (derivation : Derivation domain curvature f) (correct : ∀ x, f x = g x) :
      Derivation domain curvature g
  /-- A constant on a certified convex domain. -/
  | const {domain : Set X} (domain_convex : Convex ℝ domain) (c : ℝ) :
      Derivation domain .constant (fun _ => c)
  /-- An affine map restricted to a certified convex domain. -/
  | affine {domain : Set X} (domain_convex : Convex ℝ domain) (f : X →ᵃ[ℝ] ℝ) :
      Derivation domain .affine f
  /-- Forget stronger curvature information. -/
  | weaken {domain : Set X} {source target : Curvature} {f : X → ℝ}
      (derivation : Derivation domain source f) (weakening : source.WeakensTo target) :
      Derivation domain target f
  /-- Negation reverses convexity and concavity. -/
  | neg {domain : Set X} {curvature : Curvature} {f : X → ℝ}
      (derivation : Derivation domain curvature f) :
      Derivation domain curvature.neg (fun x => -f x)
  /-- Multiplication by a fixed nonnegative scalar preserves curvature. -/
  | smulNonneg {domain : Set X} {curvature : Curvature} {f : X → ℝ}
      (derivation : Derivation domain curvature f) (a : ℝ) (nonneg : 0 ≤ a) :
      Derivation domain curvature (fun x => a * f x)
  /-- Add expressions with the same certified curvature. -/
  | add {domain : Set X} {curvature : Curvature} {f g : X → ℝ}
      (left : Derivation domain curvature f) (right : Derivation domain curvature g) :
      Derivation domain curvature (fun x => f x + g x)
  /-- Sum a finite family; domain convexity also covers the empty family. -/
  | sum {domain : Set X} {curvature : Curvature} {ι : Type} {f : ι → X → ℝ}
      (s : Finset ι) (domain_convex : Convex ℝ domain)
      (terms : ∀ i ∈ s, Derivation domain curvature (f i)) :
      Derivation domain curvature (fun x => ∑ i ∈ s, f i x)
  /-- Take the supremum of a finite nonempty family of convex terms. -/
  | sup' {domain : Set X} {ι : Type} {f : ι → X → ℝ}
      (s : Finset ι) (hs : s.Nonempty) (domain_convex : Convex ℝ domain)
      (terms : ∀ i ∈ s, Derivation domain .convex (f i)) :
      Derivation domain .convex (fun x => s.sup' hs (fun i => f i x))
  /-- Take the infimum of a finite nonempty family of concave terms. -/
  | inf' {domain : Set X} {ι : Type} {f : ι → X → ℝ}
      (s : Finset ι) (hs : s.Nonempty) (domain_convex : Convex ℝ domain)
      (terms : ∀ i ∈ s, Derivation domain .concave (f i)) :
      Derivation domain .concave (fun x => s.inf' hs (fun i => f i x))
  /-- Restrict to a smaller certified convex domain, keeping the total function. -/
  | restrict {domain smaller : Set X} {curvature : Curvature} {f : X → ℝ}
      (derivation : Derivation domain curvature f) (subset : smaller ⊆ domain)
      (domain_convex : Convex ℝ smaller) : Derivation smaller curvature f
  /-- Precompose an atom with a scalar expression constant on the evaluation domain. -/
  | compConstantScalar {domain : Set X} {atomDomain : Set ℝ}
      {curvature : Curvature} {f : ℝ → ℝ} {g : X → ℝ}
      (atom : Atom atomDomain curvature f) (argument : Derivation domain .constant g)
      (range : Set.MapsTo g domain atomDomain) :
      Derivation domain .constant (fun x => f (g x))
  /-- Precompose an atom with coordinate expressions constant on the evaluation domain. -/
  | compConstantArgs {domain : Set X} {ι : Type} {atomDomain : Set (ι → ℝ)}
      {curvature : Curvature} {f : (ι → ℝ) → ℝ} {g : X → ι → ℝ}
      (atom : Atom atomDomain curvature f) (domain_convex : Convex ℝ domain)
      (arguments : ∀ i, Derivation domain .constant (fun x => g x i))
      (range : Set.MapsTo g domain atomDomain) :
      Derivation domain .constant (fun x => f (g x))
  /-- Precompose a constant atom with any function mapping into its certified domain. -/
  | compConstantOuter {domain : Set X} {Y : Type} [AddCommGroup Y] [Module ℝ Y]
      {atomDomain : Set Y} {f : Y → ℝ}
      (atom : Atom atomDomain .constant f) (argument : X → Y)
      (domain_convex : Convex ℝ domain) (range : Set.MapsTo argument domain atomDomain) :
      Derivation domain .constant (fun x => f (argument x))
  /-- Precompose an atom with an affine map into its certified domain. -/
  | compAffine {domain : Set X} {Y : Type} [AddCommGroup Y] [Module ℝ Y]
      {atomDomain : Set Y} {curvature : Curvature} {f : Y → ℝ}
      (atom : Atom atomDomain curvature f) (argument : X →ᵃ[ℝ] Y)
      (domain_convex : Convex ℝ domain) (range : Set.MapsTo argument domain atomDomain) :
      Derivation domain curvature (fun x => f (argument x))
  /-- Precompose an atom with a scalar expression affine on the evaluation domain. -/
  | compAffineScalar {domain : Set X} {atomDomain : Set ℝ}
      {curvature : Curvature} {f : ℝ → ℝ} {g : X → ℝ}
      (atom : Atom atomDomain curvature f) (argument : Derivation domain .affine g)
      (range : Set.MapsTo g domain atomDomain) :
      Derivation domain curvature (fun x => f (g x))
  /-- Precompose an atom with coordinate expressions affine on the evaluation domain. -/
  | compAffineArgs {domain : Set X} {ι : Type} {atomDomain : Set (ι → ℝ)}
      {curvature : Curvature} {f : (ι → ℝ) → ℝ} {g : X → ι → ℝ}
      (atom : Atom atomDomain curvature f) (domain_convex : Convex ℝ domain)
      (arguments : ∀ i, Derivation domain .affine (fun x => g x i))
      (range : Set.MapsTo g domain atomDomain) :
      Derivation domain curvature (fun x => f (g x))
  /-- A convex increasing atom applied to a convex expression. -/
  | compConvexMonotone {domain : Set X} {atomDomain : Set ℝ} {f : ℝ → ℝ} {g : X → ℝ}
      (atom : Atom atomDomain .convex f) (argument : Derivation domain .convex g)
      (range : Set.MapsTo g domain atomDomain) (monotone : MonotoneOn f atomDomain) :
      Derivation domain .convex (fun x => f (g x))
  /-- A convex decreasing atom applied to a concave expression. -/
  | compConvexAntitone {domain : Set X} {atomDomain : Set ℝ} {f : ℝ → ℝ} {g : X → ℝ}
      (atom : Atom atomDomain .convex f) (argument : Derivation domain .concave g)
      (range : Set.MapsTo g domain atomDomain) (antitone : AntitoneOn f atomDomain) :
      Derivation domain .convex (fun x => f (g x))
  /-- Precompose a convex atom with an affine first input and a concave second input
  when the atom is nonincreasing in its second input. -/
  | compConvexProdAntitone {domain : Set X} {Y : Type} [AddCommGroup Y] [Module ℝ Y]
      {atomDomain : Set (Y × ℝ)} {f : Y × ℝ → ℝ} {second : X → ℝ}
      (atom : Atom atomDomain .convex f) (first : X →ᵃ[ℝ] Y)
      (argument : Derivation domain .concave second)
      (range : Set.MapsTo (fun x => (first x, second x)) domain atomDomain)
      (antitone : AntitoneRightOn f atomDomain) :
      Derivation domain .convex (fun x => f (first x, second x))
  /-- A concave increasing atom applied to a concave expression. -/
  | compConcaveMonotone {domain : Set X} {atomDomain : Set ℝ} {f : ℝ → ℝ} {g : X → ℝ}
      (atom : Atom atomDomain .concave f) (argument : Derivation domain .concave g)
      (range : Set.MapsTo g domain atomDomain) (monotone : MonotoneOn f atomDomain) :
      Derivation domain .concave (fun x => f (g x))
  /-- A concave decreasing atom applied to a convex expression. -/
  | compConcaveAntitone {domain : Set X} {atomDomain : Set ℝ} {f : ℝ → ℝ} {g : X → ℝ}
      (atom : Atom atomDomain .concave f) (argument : Derivation domain .convex g)
      (range : Set.MapsTo g domain atomDomain) (antitone : AntitoneOn f atomDomain) :
      Derivation domain .concave (fun x => f (g x))
  /-- Convex multivariate composition with a proved direction for each argument. -/
  | compArgsConvex {domain : Set X} {ι : Type} {atomDomain : Set (ι → ℝ)}
      {f : (ι → ℝ) → ℝ} {g : X → ι → ℝ}
      (atom : Atom atomDomain .convex f) (directions : ι → Monotonicity)
      (domain_convex : Convex ℝ domain)
      (arguments : ∀ i, Derivation domain (directions i).convexInput (fun x => g x i))
      (range : Set.MapsTo g domain atomDomain) (monotone : MonotoneArgsOn directions atomDomain f) :
      Derivation domain .convex (fun x => f (g x))
  /-- Concave multivariate composition with a proved direction for each argument. -/
  | compArgsConcave {domain : Set X} {ι : Type} {atomDomain : Set (ι → ℝ)}
      {f : (ι → ℝ) → ℝ} {g : X → ι → ℝ}
      (atom : Atom atomDomain .concave f) (directions : ι → Monotonicity)
      (domain_convex : Convex ℝ domain)
      (arguments : ∀ i, Derivation domain (directions i).concaveInput (fun x => g x i))
      (range : Set.MapsTo g domain atomDomain) (monotone : MonotoneArgsOn directions atomDomain f) :
      Derivation domain .concave (fun x => f (g x))
  /-- Compose a convex atom increasing in coordinate magnitudes. -/
  | compAbsArgsConvex {domain : Set X} {ι : Type} {f : (ι → ℝ) → ℝ} {g : X → ι → ℝ}
      (atom : Atom Set.univ .convex f) (domain_convex : Convex ℝ domain)
      (arguments : ∀ i, Derivation domain .convex (fun x => |g x i|))
      (monotone : MonotoneAbsArgsOn f) :
      Derivation domain .convex (fun x => f (g x))

/-- Every expression derivation implies its semantic curvature statement. -/
theorem Derivation.sound {domain : Set X} {curvature : Curvature} {f : X → ℝ}
    (derivation : Derivation domain curvature f) : curvature.Holds domain f := by
  induction derivation with
  | atom atom => exact atom.sound
  | transport derivation correct ih => simpa only [funext correct] using ih
  | const domain_convex c => exact Curvature.Holds.const .constant domain_convex c
  | affine domain_convex f => exact Curvature.Holds.affineMap f domain_convex
  | weaken derivation weakening ih => exact ih.weaken weakening
  | neg derivation ih => exact ih.neg
  | smulNonneg derivation a nonneg ih => exact ih.smul_nonneg a nonneg
  | add left right ihLeft ihRight => exact ihLeft.add ihRight
  | sum s domain_convex terms ih => exact Curvature.Holds.sum _ s domain_convex ih
  | sup' s hs domain_convex terms ih => exact Curvature.Holds.sup' s hs domain_convex ih
  | inf' s hs domain_convex terms ih => exact Curvature.Holds.inf' s hs domain_convex ih
  | restrict derivation subset domain_convex ih => exact ih.restrict subset domain_convex
  | compConstantScalar atom argument range ih => exact ih.compConstantScalar
  | compConstantArgs atom domain_convex arguments range ih =>
    exact Curvature.Holds.compConstantArgs domain_convex ih
  | compConstantOuter atom argument domain_convex range =>
    exact atom.sound.compConstantOuter domain_convex range
  | compAffine atom argument domain_convex range =>
    exact atom.sound.compAffineMap argument domain_convex range
  | compAffineScalar atom argument range ih =>
    exact atom.sound.compAffine ih range
  | compAffineArgs atom domain_convex arguments range ih =>
    exact atom.sound.compAffineArgs domain_convex ih range
  | compConvexMonotone atom argument range monotone ih =>
    exact convexOn_comp_monotone ih atom.sound range monotone
  | compConvexAntitone atom argument range antitone ih =>
    exact convexOn_comp_antitone ih atom.sound range antitone
  | compConvexProdAntitone atom first argument range antitone ih =>
    exact convexOn_comp_prod_antitone first ih atom.sound range antitone
  | compConcaveMonotone atom argument range monotone ih =>
    exact concaveOn_comp_monotone ih atom.sound range monotone
  | compConcaveAntitone atom argument range antitone ih =>
    exact concaveOn_comp_antitone ih atom.sound range antitone
  | compArgsConvex atom directions domain_convex arguments range monotone ih =>
    exact convexOn_comp_args domain_convex atom.sound ih range monotone
  | compArgsConcave atom directions domain_convex arguments range monotone ih =>
    exact concaveOn_comp_args domain_convex atom.sound ih range monotone
  | compAbsArgsConvex atom domain_convex arguments monotone ih =>
    exact convexOn_comp_abs_args domain_convex atom.sound ih monotone

/-- A constraint derivation indexed by its domain and total predicate. -/
inductive ConstraintDerivation : (domain : Set X) → (X → Prop) → Type (max u 1) where
  /-- Use a proof that the constraint set within the domain is convex. -/
  | convexSet {domain : Set X} {predicate : X → Prop}
      (convex : Convex ℝ (domain ∩ {x | predicate x})) :
      ConstraintDerivation domain predicate
  /-- Transfer a derivation along pointwise equivalence of the total predicates. -/
  | transport {domain : Set X} {predicate other : X → Prop}
      (derivation : ConstraintDerivation domain predicate)
      (correct : ∀ x, predicate x ↔ other x) : ConstraintDerivation domain other
  /-- A convex expression is bounded above by a concave expression. -/
  | le {domain : Set X} {f g : X → ℝ}
      (left : Derivation domain .convex f) (right : Derivation domain .concave g) :
      ConstraintDerivation domain (fun x => f x ≤ g x)
  /-- A strict convex-concave inequality also defines a convex set. -/
  | lt {domain : Set X} {f g : X → ℝ}
      (left : Derivation domain .convex f) (right : Derivation domain .concave g) :
      ConstraintDerivation domain (fun x => f x < g x)
  /-- Equality of expressions affine on the evaluation domain. -/
  | eq {domain : Set X} {f g : X → ℝ}
      (left : Derivation domain .affine f) (right : Derivation domain .affine g) :
      ConstraintDerivation domain (fun x => f x = g x)
  /-- Conjoin two certified constraints on the same domain. -/
  | and {domain : Set X} {predicate other : X → Prop}
      (left : ConstraintDerivation domain predicate)
      (right : ConstraintDerivation domain other) :
      ConstraintDerivation domain (fun x => predicate x ∧ other x)
  /-- Conjoin a finite family, including the empty family on a convex domain. -/
  | all {domain : Set X} {ι : Type} {predicate : ι → X → Prop}
      (indices : Finset ι) (domain_convex : Convex ℝ domain)
      (derivations : ∀ i ∈ indices, ConstraintDerivation domain (predicate i)) :
      ConstraintDerivation domain (fun x => ∀ i ∈ indices, predicate i x)
  /-- An affine map takes values in a certified convex set. -/
  | affineMem {domain : Set X} {Y : Type} [AddCommGroup Y] [Module ℝ Y]
      (map : X →ᵃ[ℝ] Y) (target : Set Y)
      (domain_convex : Convex ℝ domain) (target_convex : Convex ℝ target) :
      ConstraintDerivation domain (fun x => map x ∈ target)
  /-- Restrict a derivation to a smaller convex evaluation domain. -/
  | restrict {domain smaller : Set X} {predicate : X → Prop}
      (derivation : ConstraintDerivation domain predicate)
      (subset : smaller ⊆ domain) (domain_convex : Convex ℝ smaller) :
      ConstraintDerivation smaller predicate

/-- A constraint derivation certifies convexity within its evaluation domain. -/
theorem ConstraintDerivation.sound {domain : Set X} {predicate : X → Prop}
    (derivation : ConstraintDerivation domain predicate) :
    Convex ℝ (domain ∩ {x | predicate x}) := by
  induction derivation with
  | convexSet convex => exact convex
  | transport derivation correct ih =>
    simpa only [funext (fun x => propext (correct x))] using ih
  | le left right =>
    simpa only [Set.inter_def, Set.mem_ofPred_eq, Pi.sub_apply, sub_nonpos] using
      (left.sound.sub right.sound).convex_le (0 : ℝ)
  | lt left right =>
    simpa only [Set.inter_def, Set.mem_ofPred_eq, Pi.sub_apply, sub_neg] using
      (left.sound.sub right.sound).convex_lt (0 : ℝ)
  | @eq domain f g left right =>
    have hle : Convex ℝ (domain ∩ {x | f x ≤ g x}) := by
      simpa only [Set.inter_def, Set.mem_ofPred_eq, Pi.sub_apply, sub_nonpos] using
        (left.sound.1.sub right.sound.2).convex_le (0 : ℝ)
    have hge : Convex ℝ (domain ∩ {x | g x ≤ f x}) := by
      simpa only [Set.inter_def, Set.mem_ofPred_eq, Pi.sub_apply, sub_nonpos] using
        (right.sound.1.sub left.sound.2).convex_le (0 : ℝ)
    intro x hx y hy a b ha hb hab
    have h₁ := hle ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ ha hb hab
    have h₂ := hge ⟨hx.1, hx.2.ge⟩ ⟨hy.1, hy.2.ge⟩ ha hb hab
    exact ⟨h₁.1, le_antisymm h₁.2 h₂.2⟩
  | and left right ihleft ihright =>
    intro x hx y hy a b ha hb hab
    have h₁ := ihleft ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ ha hb hab
    have h₂ := ihright ⟨hx.1, hx.2.2⟩ ⟨hy.1, hy.2.2⟩ ha hb hab
    exact ⟨h₁.1, h₁.2, h₂.2⟩
  | all indices domain_convex derivations ih =>
    intro x hx y hy a b ha hb hab
    refine ⟨domain_convex hx.1 hy.1 ha hb hab, ?_⟩
    intro i hi
    exact (ih i hi ⟨hx.1, hx.2 i hi⟩ ⟨hy.1, hy.2 i hi⟩ ha hb hab).2
  | affineMem map target domain_convex target_convex =>
    exact domain_convex.inter (target_convex.affine_preimage map)
  | restrict derivation subset domain_convex ih =>
    intro x hx y hy a b ha hb hab
    exact ⟨domain_convex hx.1 hy.1 ha hb hab,
      (ih ⟨subset hx.1, hx.2⟩ ⟨subset hy.1, hy.2⟩ ha hb hab).2⟩

end Morew.DCP
