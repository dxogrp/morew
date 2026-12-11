/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Atom

/-!
# DCP composition on explicit domains

Composition uses a convex domain for the outer function and a proof that the
inner function maps into that domain. No convexity assumption on the inner
function's image is needed. Mixed coordinate directions use a joint comparison
on the outer domain; coordinatewise monotonicity supplies this comparison on
product domains.
-/

@[expose] public section

namespace Morew.DCP

universe u v

/-- The monotonicity required of one argument of an outer function. -/
inductive Monotonicity where
  /-- Increasing an argument cannot decrease the function. -/
  | increasing
  /-- Increasing an argument cannot increase the function. -/
  | decreasing
  /-- No monotonicity is required; the argument must be affine. -/
  | unspecified
  deriving Inhabited, BEq, Repr

/-- Compare two argument values in the direction required by the outer function. -/
def Monotonicity.ArgumentOrder (monotonicity : Monotonicity) (a b : ℝ) : Prop :=
  match monotonicity with
  | .increasing => a ≤ b
  | .decreasing => b ≤ a
  | .unspecified => a = b

/-- The scalar monotonicity statement on an explicit argument domain. -/
def Monotonicity.Holds (monotonicity : Monotonicity) (domain : Set ℝ)
    (f : ℝ → ℝ) : Prop :=
  match monotonicity with
  | .increasing => MonotoneOn f domain
  | .decreasing => AntitoneOn f domain
  | .unspecified => True

/-- Scalar monotonicity respects the corresponding argument comparison. -/
theorem Monotonicity.Holds.le {monotonicity : Monotonicity} {domain : Set ℝ}
    {f : ℝ → ℝ} (h : monotonicity.Holds domain f) {a b : ℝ}
    (ha : a ∈ domain) (hb : b ∈ domain)
    (hab : monotonicity.ArgumentOrder a b) : f a ≤ f b := by
  cases monotonicity with
  | increasing => exact h ha hb hab
  | decreasing => exact h hb ha hab
  | unspecified => exact (congrArg f hab).le

/-- The inner curvature sufficient for a convex outer function. -/
def Monotonicity.convexInput : Monotonicity → Curvature
  | .increasing => .convex
  | .decreasing => .concave
  | .unspecified => .affine

/-- The inner curvature sufficient for a concave outer function. -/
def Monotonicity.concaveInput : Monotonicity → Curvature
  | .increasing => .concave
  | .decreasing => .convex
  | .unspecified => .affine

/-- Joint monotonicity with possibly different directions for the arguments.
Unspecified coordinates are held fixed in the comparison. -/
def MonotoneArgsOn {ι : Type v} (monotonicity : ι → Monotonicity)
    (domain : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ domain → ∀ ⦃y⦄, y ∈ domain →
    (∀ i, (monotonicity i).ArgumentOrder (x i) (y i)) → f x ≤ f y

/-- Monotonicity with respect to the absolute values of the coordinates. -/
def MonotoneAbsArgsOn {ι : Type v} (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ (Set.univ : Set (ι → ℝ)) → ∀ ⦃y⦄, y ∈ (Set.univ : Set (ι → ℝ)) →
    (∀ i, |x i| ≤ |y i|) → f x ≤ f y

/-- Scalar increasing monotonicity as atom evidence. -/
def MonotonicityEvidence.increasing {domain : Set ℝ} {f : ℝ → ℝ}
    (monotone : MonotoneOn f domain) : MonotonicityEvidence domain f where
  relation := (· ≤ ·)
  sound := monotone

/-- Scalar decreasing monotonicity as atom evidence. -/
def MonotonicityEvidence.decreasing {domain : Set ℝ} {f : ℝ → ℝ}
    (antitone : AntitoneOn f domain) : MonotonicityEvidence domain f where
  relation := fun x y => y ≤ x
  sound := fun _ hx _ hy h => antitone hy hx h

/-- Mixed argument directions as atom evidence. -/
def MonotonicityEvidence.args {ι : Type v} {domain : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} (directions : ι → Monotonicity)
    (monotone : MonotoneArgsOn directions domain f) : MonotonicityEvidence domain f where
  relation := fun x y => ∀ i, (directions i).ArgumentOrder (x i) (y i)
  sound := monotone

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- Composing any scalar function with a constant expression gives a constant expression. -/
theorem Curvature.Holds.compConstantScalar {domain : Set X}
    {inner : X → ℝ} {outer : ℝ → ℝ} (hinner : Curvature.constant.Holds domain inner) :
    Curvature.constant.Holds domain (fun x => outer (inner x)) := by
  obtain ⟨hdomain, c, hc⟩ := hinner
  exact ⟨hdomain, outer c, fun _ hx => congrArg outer (hc hx)⟩

/-- A family of constant coordinates remains constant under any outer function. -/
theorem Curvature.Holds.compConstantArgs {ι : Type v} {domain : Set X}
    {inner : X → ι → ℝ} {outer : (ι → ℝ) → ℝ} (hdomain : Convex ℝ domain)
    (hinner : ∀ i, Curvature.constant.Holds domain (fun x => inner x i)) :
    Curvature.constant.Holds domain (fun x => outer (inner x)) := by
  let c : ι → ℝ := fun i => Classical.choose (hinner i).2
  refine ⟨hdomain, outer c, ?_⟩
  intro x hx
  exact congrArg outer (funext fun i => Classical.choose_spec (hinner i).2 hx)

/-- A constant outer function remains constant under any argument mapping into its domain. -/
theorem Curvature.Holds.compConstantOuter {Y : Type v} [AddCommGroup Y] [Module ℝ Y]
    {domain : Set X} {atomDomain : Set Y} {inner : X → Y} {outer : Y → ℝ}
    (houter : Curvature.constant.Holds atomDomain outer) (hdomain : Convex ℝ domain)
    (range : Set.MapsTo inner domain atomDomain) :
    Curvature.constant.Holds domain (fun x => outer (inner x)) := by
  obtain ⟨_, c, hc⟩ := houter
  exact ⟨hdomain, c, fun _ hx => hc (range hx)⟩

private theorem comp_preserving_combinations {Y : Type v} [AddCommGroup Y] [Module ℝ Y]
    {domain : Set X} {atomDomain : Set Y} {inner : X → Y} {outer : Y → ℝ}
    {curvature : Curvature} (houter : curvature.Holds atomDomain outer)
    (hdomain : Convex ℝ domain) (range : Set.MapsTo inner domain atomDomain)
    (combination : ∀ ⦃x⦄, x ∈ domain → ∀ ⦃y⦄, y ∈ domain →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        inner (a • x + b • y) = a • inner x + b • inner y) :
    curvature.Holds domain (fun x => outer (inner x)) := by
  cases curvature with
  | constant => exact houter.compConstantOuter hdomain range
  | affine =>
      constructor
      · refine ⟨hdomain, ?_⟩
        intro x hx y hy a b ha hb hab
        dsimp only
        rw [combination hx hy ha hb hab]
        exact houter.1.2 (range hx) (range hy) ha hb hab
      · refine ⟨hdomain, ?_⟩
        intro x hx y hy a b ha hb hab
        dsimp only
        rw [combination hx hy ha hb hab]
        exact houter.2.2 (range hx) (range hy) ha hb hab
  | convex | concave =>
      refine ⟨hdomain, ?_⟩
      intro x hx y hy a b ha hb hab
      dsimp only
      rw [combination hx hy ha hb hab]
      exact houter.2 (range hx) (range hy) ha hb hab

/-- Precomposition by a scalar function affine on the evaluation domain preserves curvature. -/
theorem Curvature.Holds.compAffine {domain : Set X} {atomDomain : Set ℝ}
    {inner : X → ℝ} {outer : ℝ → ℝ} {curvature : Curvature}
    (houter : curvature.Holds atomDomain outer) (hinner : Curvature.affine.Holds domain inner)
    (range : Set.MapsTo inner domain atomDomain) :
    curvature.Holds domain (fun x => outer (inner x)) :=
  comp_preserving_combinations houter hinner.domainConvex range
    (fun _ hx _ hy _ _ ha hb hab =>
      le_antisymm (hinner.1.2 hx hy ha hb hab) (hinner.2.2 hx hy ha hb hab))

/-- Precomposition by coordinate functions affine on the evaluation domain preserves curvature. -/
theorem Curvature.Holds.compAffineArgs {ι : Type v} {domain : Set X}
    {atomDomain : Set (ι → ℝ)} {inner : X → ι → ℝ} {outer : (ι → ℝ) → ℝ}
    {curvature : Curvature} (houter : curvature.Holds atomDomain outer)
    (hdomain : Convex ℝ domain)
    (hinner : ∀ i, Curvature.affine.Holds domain (fun x => inner x i))
    (range : Set.MapsTo inner domain atomDomain) :
    curvature.Holds domain (fun x => outer (inner x)) :=
  comp_preserving_combinations houter hdomain range
    (fun _ hx _ hy _ _ ha hb hab => funext fun i =>
      le_antisymm ((hinner i).1.2 hx hy ha hb hab) ((hinner i).2.2 hx hy ha hb hab))

/-- Increasing convex composition over an explicit outer domain. -/
theorem convexOn_comp_monotone {domain : Set X} {atomDomain : Set ℝ}
    {inner : X → ℝ} {outer : ℝ → ℝ}
    (hinner : ConvexOn ℝ domain inner) (houter : ConvexOn ℝ atomDomain outer)
    (range : Set.MapsTo inner domain atomDomain) (monotone : MonotoneOn outer atomDomain) :
    ConvexOn ℝ domain (fun x => outer (inner x)) := by
  refine ⟨hinner.1, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (monotone (range (hinner.1 hx hy ha hb hab))
    (houter.1 (range hx) (range hy) ha hb hab) (hinner.2 hx hy ha hb hab)).trans
      (houter.2 (range hx) (range hy) ha hb hab)

/-- Decreasing convex composition over an explicit outer domain. -/
theorem convexOn_comp_antitone {domain : Set X} {atomDomain : Set ℝ}
    {inner : X → ℝ} {outer : ℝ → ℝ}
    (hinner : ConcaveOn ℝ domain inner) (houter : ConvexOn ℝ atomDomain outer)
    (range : Set.MapsTo inner domain atomDomain) (antitone : AntitoneOn outer atomDomain) :
    ConvexOn ℝ domain (fun x => outer (inner x)) := by
  refine ⟨hinner.1, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (antitone (houter.1 (range hx) (range hy) ha hb hab)
    (range (hinner.1 hx hy ha hb hab)) (hinner.2 hx hy ha hb hab)).trans
      (houter.2 (range hx) (range hy) ha hb hab)

/-- A function on a product is nonincreasing in its second argument for each fixed first input. -/
def AntitoneRightOn {Y : Type v} (f : Y × ℝ → ℝ) (domain : Set (Y × ℝ)) : Prop :=
  ∀ ⦃x⦄, x ∈ domain → ∀ ⦃y⦄, y ∈ domain → x.1 = y.1 ∧ y.2 ≤ x.2 → f x ≤ f y

/-- A jointly convex function nonincreasing in its second argument composes with
an affine first argument and a concave second argument. -/
theorem convexOn_comp_prod_antitone {Y : Type v} [AddCommGroup Y] [Module ℝ Y]
    {domain : Set X} {atomDomain : Set (Y × ℝ)} {outer : Y × ℝ → ℝ}
    (first : X →ᵃ[ℝ] Y) {second : X → ℝ} (hsecond : ConcaveOn ℝ domain second)
    (houter : ConvexOn ℝ atomDomain outer)
    (range : Set.MapsTo (fun x => (first x, second x)) domain atomDomain)
    (antitone : AntitoneRightOn outer atomDomain) :
    ConvexOn ℝ domain (fun x => outer (first x, second x)) := by
  refine ⟨hsecond.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := range (hsecond.1 hx hy ha hb hab)
  have hcombination := houter.1 (range hx) (range hy) ha hb hab
  exact (antitone hxy hcombination
    ⟨Convex.combo_affine_apply hab, hsecond.2 hx hy ha hb hab⟩).trans
      (houter.2 (range hx) (range hy) ha hb hab)

/-- Increasing concave composition over an explicit outer domain. -/
theorem concaveOn_comp_monotone {domain : Set X} {atomDomain : Set ℝ}
    {inner : X → ℝ} {outer : ℝ → ℝ}
    (hinner : ConcaveOn ℝ domain inner) (houter : ConcaveOn ℝ atomDomain outer)
    (range : Set.MapsTo inner domain atomDomain) (monotone : MonotoneOn outer atomDomain) :
    ConcaveOn ℝ domain (fun x => outer (inner x)) := by
  refine ⟨hinner.1, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (houter.2 (range hx) (range hy) ha hb hab).trans
    (monotone (houter.1 (range hx) (range hy) ha hb hab)
      (range (hinner.1 hx hy ha hb hab)) (hinner.2 hx hy ha hb hab))

/-- Decreasing concave composition over an explicit outer domain. -/
theorem concaveOn_comp_antitone {domain : Set X} {atomDomain : Set ℝ}
    {inner : X → ℝ} {outer : ℝ → ℝ}
    (hinner : ConvexOn ℝ domain inner) (houter : ConcaveOn ℝ atomDomain outer)
    (range : Set.MapsTo inner domain atomDomain) (antitone : AntitoneOn outer atomDomain) :
    ConcaveOn ℝ domain (fun x => outer (inner x)) := by
  refine ⟨hinner.1, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (houter.2 (range hx) (range hy) ha hb hab).trans
    (antitone (range (hinner.1 hx hy ha hb hab))
      (houter.1 (range hx) (range hy) ha hb hab) (hinner.2 hx hy ha hb hab))

/-- The Jensen comparison for one argument of a convex composition. -/
theorem Monotonicity.convexInput_order {monotonicity : Monotonicity}
    {domain : Set X} {f : X → ℝ} (hf : monotonicity.convexInput.Holds domain f)
    {x y : X} (hx : x ∈ domain) (hy : y ∈ domain) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    monotonicity.ArgumentOrder (f (a • x + b • y)) (a • f x + b • f y) := by
  cases monotonicity with
  | increasing => exact hf.2 hx hy ha hb hab
  | decreasing => exact hf.2 hx hy ha hb hab
  | unspecified => exact le_antisymm (hf.1.2 hx hy ha hb hab) (hf.2.2 hx hy ha hb hab)

/-- The Jensen comparison for one argument of a concave composition. -/
theorem Monotonicity.concaveInput_order {monotonicity : Monotonicity}
    {domain : Set X} {f : X → ℝ} (hf : monotonicity.concaveInput.Holds domain f)
    {x y : X} (hx : x ∈ domain) (hy : y ∈ domain) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    monotonicity.ArgumentOrder (a • f x + b • f y) (f (a • x + b • y)) := by
  cases monotonicity with
  | increasing => exact hf.2 hx hy ha hb hab
  | decreasing => exact hf.2 hx hy ha hb hab
  | unspecified => exact le_antisymm (hf.2.2 hx hy ha hb hab) (hf.1.2 hx hy ha hb hab)

/-- Convex composition with mixed argument curvatures on an explicit atom domain. -/
theorem convexOn_comp_args {ι : Type v} {domain : Set X}
    {atomDomain : Set (ι → ℝ)} {inner : X → ι → ℝ} {outer : (ι → ℝ) → ℝ}
    {monotonicity : ι → Monotonicity} (hdomain : Convex ℝ domain)
    (houter : ConvexOn ℝ atomDomain outer)
    (hinner : ∀ i, (monotonicity i).convexInput.Holds domain (fun x => inner x i))
    (range : Set.MapsTo inner domain atomDomain)
    (monotone : MonotoneArgsOn monotonicity atomDomain outer) :
    ConvexOn ℝ domain (fun x => outer (inner x)) := by
  refine ⟨hdomain, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (monotone (range (hdomain hx hy ha hb hab))
    (houter.1 (range hx) (range hy) ha hb hab)
    (fun i => Monotonicity.convexInput_order (hinner i) hx hy ha hb hab)).trans
      (houter.2 (range hx) (range hy) ha hb hab)

/-- An outer function increasing in coordinate magnitudes composes with
arguments whose absolute values are convex. -/
theorem convexOn_comp_abs_args {ι : Type v} {domain : Set X}
    {inner : X → ι → ℝ} {outer : (ι → ℝ) → ℝ} (hdomain : Convex ℝ domain)
    (houter : ConvexOn ℝ Set.univ outer)
    (hinner : ∀ i, ConvexOn ℝ domain (fun x => |inner x i|))
    (monotone : MonotoneAbsArgsOn outer) :
    ConvexOn ℝ domain (fun x => outer (inner x)) := by
  let magnitude (x : X) (i : ι) := |inner x i|
  have compare (u v : ι → ℝ) (h : ∀ i, |u i| ≤ |v i|) : outer u ≤ outer v :=
    monotone (Set.mem_univ u) (Set.mem_univ v) h
  have exactValue (x : X) : outer (magnitude x) = outer (inner x) := by
    apply le_antisymm
    · apply compare
      intro i
      simp [magnitude]
    · apply compare
      intro i
      simp [magnitude]
  refine ⟨hdomain, ?_⟩
  intro x hx y hy a b ha hb hab
  have comparison (i : ι) :
      |inner (a • x + b • y) i| ≤ |(a • magnitude x + b • magnitude y) i| := by
    have nonnegative : 0 ≤ a • |inner x i| + b • |inner y i| :=
      add_nonneg (smul_nonneg ha (abs_nonneg _)) (smul_nonneg hb (abs_nonneg _))
    simpa only [Pi.add_apply, Pi.smul_apply, magnitude, abs_of_nonneg nonnegative] using
      (hinner i).2 hx hy ha hb hab
  calc
    outer (inner (a • x + b • y)) ≤ outer (a • magnitude x + b • magnitude y) :=
      compare _ _ comparison
    _ ≤ a • outer (magnitude x) + b • outer (magnitude y) :=
      houter.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ = a • outer (inner x) + b • outer (inner y) := by rw [exactValue, exactValue]

/-- Concave composition with mixed argument curvatures on an explicit atom domain. -/
theorem concaveOn_comp_args {ι : Type v} {domain : Set X}
    {atomDomain : Set (ι → ℝ)} {inner : X → ι → ℝ} {outer : (ι → ℝ) → ℝ}
    {monotonicity : ι → Monotonicity} (hdomain : Convex ℝ domain)
    (houter : ConcaveOn ℝ atomDomain outer)
    (hinner : ∀ i, (monotonicity i).concaveInput.Holds domain (fun x => inner x i))
    (range : Set.MapsTo inner domain atomDomain)
    (monotone : MonotoneArgsOn monotonicity atomDomain outer) :
    ConcaveOn ℝ domain (fun x => outer (inner x)) := by
  refine ⟨hdomain, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (houter.2 (range hx) (range hy) ha hb hab).trans
    (monotone (houter.1 (range hx) (range hy) ha hb hab)
      (range (hdomain hx hy ha hb hab))
      (fun i => Monotonicity.concaveInput_order (hinner i) hx hy ha hb hab))

/-- On a finite product domain, monotonicity of each coordinate slice gives the
joint comparison needed by mixed-curvature composition. -/
theorem MonotoneArgsOn.of_pi {ι : Type v} [Fintype ι] [DecidableEq ι]
    {monotonicity : ι → Monotonicity} {domains : ι → Set ℝ}
    {outer : (ι → ℝ) → ℝ}
    (slices : ∀ i, ∀ x ∈ Set.pi Set.univ domains,
      (monotonicity i).Holds (domains i) (fun a => outer (Function.update x i a))) :
    MonotoneArgsOn monotonicity (Set.pi Set.univ domains) outer := by
  classical
  intro x hx y hy hxy
  let replace (s : Finset ι) : ι → ℝ := fun i => if i ∈ s then y i else x i
  have hreplace (s : Finset ι) : replace s ∈ Set.pi Set.univ domains := by
    intro i _
    by_cases hi : i ∈ s
    · simpa only [replace, ite_eq_left hi] using hy i (Set.mem_univ i)
    · simpa only [replace, ite_eq_right hi] using hx i (Set.mem_univ i)
  have hle (s : Finset ι) : outer x ≤ outer (replace s) := by
    induction s using Finset.induction_on with
    | empty => simp only [replace, Finset.notMem_empty, ↓reduceIte, le_refl]
    | @insert i s hi ih =>
      have heq : replace (insert i s) = Function.update (replace s) i (y i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp only [replace, Finset.mem_insert_self, ↓reduceIte, Function.update_self]
        · simp only [replace, Finset.mem_insert, hj, false_or, Function.update_of_ne hj]
      have horder : (monotonicity i).ArgumentOrder (replace s i) (y i) := by
        simpa only [replace, ite_eq_right hi] using hxy i
      have h := (slices i (replace s) (hreplace s)).le
        (hreplace s i (Set.mem_univ i)) (hy i (Set.mem_univ i)) horder
      have hstep : outer (replace s) ≤ outer (replace (insert i s)) := by
        simpa only [Function.update_eq_self, ← heq] using h
      exact ih.trans hstep
  simpa only [replace, Finset.mem_univ, ↓reduceIte] using hle Finset.univ

end Morew.DCP
