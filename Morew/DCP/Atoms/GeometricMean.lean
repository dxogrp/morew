/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Composition
public import Morew.Fn.Power

import Morew.Conic.Power.GeometricMean
import Morew.Rewrite.Curvature

/-! DCP certificates for finite geometric means and inverse products. -/

@[expose] public section

namespace Morew.DCP.Atoms

noncomputable section

private abbrev Coordinates (n : Nat) := Fin n → ℝ
private abbrev GraphPoint (n : Nat) := (Coordinates n × ℝ) × Coordinates n

private def graphInput (n : Nat) : GraphPoint n →ₗ[ℝ] Coordinates n :=
  (LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _)

private def graphBound (n : Nat) : GraphPoint n →ₗ[ℝ] ℝ :=
  (LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)

private def graphAuxiliary (n : Nat) : GraphPoint n →ₗ[ℝ] Coordinates n := LinearMap.snd ℝ _ _

private def prefixConstraints {n : Nat} (hn : 0 < n) (p : GraphPoint n) : Prop :=
  p.2 ⟨0, hn⟩ = p.1.1 ⟨0, hn⟩ ∧
    ∀ j : Fin (n - 1),
      (p.2 ⟨j.val, by omega⟩, p.1.1 ⟨j.val + 1, by omega⟩, p.2 ⟨j.val + 1, by omega⟩) ∈
        Conic.Cone.powerSet (((j.val : ℝ) + 1) / ((j.val : ℝ) + 2))

private theorem convex_prefixConstraints {n : Nat} (hn : 0 < n) :
    Convex ℝ {p : GraphPoint n | prefixConstraints hn p} := by
  let first : GraphPoint n →ₗ[ℝ] ℝ :=
    (LinearMap.proj ⟨0, hn⟩).comp (graphAuxiliary n - graphInput n)
  have hFirst : Convex ℝ {p : GraphPoint n | p.2 ⟨0, hn⟩ = p.1.1 ⟨0, hn⟩} := by
    convert (convex_singleton (𝕜 := ℝ) (0 : ℝ)).linear_preimage first using 1
    ext p
    exact sub_eq_zero.symm
  have hSteps : Convex ℝ {p : GraphPoint n | ∀ j : Fin (n - 1),
      (p.2 ⟨j.val, by omega⟩, p.1.1 ⟨j.val + 1, by omega⟩, p.2 ⟨j.val + 1, by omega⟩) ∈
        Conic.Cone.powerSet (((j.val : ℝ) + 1) / ((j.val : ℝ) + 2))} := by
    rw [Set.ofPred_forall]
    refine convex_iInter fun j => ?_
    let former := (LinearMap.proj ⟨j.val, by omega⟩).comp (graphAuxiliary n)
    let input := (LinearMap.proj ⟨j.val + 1, by omega⟩).comp (graphInput n)
    let latter := (LinearMap.proj ⟨j.val + 1, by omega⟩).comp (graphAuxiliary n)
    exact (Conic.Cone.convex_powerSet _ (Conic.Power.prefixExponent_range j.val)).linear_preimage
        (former.prod (input.prod latter))
  exact hFirst.inter hSteps

private theorem concaveOn_geoMean {n : Nat} :
    ConcaveOn ℝ (Set.pi Set.univ (fun _ : Fin n => Set.Ici (0 : ℝ))) Fn.geoMean := by
  let domain : Set (Coordinates n) := Set.pi Set.univ (fun _ => Set.Ici 0)
  have hDomain : Convex ℝ domain := convex_pi fun _ _ => convex_Ici 0
  by_cases hn : 0 < n
  · let last : Fin n := ⟨n - 1, by omega⟩
    let final : GraphPoint n →ₗ[ℝ] ℝ := (LinearMap.proj last).comp (graphAuxiliary n)
    refine Rewrite.concaveOn_of_lifted_hypograph (domain := domain)
      (lifted := {p : GraphPoint n | p.1.1 ∈ domain ∧ prefixConstraints hn p ∧
        0 ≤ p.2 last ∧ p.1.2 ≤ p.2 last}) ?_ ?_
    · intro x t
      change (_ ∧ _) ↔ ∃ u : Coordinates n,
        x ∈ domain ∧ prefixConstraints hn ((x, t), u) ∧ 0 ≤ u last ∧ t ≤ u last
      by_cases hx : x ∈ domain
      · simpa only [hx, true_and, prefixConstraints, and_assoc, last] using
          Conic.Power.le_geoMean_iff x t hn (fun i => hx i (Set.mem_univ i))
      · simp only [hx, false_and, exists_false]
    · have hBound : Convex ℝ {p : GraphPoint n | p.1.2 ≤ p.2 last} := by
        convert (convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage (final - graphBound n) using 1
        ext p
        exact sub_nonneg.symm
      exact (hDomain.linear_preimage (graphInput n)).inter ((convex_prefixConstraints hn).inter
        (((convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage final).inter hBound))
  · have hz : n = 0 := by omega
    subst n
    exact (concaveOn_const (1 : ℝ) hDomain).congr fun x _ => (Fn.geoMean_empty x).symm

private theorem convexOn_invProd {n : Nat} :
    ConvexOn ℝ (Set.pi Set.univ (fun _ : Fin n => Set.Ioi (0 : ℝ))) Fn.invProd := by
  let domain : Set (Coordinates n) := Set.pi Set.univ (fun _ => Set.Ioi 0)
  have hDomain : Convex ℝ domain := convex_pi fun _ _ => convex_Ioi 0
  by_cases hn : 0 < n
  · let last : Fin n := ⟨n - 1, by omega⟩
    let cone := Conic.Cone.powerSet (1 / ((n : ℝ) + 1))
    let coneMap : GraphPoint n →ᵃ[ℝ] (ℝ × ℝ × ℝ) :=
      (graphBound n).toAffineMap.prod
        (((LinearMap.proj last).comp (graphAuxiliary n)).toAffineMap.prod
          (AffineMap.const ℝ _ (1 : ℝ)))
    refine Rewrite.convexOn_of_lifted_epigraph (domain := domain)
      (lifted := {p : GraphPoint n | p.1.1 ∈ domain ∧ prefixConstraints hn p ∧
        (p.1.2, p.2 last, 1) ∈ cone}) ?_ ?_
    · intro x t
      change (_ ∧ _) ↔ ∃ u : Coordinates n,
        x ∈ domain ∧ prefixConstraints hn ((x, t), u) ∧ (t, u last, 1) ∈ cone
      by_cases hx : x ∈ domain
      · simpa only [hx, true_and, prefixConstraints, and_assoc, last, cone] using
          Conic.Power.invProd_le_iff x t hn (fun i => hx i (Set.mem_univ i))
      · simp only [hx, false_and, exists_false]
    · have hCone : Convex ℝ cone := Conic.Cone.convex_powerSet _
        (Conic.Power.invProdExponent_range n hn)
      exact (hDomain.linear_preimage (graphInput n)).inter
        ((convex_prefixConstraints hn).inter (hCone.affine_preimage coneMap))
  · have hz : n = 0 := by omega
    subst n
    exact (convexOn_const (1 : ℝ) hDomain).congr fun x _ => (Fn.invProd_empty x).symm

/-- The geometric mean is concave, increasing, and nonnegative on nonnegative vectors. -/
def geoMean {n : Nat} :
    Atom (Set.pi Set.univ (fun _ : Fin n => Set.Ici 0)) .concave Fn.geoMean where
  sound := by exact concaveOn_geoMean
  monotonicity := .args (fun _ => .increasing) (by
    intro x hx y _ hxy
    have nonneg : ∀ i, 0 ≤ x i := fun i => hx i (Set.mem_univ i)
    change (∏ i, x i) ^ (1 / (n : ℝ)) ≤ (∏ i, y i) ^ (1 / (n : ℝ))
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => nonneg i)
      (Finset.prod_le_prod₀ (fun i _ => nonneg i) (fun i _ => hxy i)) (by positivity))
  ranges := [{ target := Set.Ici 0, sound := fun x hx =>
    Fn.geoMean_nonneg x (fun i => hx i (Set.mem_univ i)) }]

/-- The inverse product is convex, decreasing, and positive on positive vectors. -/
def invProd {n : Nat} :
    Atom (Set.pi Set.univ (fun _ : Fin n => Set.Ioi 0)) .convex Fn.invProd where
  sound := by exact convexOn_invProd
  monotonicity := .args (fun _ => .decreasing) (by
    intro x _ y hy hxy
    have positive : ∀ i, 0 < y i := fun i => hy i (Set.mem_univ i)
    change (∏ i, x i)⁻¹ ≤ (∏ i, y i)⁻¹
    exact inv_anti₀ (Finset.prod_pos fun i _ => positive i)
      (Finset.prod_le_prod₀ (fun i _ => (positive i).le) (fun i _ => hxy i)))
  ranges := [{ target := Set.Ioi 0, sound := fun x hx =>
    Fn.invProd_pos x (fun i => hx i (Set.mem_univ i)) }]

end

end Morew.DCP.Atoms
