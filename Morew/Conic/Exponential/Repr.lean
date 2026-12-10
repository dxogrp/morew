/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Conic.Exponential
public import Morew.Rewrite.Sum

import Morew.Rewrite.Curvature

/-!
# Exact exponential-cone representations

The scalar `Fn` functions and their native forms have separate representations.
Input types include the domain hypotheses. Finite entropy and KL sums allow
dimension zero; log-sum-exp requires a positive dimension.
-/

@[expose] public section

namespace Morew.Conic.Exponential

/-- The global exponential epigraph. -/
def expEpigraph : EpigraphRepr Real.exp where
  Auxiliary := Unit
  target a t _ := (a, 1, t) ∈ EXP
  source_iff_exists a t := by simpa only [exists_const] using exp_le_iff a t

/-- The logarithmic hypograph on positive inputs. -/
def logHypograph :
    HypographRepr (fun a : {a : ℝ // 0 < a} => Real.log a.1) where
  Auxiliary := Unit
  target a t _ := (t, 1, a.1) ∈ EXP
  source_iff_exists a t := by simpa only [exists_const] using le_log_iff a.1 t a.2

/-- The epigraph of `Fn.logSumExp` in positive dimension. -/
def logSumExpEpigraph {n : Nat} (hn : 0 < n) :
    EpigraphRepr (fun v : Fin n → ℝ => Fn.logSumExp v) where
  Auxiliary := Fin n → ℝ
  target v t u := (∀ i, (v i - t, 1, u i) ∈ EXP) ∧ (∑ i, u i) ≤ 1
  source_iff_exists v t := logSumExp_le_iff v t hn

/-- The log-sum-exp epigraph for `Real.log (∑ i, Real.exp (v i))`. -/
def logSumExpNativeEpigraph {n : Nat} (hn : 0 < n) :
    EpigraphRepr (fun v : Fin n → ℝ => Real.log (∑ i, Real.exp (v i))) :=
  logSumExpEpigraph hn

/-- For `0 < n`, log-sum-exp is convex on the space of real vectors of length `n`.
The exponential cone constraints and auxiliary sum bound define a convex set
that projects onto the epigraph. -/
theorem convexOn_logSumExp {n : Nat} (hn : 0 < n) :
    ConvexOn ℝ Set.univ (Fn.logSumExp (n := n)) := by
  let Lifted := ((Fin n → ℝ) × ℝ) × (Fin n → ℝ)
  refine Rewrite.convexOn_of_lifted_epigraph
    (lifted := {p : Lifted | (logSumExpEpigraph hn).target p.1.1 p.1.2 p.2}) ?_ ?_
  · intro v t
    change (v ∈ Set.univ ∧ Fn.logSumExp v ≤ t) ↔
      ∃ u, (logSumExpEpigraph hn).target v t u
    simpa only [Set.mem_univ, true_and] using (logSumExpEpigraph hn).source_iff_exists v t
  · let input : Lifted →ᵃ[ℝ] (Fin n → ℝ) := AffineMap.fst.comp AffineMap.fst
    let bound : Lifted →ᵃ[ℝ] ℝ := AffineMap.snd.comp AffineMap.fst
    let auxiliary : Lifted →ᵃ[ℝ] (Fin n → ℝ) := AffineMap.snd
    let row (i : Fin n) : Lifted →ᵃ[ℝ] (ℝ × ℝ × ℝ) :=
      ((AffineMap.proj i).comp input - bound).prod
        ((AffineMap.const ℝ Lifted 1).prod ((AffineMap.proj i).comp auxiliary))
    let auxiliarySum : Lifted →ₗ[ℝ] ℝ :=
      ∑ i : Fin n, (LinearMap.proj i).comp (LinearMap.snd ℝ _ _)
    have sumAuxiliary (p : Lifted) : auxiliarySum p = ∑ i, p.2 i := by
      dsimp only [auxiliarySum]
      rw [LinearMap.sum_apply]
      rfl
    change Convex ℝ {p : Lifted | (∀ i, row i p ∈ EXP) ∧ (∑ i, p.2 i) ≤ 1}
    rw [Set.ofPred_and, ← Set.iInter_ofPred]
    refine (convex_iInter fun i => ?_).inter ?_
    · exact Cone.exponential.carrier.convex.affine_preimage (row i)
    · simpa only [sumAuxiliary] using convex_halfSpace_le auxiliarySum.isLinear (1 : ℝ)

/-- The epigraph of `Fn.softplus` using two auxiliary variables. -/
def softplusEpigraph : EpigraphRepr Fn.softplus where
  Auxiliary := Fin 2 → ℝ
  target a t u := (∀ i : Fin 2, (![0, a] i - t, 1, u i) ∈ EXP) ∧ (∑ i, u i) ≤ 1
  source_iff_exists a t := softplus_le_iff a t

/-- The softplus epigraph for `Real.log (1 + Real.exp a)`. -/
def softplusNativeEpigraph :
    EpigraphRepr (fun a : ℝ => Real.log (1 + Real.exp a)) :=
  softplusEpigraph

/-- The epigraph of `Fn.relEntr` for `a ≥ 0` and `b > 0`. -/
def relEntrEpigraph :
    EpigraphRepr (fun p : {a : ℝ // 0 ≤ a} × {b : ℝ // 0 < b} =>
      Fn.relEntr p.1.1 p.2.1) where
  Auxiliary := Unit
  target p t _ := (-t, p.1.1, p.2.1) ∈ EXP
  source_iff_exists p t := by
    simpa only [exists_const] using relEntr_le_iff p.1.1 p.2.1 t p.1.2 p.2.2

/-- The relative-entropy epigraph for `a * Real.log (a / b)`. -/
def relEntrNativeEpigraph :
    EpigraphRepr (fun p : {a : ℝ // 0 ≤ a} × {b : ℝ // 0 < b} =>
      p.1.1 * Real.log (p.1.1 / p.2.1)) :=
  relEntrEpigraph

/-- The entropy hypograph on nonnegative inputs. -/
def negMulLogHypograph :
    HypographRepr (fun a : {a : ℝ // 0 ≤ a} => Real.negMulLog a.1) where
  Auxiliary := Unit
  target a t _ := (t, a.1, 1) ∈ EXP
  source_iff_exists a t := by
    simpa only [exists_const] using le_negMulLog_iff a.1 t a.2

/-- The entropy atom's hypograph on nonnegative inputs. -/
def entrHypograph :
    HypographRepr (fun a : {a : ℝ // 0 ≤ a} => Fn.entr a.1) :=
  negMulLogHypograph

/-- The KL-divergence epigraph for a nonnegative first and positive second argument. -/
def klDivEpigraph :
    EpigraphRepr (fun p : {a : ℝ // 0 ≤ a} × {b : ℝ // 0 < b} =>
      Fn.klDiv p.1.1 p.2.1) where
  Auxiliary := Unit
  target p t _ := (p.2.1 - p.1.1 - t, p.1.1, p.2.1) ∈ EXP
  source_iff_exists p t := by
    simpa only [exists_const] using klDiv_le_iff p.1.1 p.2.1 t p.1.2 p.2.2

/-- The finite entropy sum hypograph on coordinatewise nonnegative inputs. -/
noncomputable def sumEntrHypograph {n : Nat} :
    HypographRepr (fun x : {x : Fin n → ℝ // ∀ i, 0 ≤ x i} =>
      ∑ i, Fn.entr (x.1 i)) :=
  HypographRepr.sumOfIff (fun i x s => (s, x.1 i, 1) ∈ EXP)
    (fun i x s => le_entr_iff (x.1 i) s (x.2 i))

/-- The finite KL sum epigraph against a fixed positive vector. -/
noncomputable def sumKlDivEpigraph {n : Nat} (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) :
    EpigraphRepr (fun x : {x : Fin n → ℝ // ∀ i, 0 ≤ x i} =>
      ∑ i, Fn.klDiv (x.1 i) (q i)) :=
  EpigraphRepr.sumOfIff (fun i x s => (q i - x.1 i - s, x.1 i, q i) ∈ EXP)
    (fun i x s => klDiv_le_iff (x.1 i) (q i) s (x.2 i) (hq i))

end Morew.Conic.Exponential
