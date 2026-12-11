/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.DCP
import MorewTest.DCP.CheckSupport

/-! Curvature and domain regressions for finite products and extrema. -/

namespace MorewTest.DCP.VectorAggregates

open Lean Lean.Meta Qq Morew MorewTest.DCP.Check
open Morew.Elab.DCP (DomainContext)

run_elab do
  withLocalDeclDQ `n q(ℕ) fun (n : Q(ℕ)) => do
    let closed : DomainContext := {
      domain := q(Set.pi Set.univ (fun _ : Fin $n => Set.Ici (0 : ℝ)))
      convexity := q(convex_pi (𝕜 := ℝ) (s := (Set.univ : Set (Fin $n)))
        fun _ _ => convex_Ici (0 : ℝ)) }
    let strict : DomainContext := {
      domain := q(Set.pi Set.univ (fun _ : Fin $n => Set.Ioi (0 : ℝ)))
      convexity := q(convex_pi (𝕜 := ℝ) (s := (Set.univ : Set (Fin $n)))
        fun _ _ => convex_Ioi (0 : ℝ)) }
    let mean := q(fun x : Fin $n → ℝ => Fn.geoMean (fun i => Real.sqrt (x i)))
    let inverse := q(fun x : Fin $n → ℝ => Fn.invProd (fun i => Real.sqrt (x i)))
    let logMean := q(fun x : Fin $n → ℝ => Real.log (Fn.geoMean x))
    let config := some { maxExpansionDepth := 0 }
    check mean closed .concave true config
    check inverse strict .convex true config
    check logMean strict .concave true config
    check inverse closed .convex false config
    check logMean closed .concave false config
    let unguardedMean := q(fun x : Fin $n → ℝ => Fn.geoMean x)
    check unguardedMean (← univDomain unguardedMean) .concave false config

run_elab do
  assertDCPOn (← `(fun x : ℝ => Fn.geoMean ![0, Real.sqrt x]))
    (← `(Set.Ici (0 : ℝ))) (← `(convex_Ici (𝕜 := ℝ) (0 : ℝ))) .concave
  let logMean ← MorewTest.Affine.elaborate
    (← `(fun x : ℝ => Real.log (Fn.geoMean ![Real.sqrt x, x + 1])))
  let closed : DomainContext := {
    domain := q(Set.Ici (0 : ℝ))
    convexity := q(convex_Ici (𝕜 := ℝ) (0 : ℝ)) }
  check logMean closed .concave false (some { maxExpansionDepth := 0 })
  assertDCP (← `(fun x : Fin 0 → ℝ => Fn.geoMean x)) .concave
  assertDCP (← `(fun x : Fin 0 → ℝ => Fn.invProd x)) .convex

run_elab do
  withLocalDeclDQ `n q(ℕ) fun (n : Q(ℕ)) => do
    withLocalDeclDQ `s q(Finset (Fin $n)) fun (s : Q(Finset (Fin $n))) => do
      withLocalDeclDQ `hs q(Finset.Nonempty $s) fun (hs : Q(Finset.Nonempty $s)) => do
        let domain : DomainContext := {
          domain := q(Set.pi (↑$s : Set (Fin $n)) (fun _ => Set.Ioi (0 : ℝ)))
          convexity := q(convex_pi (𝕜 := ℝ) (s := (↑$s : Set (Fin $n)))
            fun _ _ => convex_Ioi (0 : ℝ)) }
        let maximum := q(fun x : Fin $n → ℝ => Finset.sup' $s $hs (fun i => -Real.log (x i)))
        let minimum := q(fun x : Fin $n → ℝ => Finset.inf' $s $hs (fun i => Real.sqrt (x i)))
        let config := some { maxExpansionDepth := 0 }
        check maximum domain .convex true config
        check minimum domain .concave true config
        check maximum domain .concave false config
        check maximum (← univDomain maximum) .convex false config

run_elab do
  assertDCP (← `(fun x : ℝ =>
    (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty ![x ^ 2, Real.exp x])) .convex
  assertDCP (← `(fun x : ℝ =>
    ({0} : Finset (Fin 2)).sup' (Finset.singleton_nonempty 0) ![x ^ 2, Real.sin x])) .convex
  assertDCP (← `(fun x : ℝ =>
    (({0} : Finset (Fin 2)).sup' (Finset.singleton_nonempty 0) ![x ^ 2, Real.sin x]) ^ 2)) .convex
  assertRejected (← `(fun x : ℝ =>
    (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty ![x ^ 2, Real.sin x])) .convex
  assertRejected (← `(fun x : ℝ =>
    (({0} : Finset (Fin 2)).sup' (Finset.singleton_nonempty 0) ![x ^ 2 - 1, 0]) ^ 2)) .convex
  assertDCP (← `(fun (s : Finset (Fin 3)) (hs : s.Nonempty)
    (_excluded : (1 : Fin 3) ∉ s) (x : ℝ) => s.sup' hs ![x ^ 2, Real.sin x, Real.exp x]))
    .convex 3
  assertDCPOn (← `(fun x : Fin 2 → ℝ =>
    ({0} : Finset (Fin 2)).inf' (Finset.singleton_nonempty 0) (fun i => Real.sqrt (x i))))
    (← `({x : Fin 2 → ℝ | 0 ≤ x 0}))
    (← `((convex_Ici (𝕜 := ℝ) (0 : ℝ)).affine_preimage
      (AffineMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ))) .concave

end MorewTest.DCP.VectorAggregates
