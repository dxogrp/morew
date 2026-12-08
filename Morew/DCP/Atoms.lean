/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Composition
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Elementary DCP atoms

Each atom retains the original total real function and records curvature,
monotonicity, and output ranges on its stated evaluation domain.
-/

@[expose] public section

namespace Morew.DCP.Atoms

noncomputable section

/-- A dot product with a fixed left vector is affine. -/
def dotProductConstLeft {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Atom Set.univ .affine (fun x : ι → ℝ => dotProduct c x) where
  sound := Curvature.Holds.affineMap (dotProductBilin ℝ ℝ c).toAffineMap convex_univ

/-- A dot product with a fixed right vector is affine. -/
def dotProductConstRight {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Atom Set.univ .affine (fun x : ι → ℝ => dotProduct x c) where
  sound := Curvature.Holds.affineMap ((dotProductBilin ℝ ℝ).flip c).toAffineMap convex_univ

/-- Each coordinate of multiplication by a fixed matrix is affine. -/
def mulVecCoord {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    Atom Set.univ .affine (fun x : n → ℝ => Matrix.mulVec A x i) where
  sound := (dotProductConstLeft (A i)).sound

/-- Each coordinate of a row vector multiplied by a fixed matrix is affine. -/
def vecMulCoord {m n : Type*} [Fintype m] (A : Matrix m n ℝ) (i : n) :
    Atom Set.univ .affine (fun x : m → ℝ => Matrix.vecMul x A i) where
  sound := (dotProductConstRight (fun j => A j i)).sound

/-- Absolute value is convex on the real line and has nonnegative outputs. -/
def abs : Atom Set.univ .convex (fun x : ℝ => |x|) where
  sound := by
    change ConvexOn ℝ Set.univ (fun x : ℝ => max x (-x))
    exact (convexOn_id convex_univ).sup (concaveOn_id convex_univ).neg
  ranges := [{ target := Set.Ici 0, sound := fun x _ => abs_nonneg x }]

/-- Absolute value is increasing on the nonnegative half-line. -/
def absNonneg : Atom (Set.Ici 0) .convex (fun x : ℝ => |x|) where
  sound := abs.sound.subset (fun _ _ => Set.mem_univ _) (convex_Ici 0)
  monotonicity := .increasing (by
    intro x hx y hy hxy
    simpa only [abs_of_nonneg hx, abs_of_nonneg hy] using hxy)
  ranges := [{ target := Set.Ici 0, sound := fun x _ => abs_nonneg x }]

/-- Absolute value is decreasing on the nonpositive half-line. -/
def absNonpos : Atom (Set.Iic 0) .convex (fun x : ℝ => |x|) where
  sound := abs.sound.subset (fun _ _ => Set.mem_univ _) (convex_Iic 0)
  monotonicity := .decreasing (by
    intro x hx y hy hxy
    simpa only [abs_of_nonpos hx, abs_of_nonpos hy] using neg_le_neg hxy)
  ranges := [{ target := Set.Ici 0, sound := fun x _ => abs_nonneg x }]

/-- The positive part is convex, increasing, and nonnegative. -/
def posPart : Atom Set.univ .convex (fun x : ℝ => x⁺) where
  sound := by
    change ConvexOn ℝ Set.univ (fun x : ℝ => max x 0)
    exact (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  monotonicity := .increasing (by
    intro x _ y _ hxy
    exact max_le_max hxy le_rfl)
  ranges := [{ target := Set.Ici 0, sound := fun x _ => posPart_nonneg x }]

/-- The binary maximum is convex and increasing in both arguments. -/
def maximum : Atom Set.univ .convex (fun x : Fin 2 → ℝ => max (x 0) (x 1)) where
  sound := by
    have coordinate (i : Fin 2) : ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ => x i) :=
      (convexOn_id (𝕜 := ℝ) convex_univ).comp_affineMap
        (AffineMap.proj i : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ)
    exact (coordinate 0).sup (coordinate 1)
  monotonicity := .args (fun _ => .increasing) (by
    intro x _ y _ hxy
    exact max_le_max (hxy 0) (hxy 1))

/-- The binary minimum is concave and increasing in both arguments. -/
def minimum : Atom Set.univ .concave (fun x : Fin 2 → ℝ => min (x 0) (x 1)) where
  sound := by
    have coordinate (i : Fin 2) : ConcaveOn ℝ Set.univ (fun x : Fin 2 → ℝ => x i) :=
      (concaveOn_id (𝕜 := ℝ) convex_univ).comp_affineMap
        (AffineMap.proj i : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ)
    exact (coordinate 0).inf (coordinate 1)
  monotonicity := .args (fun _ => .increasing) (by
    intro x _ y _ hxy
    exact min_le_min (hxy 0) (hxy 1))

/-- Squaring is convex on the real line and has nonnegative outputs. -/
def square : Atom Set.univ .convex (fun x : ℝ => x ^ (2 : Nat)) where
  sound := even_two.convexOn_pow
  ranges := [{ target := Set.Ici 0, sound := fun x _ => sq_nonneg x }]

/-- Squaring is increasing on the nonnegative half-line. -/
def squareNonneg : Atom (Set.Ici 0) .convex (fun x : ℝ => x ^ (2 : Nat)) where
  sound := convexOn_pow 2
  monotonicity := .increasing (fun _ hx _ _ hxy => pow_le_pow_left₀ hx hxy 2)
  ranges := [{ target := Set.Ici 0, sound := fun x _ => sq_nonneg x }]

/-- Squaring is decreasing on the nonpositive half-line. -/
def squareNonpos : Atom (Set.Iic 0) .convex (fun x : ℝ => x ^ (2 : Nat)) where
  sound := (show ConvexOn ℝ Set.univ (fun x : ℝ => x ^ (2 : Nat)) from square.sound).subset
    (fun _ _ => Set.mem_univ _) (convex_Iic 0)
  monotonicity := .decreasing (fun _ _ _ hy hxy => even_two.pow_le_pow_of_nonpos hy hxy)
  ranges := [{ target := Set.Ici 0, sound := fun x _ => sq_nonneg x }]

/-- The exponential is convex, increasing, and strictly positive. -/
def exp : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  monotonicity := .increasing (Real.exp_monotone.monotoneOn Set.univ)
  ranges := [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]

/-- The logarithm is concave and increasing on the positive half-line. -/
def log : Atom (Set.Ioi 0) .concave Real.log where
  sound := strictConcaveOn_log_Ioi.concaveOn
  monotonicity := .increasing Real.strictMonoOn_log.monotoneOn

/-- The square root is concave and increasing on the nonnegative half-line. -/
def sqrt : Atom (Set.Ici 0) .concave Real.sqrt where
  sound := Real.strictConcaveOn_sqrt.concaveOn
  monotonicity := .increasing (Real.sqrt_monotone.monotoneOn (Set.Ici 0))
  ranges := [{ target := Set.Ici 0, sound := fun x _ => Real.sqrt_nonneg x }]

end

end Morew.DCP.Atoms
