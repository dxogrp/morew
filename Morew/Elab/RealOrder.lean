/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.State
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Qq

/-! Canonical real order for generated proof obligations. -/

public meta section

namespace Morew.Elab.RealOrder

open Lean Lean.Meta Qq

/-- Construct a non-strict inequality using canonical real order. -/
def le (left right : Q(ℝ)) : Q(Prop) := q($left ≤ $right)

/-- Construct a strict inequality using canonical real order. -/
def lt (left right : Q(ℝ)) : Q(Prop) := q($left < $right)

/-- Construct monotonicity on a real set using canonical real order. -/
def monotoneOn (function : Q(ℝ → ℝ)) (domain : Q(Set ℝ)) : Q(Prop) :=
  q(MonotoneOn $function $domain)

/-- Construct antitonicity on a real set using canonical real order. -/
def antitoneOn (function : Q(ℝ → ℝ)) (domain : Q(Set ℝ)) : Q(Prop) :=
  q(AntitoneOn $function $domain)

/-- Construct convexity of a set using canonical order on the real scalars. -/
def convex (domain : Expr) : MetaM Q(Prop) :=
  mkAppOptM ``Convex #[some q(ℝ), none, none,
    some q(inferInstance : PartialOrder ℝ), none, none, some domain]

/-- Use canonical real order while constructing a proof, substituting the temporary
instances into the returned expression. -/
def withInstances (action : MetaM Expr) : MetaM Expr :=
  State.withInstances `_realOrder
    [q(inferInstance : LE ℝ), q(inferInstance : LT ℝ),
      q(inferInstance : Preorder ℝ), q(inferInstance : PartialOrder ℝ),
      q(inferInstance : LinearOrder ℝ)] action

end Morew.Elab.RealOrder
