/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.DCP.Basic
public import Morew.DCP.Atom
public import Morew.DCP.Atoms
public import Morew.DCP.Composition
public import Morew.DCP.Curvature
public import Morew.DCP.Derivation
public import Morew.DCP.Matrix
public import Morew.DCP.Rules
public import Morew.Rewrite.Curvature

/-!
# Disciplined convex-program certificates

Proved atoms, arithmetic, and composition supply inspectable derivations on
convex evaluation domains. Constraint rules certify convexity relative to those
domains. Manual certificates and problem forms retain the original objective
and constraints, with proofs of feasible-set and objective convexity.
-/
