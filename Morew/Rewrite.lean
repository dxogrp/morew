/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Rewrite.Basic
public import Morew.Rewrite.Curvature
public import Morew.Rewrite.Sum
public import Morew.Rewrite.Polyhedral
public import Morew.Rewrite.Euclidean

/-!
# Exact constraint rewrite representations

Constraint, graph, epigraph, and hypograph representation records, with finite-sum
composition, polyhedral rules, and Euclidean-norm rules shared by reformulation commands.
An epigraph or hypograph represented as the projection of a convex set
certifies convexity or concavity on the stated domain.
-/
