/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

public import Morew.Syntax

/-! Reformulation grammar with parser names in `Morew`. -/

public meta section

namespace Morew

/-- Syntax category for a reformulation step. -/
declare_syntax_cat reformulationStep

/-- Substitute an optimization variable using a map whose range contains every feasible source point. -/
syntax (name := substituteStep)
  "substitute " ident " := " term (" using " term)? : reformulationStep
/-- Select an explicit coordinate parameterization. -/
syntax (name := substituteViaStep)
  "substitute " ident " := " term " via " term : reformulationStep
/-- Append a named consequence of the complete current feasible predicate. -/
syntax (name := deriveStep)
  "derive " ident " : " term " using " term : reformulationStep
/-- Restrict feasibility using an explicit improvement to the restricted problem. -/
syntax (name := restrictStep)
  "restrict " ident " : " term " using " term : reformulationStep
/-- Change one current constraint label without changing its predicate. -/
syntax (name := renameConstraintStep)
  "rename " ident &" to " ident : reformulationStep
/-- Remove a row implied by retained constraints, using explicit evidence or bounded proof search. -/
syntax (name := removeStep)
  "remove " "at " ident (" using " term)? : reformulationStep
/-- Introduce a minimization epigraph variable with an optional constraint label. -/
syntax (name := epigraphStep)
  "epigraph " ident (" as " ident)? : reformulationStep
/-- Introduce a maximization hypograph variable with an optional constraint label. -/
syntax (name := hypographStep)
  "hypograph " ident (" as " ident)? : reformulationStep

/-- Select either a direct model-local definition reference or a typed term. -/
declare_syntax_cat boundOccurrence
/-- A named selector resolves a model-local definition. -/
syntax (name := namedBoundOccurrence) ident : boundOccurrence
/-- Parentheses distinguish expression matching from named selection. -/
syntax (name := expressionBoundOccurrence) "(" term ")" : boundOccurrence

/-- Introduce an upper bound `f(x) ≤ t` for a selected expression. -/
syntax (name := epigraphAtStep)
  "epigraph " ident " at " boundOccurrence (" in " ident)?
    (" as " ident)? (" using " term)? : reformulationStep
/-- Introduce a lower bound `t ≤ f(x)` for a selected expression. -/
syntax (name := hypographAtStep)
  "hypograph " ident " at " boundOccurrence (" in " ident)?
    (" as " ident)? (" using " term)? : reformulationStep

/-- Replace a constraint by an exact conic representation, optionally supplying its certificate. -/
syntax (name := conicAtStep)
  "conic " "at " ident (" using " term)? : reformulationStep

/-- Replace a constraint by an exact smooth representation, optionally supplying its certificate. -/
syntax (name := nlpAtStep)
  "nlp " "at " ident (" using " term)? : reformulationStep

/-- Certify the complete problem, optionally supplying its affine objective certificate,
and finish the reformulation script. -/
syntax (name := conicStep) "conic" (" using " term)? : reformulationStep

/-- Certify a quadratic objective and affine cone constraints, optionally supplying
the objective certificate, then finish the script. -/
syntax (name := quadConicStep) "qconic" (" using " term)? : reformulationStep

/-- Certify every objective and residual as a smooth NLP and finish the script. -/
syntax (name := nlpStep) "nlp" : reformulationStep

/-- A certificate for a complete named constraint in a terminal DCP step. -/
declare_syntax_cat dcpConstraintClause
/-- Select the current label and supply its complete DCP certificate. -/
syntax (name := dcpConstraintClauseStx) "at " ident " using " term : dcpConstraintClause

/-- Finish the reformulation with a DCP certificate. The resulting form preserves
the objective, feasible set, and optimization sense.

Automatic certification uses registered atoms and structural expression and
constraint rules. Bounded side-condition search uses local proofs, structural
signs, and scoped bounds. It also uses certified ranges from children checked
while certifying the current expression. Scoped bounds are specialized by
matching terms in the goal or connected comparisons, with their premises
discharged from local evidence. Linear arithmetic uses comparisons connected
to the goal. Comparison normalization exposes reducible aliases of scalar
arithmetic.
When search leaves an obligation, `using` supplies a `DCP.CertifiedMin`
or `DCP.CertifiedMax` for the whole objective, and `at label using` supplies a
`DCP.CertifiedConstraint` for the named constraint. Each supplied domain must
contain all feasible points. -/
syntax (name := dcpStep)
  withPosition("dcp" (" using " term)? (ppIndent(ppLine colGt dcpConstraintClause))*) :
  reformulationStep

/-- Declare a transformed problem together with its global-equivalence
certificate. -/
syntax (name := reformulationCmd)
  "reformulation" ident ":" ident ("certificate" ident)? ":=" "by" ppLine
    ppIndent(reformulationStep*) : command

/-- Reformulate an applied registered problem family. -/
syntax (name := appliedReformulationCmd)
  "reformulation" ident ":" "(" term ")" ("certificate" ident)? ":=" "by" ppLine
    ppIndent(reformulationStep*) : command

end Morew
