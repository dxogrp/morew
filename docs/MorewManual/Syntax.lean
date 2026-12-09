module

public import VersoManual

public section

open Verso.Genre Manual

#doc (Manual) "Syntax" =>
%%%
tag := "syntax"
file := "syntax"
htmlSplit := .never
%%%

# Problem definition

A problem declaration gives its optimization variables, objective, and constraints.
The following schematic uses functions `r`, `f`, and `c` of the indicated data:

```
def p (a : Parameter) :=
  problem (x : Decision)
    let residual := r a x
    minimize f residual
    subject to
      bound : c a x
```

Arguments before `:=`, such as `a`, are fixed parameters. Binders after
`problem`, such as `x`, are optimization variables. Give each optimization variable an
explicit type; `(x y : ℝ)` declares two variables of the same type. Their types
may depend on parameters, including symbolic dimensions.

Use `minimize expression` or `maximize expression` to set the objective and its
direction. The indented `subject to` block lists named propositions that must
all hold. Omit the block for an unconstrained problem.

Constraint labels, such as `bound`, identify constraints in later reformulation
steps. A model-local `let name := expression` names an expression for use in
the objective, constraints, or subsequent definitions. It may include a type
annotation, as in `let name : ℝ := expression`.

# Printing

The standard `#print p` command displays the type and Lean definition of `p`.
The `Problem` structure contains the fields `objective` and `feasible`.

The additional `#printp p` command displays a registered problem's variables,
objective, and constraints. For a problem family, it retains its parameters
symbolically. The same command prints the result of a reformulation.

# Reformulation

A reformulation script applies commands in order to a source problem and
preserves global equivalence:

```
reformulation q : p := by
  epigraph t
```

This declares `q` and `q.equiv`, a certificate of global equivalence with
`p`. Parentheses select an applied problem family:

```
reformulation q : (p a) certificate pq := by
  epigraph t
```

The optional `certificate pq` gives the equivalence certificate the additional
name `pq`. Parameters used from the surrounding Lean context become parameters
of the resulting declarations.

We list the reformulation commands in the following sections.
The descriptions here are abstract, while the concrete usage examples can be
found in {ref "examples"}[Examples].

## Epigraphs and hypographs

:::table +header
*
  * Command
  * Effect
*
  * `epigraph t`
  * Replace minimization objective $`f(x)` by $`t` and add $`f(x)\leq t`.
*
  * `hypograph t`
  * Replace maximization objective $`f(x)` by $`t` and add $`t\leq f(x)`.
*
  * `epigraph t at expr`
  * Replace selected expression $`f(x)` by $`t` and add $`f(x)\leq t`.
*
  * `hypograph t at expr`
  * Replace selected expression $`f(x)` by $`t` and add $`t\leq f(x)`.
:::

The selectors and optional clauses are:

- `at name` selects a direct reference to a model-local `let` expression.
- `at (term)` selects an explicit subexpression. Exactly one match is required.
- `in label` selects within that constraint; otherwise selection is within the objective.
- `as label` names the added bound.
- `using proof` supplies the evidence needed for the selected replacement.

The clauses occur in that order:

```
epigraph t at (expression) in constraint as bound using proof
```

Both whole-objective commands also accept `as label`.

## Substitution

`substitute x := expression` replaces the coordinate `x` by a parameterization
covering its feasible values. The expression uses a new variable and may depend
on the other optimization variables.

Use `via rule` to select a coordinate parameterization explicitly, or
`using proof` to supply a `FeasibleSurjection` for the complete current problem:

```
substitute x := expression via rule
substitute x := expression using proof
```

Without either clause, Morew selects a registered rule automatically.

## Constraints

:::table +header
*
  * Command
  * Effect
*
  * `derive label : condition using proof`
  * Add a condition implied by current feasibility.
*
  * `rename old to new`
  * Change a constraint's label.
*
  * `remove at label`
  * Remove a duplicate constraint or a supported tautology.
*
  * `remove at label using proof`
  * Remove a constraint implied by the remaining constraints.
*
  * `restrict label : condition using proof`
  * Add a condition and prove that every feasible point has a representative satisfying it with an objective at least as good.
:::

## Conic, quadratic conic, and smooth NLP forms

`conic at label` and `nlp at label` replace one constraint by an equivalent
representation, which may introduce auxiliary variables and several constraints.
Append `using rule` to select a representation explicitly.

The following commands convert the remaining constraints, certify the resulting
problem, and end the script:

:::table +header
*
  * Command
  * Form
*
  * `conic`
  * Affine objective and affine cone constraints.
*
  * `qconic`
  * Quadratic objective and affine cone constraints.
*
  * `nlp`
  * Twice continuously differentiable objective and scalar residuals on an open domain containing the feasible set.
:::

These terminal commands generate the representations described under
{ref "certificates"}[Certificates]. They are optional: every reformulation `q`
generates an equivalence certificate `q.equiv`.

`conic` requires an affine objective. For a nonlinear objective, first apply
`epigraph t` for minimization or `hypograph t` for maximization.

`qconic` preserves a compatible quadratic objective in the form $`Q(x)+a(x)`,
where $`Q` is a homogeneous quadratic form and $`a` is affine.
It proves that $`Q` is nonnegative for minimization or nonpositive for maximization
on the entire decision space, using parameter hypotheses.
For example, for an affine vector `v`, it automatically recognizes `Fn.quadForm v Q`
and `v ⬝ᵥ (Q *ᵥ v)` using a fixed matrix and a hypothesis `Q.PosSemidef`.
`qconic` uses the same constraint conversions as `conic`. To select a rule,
use `conic at label using rule` before the final `qconic` command.

To apply further transformations, start a new reformulation with the certified
problem as its source. For a quadratic conic problem, for instance, use `epigraph t`
followed by `conic` for minimization, or `hypograph t` followed by `conic` for
maximization, when the resulting bound has a supported conic representation.

## Disciplined convex programming

With `Morew.Reformulation.DCP` or `Morew.Reformulation` imported, use `dcp` to
certify the current problem under the rules of disciplined convex programming.
It certifies convexity of a minimization objective or concavity of a
maximization objective, and convexity of the feasible set. The form records a
convex evaluation domain that contains the feasible set. The command preserves
the current variables, objective, and constraints.

Supply manual certificates for the objective or selected constraints as needed.
Each clause belongs to the same terminal `dcp` command.

```
reformulation convexModel : original := by
  dcp using objectiveCert
    at bound using boundCert
    at budget using budgetCert
```

`objectiveCert` has type `DCP.CertifiedMin` or `DCP.CertifiedMax` for the
current objective. A `DCP.CertifiedConstraint` must match the complete predicate
of its current label, including any conjunction or finite family. Each label
can appear once. The checker intersects the manual and inferred domains and proves
that the intersection contains every feasible point.
Invalid manual evidence causes the command to fail.

`dcp` ends the script. Use the certified model as the source of a new
reformulation to continue, as in the
{ref "examples-getting-started"}[getting-started examples].

# Certificates
%%%
tag := "certificates"
%%%

## Generated declarations

:::table +header
*
  * Declaration
  * Meaning
*
  * `q.equiv`
  * The global equivalence between the source and `q`.
*
  * `q.conicForm`, `q.quadConicForm`, `q.nlpForm`, or `q.dcpForm`
  * A conic, quadratic conic, smooth NLP, or DCP representation of `q`, with its proof.
*
  * The form's `.represents` field
  * Equality of the represented problem with `q`, including its objective and feasibility conditions.
*
  * `q.isConic`, `q.isQuadConic`, `q.isSmoothNLP`, or `q.isDCP`
  * A proof that the problem has the corresponding form.
:::

For problem families, apply the generated declaration to the parameters first,
as in `(q.conicForm A b).represents`.
The target data also records whether the objective is minimized or maximized.

## Global equivalence

For minimization problems $`p` and $`q` with feasible sets $`X_p` and $`X_q`
and real-valued objectives $`f_p` and $`f_q`, a `GlobalEquiv p q` contains maps
$`F:X_p\to X_q` and $`G:X_q\to X_p` satisfying

$$`f_q(F(x))\leq f_p(x)\quad(x\in X_p),\qquad
f_p(G(y))\leq f_q(y)\quad(y\in X_q).`

The problems have the same optimal value, and these maps transfer optimal
solutions in either direction.
Maximization uses the reversed objective order, represented in Lean by `OrderDual`.

Given `e : GlobalEquiv p q` and a proof `hy` that a feasible point of `q`
is optimal, `e.map_isGlobalOptimum_backward hy` proves optimality of its image in
`p`.

See the [core API](api/Morew/Core.html).

## Chaining reformulations

A reformulation can use another reformulation as its source. The following
schematic chains two reformulations and composes their certificates with `.trans`:

```
reformulation q : p := by
  ...

reformulation r : q := by
  ...

example : GlobalEquiv p r :=
  q.equiv.trans r.equiv
```
