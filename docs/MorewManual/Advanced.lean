module

public import VersoManual

public section

open Verso.Genre Manual

#doc (Manual) "Advanced" =>
%%%
tag := "advanced"
file := "advanced"
htmlSplit := .never
%%%

Define custom rules and substitutions, supply certificates, and configure
verification limits.

# Custom rules
%%%
tag := "custom-rules"
%%%

## Conic and NLP representations

A conic or NLP rule proves $`P(x)\iff\exists u,\ Q(x,u)`, with source constraint
$`P`, replacement $`Q`, and auxiliary values $`u`. Use `def` to define a
[representation](api/Morew/Rewrite/Basic.html) for the source condition.

:::table +header
*
  * Representation
  * Source condition
*
  * `GraphRepr f`
  * $`y=f(x)`
*
  * `EpigraphRepr f`
  * $`f(x)\leq t`
*
  * `HypographRepr f`
  * $`t\leq f(x)`
*
  * `ConstraintRepr P`
  * $`P(x)`
:::

Set `Auxiliary` to the type of $`u` and `target` to the replacement condition.
Prove the equivalence in `source_iff_exists`. If no auxiliary variable is
needed, use `Unit` for `Auxiliary`. For $`P(x)\iff Q(x)`, `ConstraintRepr.ofIff`
constructs the representation directly.

Express an input domain with a subtype, such as `{x : ℝ // 0 < x}`.
The remaining constraints supply the domain proof required to apply the rule.

Register a definition with `@[morew_conic]`, `@[morew_nlp]`, or both.
The corresponding commands select registered rules, infer their parameters
from the selected constraint, and certify the replacement.
The `qconic` command uses the same constraint rules as `conic`.

Use `conic at label using rule` or `nlp at label using rule` to select a rule
explicitly. The rule may be unregistered.

## DCP atoms
%%%
tag := "dcp-atoms"
%%%

A [`DCP.Atom domain curvature f`](api/Morew/DCP/Atom.html#Morew.DCP.Atom) certifies the curvature of `f` on `domain`.
Supply the proof in `sound` and register the atom with `@[morew_dcp]`.

The arguments must lie in the atom's domain. For a convex atom $`f`, the
composition $`f\circ g` is convex if $`g` is affine, if $`g` is convex and
$`f` is nondecreasing, or if $`g` is concave and $`f` is nonincreasing.
For a concave atom, interchange convex and concave. For several arguments,
apply the rule to each coordinate.

The optional field `monotonicity` records scalar or coordinatewise monotonicity.
The optional field `ranges` records proved output bounds that can establish
domain conditions in subsequent compositions.

In the {ref "Morew--Examples--Advanced--Custom-rules--A-custom-DCP-atom"}[exponential example],
$`e^{x^2}` is convex because $`x^2` is convex and the exponential is convex and
nondecreasing on $`\mathbf{R}`.

# Custom substitutions
%%%
tag := "custom-substitutions"
%%%

A `CoordinateParameterization f` describes a change of one coordinate,
possibly depending on retained coordinates. Supply `range`, the source values
covered by the map; `preimage`, a choice of new coordinate for each value in
that range; and `rightInverse`, a proof that applying the map recovers the
source coordinate. Applying the rule also requires proof that current source
feasibility implies membership in `range`. Registering a definition with
`@[morew_substitute]` makes it available for automatic selection.

The clause `via rule` of the `substitute` command selects a coordinate
parameterization explicitly. The clause `using proof` instead supplies a
`FeasibleSurjection` certificate for the complete current rewriting step.
`CoordinateParameterization.toFeasibleSurjection` allows constructing this
certificate from a parameterization, decompositions of the source and target
decision spaces into retained and selected coordinates, and a range-coverage proof.

# Manual certificates
%%%
tag := "manual-certificates"
%%%

## Affine and quadratic objectives
%%%
tag := "objective-certificates"
%%%

For `conic` and `qconic`, an objective certificate gives an exact affine or
quadratic representation of the current objective $`f`. Supply it when
automatic recognition cannot establish this representation.

:::table +header
*
  * Command and direction
  * Certificate type
*
  * `conic using cert`, either direction
  * `Affine.Certified f`
*
  * `qconic using cert`, minimization
  * `QuadConic.CertifiedMin f`
*
  * `qconic using cert`, maximization
  * `QuadConic.CertifiedMax f`
:::

For `Affine.Certified f`, supply `map`, an affine map, and `correct`, a proof
that $`\mathrm{map}(x)=f(x)` for every $`x`.

For a quadratic certificate, supply `quadratic`, a homogeneous quadratic form
$`Q`; `affine`, an affine function $`a` including the constant term; and
`correct`, a proof that $`Q(x)+a(x)=f(x)` for every $`x`.
Also supply `curvature`, a proof that $`Q(x)\geq 0` for minimization or
$`Q(x)\leq 0` for maximization throughout the decision space. Parameter
hypotheses may be used to establish this sign condition. Zero quadratic
parts are allowed.

The [affine API](api/Morew/Affine.html) and
[quadratic API](api/Morew/QuadConic/Objective.html) list the definitions.

## DCP certificates
%%%
tag := "dcp-certificates"
%%%

Supply a DCP certificate when automatic verification cannot establish a domain
condition, the required curvature of the objective, or convexity of a constraint
set. Let `p` be the current problem, `f` its objective, and `P` the predicate
of the constraint named `label`.

:::table +header
*
  * Clause and direction
  * Certificate type
*
  * `(domain := cert)`
  * `DCP.CertifiedDomain p.feasible`
*
  * `using cert`, minimization
  * `DCP.CertifiedMin f`
*
  * `using cert`, maximization
  * `DCP.CertifiedMax f`
*
  * `at label using cert`
  * `DCP.CertifiedConstraint P`
:::

Each certificate specifies a `domain` and a proof `domain_convex` of its convexity.

For a domain certificate, supply `feasible_mem_domain`, a proof that every
feasible point belongs to the domain. The checker intersects this domain with
the inferred domain to obtain the common evaluation domain. It adds no
constraints. See the {ref "Morew--Examples--Advanced--Objective-certificates--A-certified-evaluation-domain"}[logarithm example].

For objective and constraint certificates, supply `derivation`, a
`DCP.Derivation` or `DCP.ConstraintDerivation`, respectively. The domain of
each certificate must contain the common evaluation domain.

The [DCP API](api/Morew/DCP/Basic.html) lists the certificate definitions.

# Options
%%%
tag := "options"
%%%

The `morew.affine`, `morew.quadConic`, and `morew.smooth` options control expansion
of eligible transparent helpers during affine, quadratic, and smoothness
certification, respectively. Each uses the following limits per source expression:

:::table +header
*
  * Option suffix
  * Default
  * Meaning
*
  * `maxExpansionDepth`
  * `32`
  * Maximum number of nested helper expansions.
*
  * `maxExpansionSteps`
  * `1024`
  * Maximum number of helper unfoldings.
*
  * `maxExpansionNodes`
  * `100000`
  * Maximum cumulative expression size, including repeated arguments and intermediate expressions.
:::

Place `set_option morew.affine.maxExpansionDepth 64 in` immediately before a
reformulation to change the affine expansion depth. Use
`morew.quadConic.maxExpansionDepth` for quadratic certification and
`morew.smooth.maxExpansionDepth` for smoothness certification.
The other options have the same scope. Setting any limit to zero disables
helper expansion while retaining direct recognition of supported expressions.

`morew.dcp.maxWork` limits the total work for expression analysis, rule
selection, and domain proofs in one `dcp` command. The default is `16384`.
