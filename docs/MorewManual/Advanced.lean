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

Define custom rules, supply objective certificates, and configure the expansion
of helper functions.

# Custom rules
%%%
tag := "custom-rules"
%%%

A custom rule proves $`P(x)\iff\exists u,\ Q(x,u)`, with source constraint
$`P`, replacement $`Q`, and auxiliary values $`u`. Define it with `def`
using one of these representations:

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

## Required fields

Supply `Auxiliary`, the type of auxiliary values; `target`, the replacement
condition; and `source_iff_exists`, a proof of this equivalence. Use `Unit`
when the replacement needs no auxiliary variable.

For equivalent conditions $`P(x)\iff Q(x)`, `ConstraintRepr.ofIff`
constructs a representation directly.

## Registration and selection

Register a definition with `@[morew_conic]`, `@[morew_nlp]`, or both.
The corresponding commands select registered rules, infer their parameters
from the selected constraint, and certify the replacement.
The `qconic` command uses the same constraint rules as `conic`.

Use `conic at label using rule` or `nlp at label using rule` to select a rule
explicitly. The rule may be unregistered.

## Domain assumptions

Express an input domain with a subtype, such as `{x : ℝ // 0 < x}`.
The remaining constraints supply the domain proof required to apply the rule.

The [representation API](api/Morew/Rewrite/Basic.html) lists the definitions.

# DCP atom registration
%%%
tag := "dcp-atom-registration"
%%%

A `DCP.Atom domain curvature f` records the curvature of $`f` on a convex
evaluation domain, together with optional monotonicity and output ranges.
Register a definition with `@[morew_dcp]`:

```
import Morew.DCP.Atoms
meta import Morew.Elab.DCP.Registry

open Morew.DCP

@[morew_dcp]
noncomputable def expAtom : Atom Set.univ .convex Real.exp where
  sound := convexOn_exp
  monotonicity := .increasing (Real.exp_monotone.monotoneOn Set.univ)
  ranges := [{ target := Set.Ioi 0, sound := fun x _ => Real.exp_pos x }]
```

The `sound` field proves the stated curvature. Use `.increasing proof` or
`.decreasing proof` for scalar monotonicity, and `.args directions proof`
for joint monotonicity of vector arguments. The latter proof has type
`DCP.MonotoneArgsOn directions domain f`. Each range entry proves that the
outputs on `domain` belong to its `target`. Omitting `monotonicity` requires
affine arguments; omitting `ranges` records no output bounds.

Atoms carry data in `Type`, so define them with `def`, rather than `theorem`.
Use `noncomputable def` when the definition depends on noncomputable real
functions. Parameters and their hypotheses remain ordinary definition parameters.

The expression checker takes a supplied convex evaluation domain. Applying an
atom requires proof that its arguments map this domain into the atom's domain;
parameter hypotheses and certified output ranges can supply these proofs.
For example, logarithms require positive arguments, while square roots allow
zero. Registered atoms are matched before helper expansion, preserving their
stated domains and the original total functions.

The checker is available through the
[DCP expression API](api/Morew/Elab/DCP/Check.html). It produces
`DCP.Derivation` certificates; there is no `dcp` terminal command yet.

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

# Objective certificates
%%%
tag := "objective-certificates"
%%%

An objective certificate gives an exact affine or quadratic representation
of the current objective $`f`. Define it with `def` and supply it when
automatic recognition cannot establish this representation:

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

# Options
%%%
tag := "options"
%%%

The `morew.affine`, `morew.quadConic`, `morew.smooth`, and `morew.dcp` options
control expansion of eligible transparent helpers during affine, quadratic,
smoothness, and DCP certification, respectively. Each uses the following limits
per source expression:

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
`morew.quadConic.maxExpansionDepth` for quadratic certification,
`morew.smooth.maxExpansionDepth` for smoothness certification, and
`morew.dcp.maxExpansionDepth` for DCP certification.
The other expansion options have the same scope. Setting any expansion limit
to zero disables helper expansion while retaining direct recognition of
supported expressions.

The additional option `morew.dcp.maxSearchSteps`, with default `4096`, bounds
recursive expression checks, atom attempts, and evidence search across all
branches of one DCP analysis.
