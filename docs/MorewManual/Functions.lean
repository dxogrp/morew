module

public import MorewManual.FunctionSymbols

public section

open Verso.Genre Manual
open MorewManual.FunctionSymbols

#doc (Manual) "Atomic functions" =>
%%%
tag := "functions"
file := "functions"
htmlSplit := .never
%%%

These tables give the mathematical properties of the supported functions on
the stated domains.
The `dcp` command recognizes the expressions marked convex, concave, or affine
under the stated domain and parameter assumptions. All inputs are real, and
parameters are fixed. Convexity is joint in the arguments. Monotonicity is
coordinatewise unless specified otherwise. For nonlinear arguments, `dcp`
also requires an applicable [composition rule](api/Morew/DCP/Composition.html).

We use the following symbols for convexity and monotonicity.

- Convexity: {functionSymbol convex}[] convex; {functionSymbol concave}[] concave;
{functionSymbol affine}[] affine; {functionSymbol neither}[] neither.
- Monotonicity: {functionSymbol increasing}[] nondecreasing;
{functionSymbol decreasing}[] nonincreasing; {functionSymbol notMonotone}[] neither.

# Scalar functions

The sets $`\mathbf{R}_+` and $`\mathbf{R}_{++}` contain the nonnegative and
positive real numbers, respectively.

:::table (tag := "functions-scalar") +header
*
  * Lean expression
  * Definition
  * Domain
  * Convexity
  * Monotonicity
*
  * `abs x`
  * $`|x|`
  * $`x\in\mathbf{R}`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x|`
*
  * `x⁺`
  * $`\max(x,0)`
  * $`x\in\mathbf{R}`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[]
*
  * `max x y`
  * $`\max(x,y)`
  * $`x,y\in\mathbf{R}`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[]
*
  * `min x y`
  * $`\min(x,y)`
  * $`x,y\in\mathbf{R}`
  * {functionSymbol concave}[]
  * {functionSymbol increasing}[]
*
  * `x ^ 2`
  * $`x^2`
  * $`x\in\mathbf{R}`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x|`
*
  * [`Fn.huber M x`](api/Morew/Fn/Huber.html#Morew.Fn.huber)
  * $`\begin{cases}x^2,& |x|\leq M\\2M|x|-M^2,& |x|>M\end{cases}`
  * $`x\in\mathbf{R}`, fixed $`M\geq0`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x|`
*
  * `x ^ 2 / y`
  * $`x^2/y`
  * $`x\in\mathbf{R}`, $`y\in\mathbf{R}_{++}`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x|`; {functionSymbol decreasing}[] in $`y`
*
  * `x⁻¹` or `1 / x`
  * $`1/x`
  * $`x>0`
  * {functionSymbol convex}[]
  * {functionSymbol decreasing}[]
*
  * `x⁻¹` or `1 / x`
  * $`1/x`
  * $`x<0`
  * {functionSymbol concave}[]
  * {functionSymbol decreasing}[]
*
  * `Real.exp x`
  * $`e^x`
  * $`x\in\mathbf{R}`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[]
*
  * `Real.log x`
  * $`\log x`
  * $`x\in\mathbf{R}_{++}`
  * {functionSymbol concave}[]
  * {functionSymbol increasing}[]
*
  * [`Fn.entr x`](api/Morew/Fn/Exponential.html#Morew.Fn.entr)
  * $`-x\log x`
  * $`x\in\mathbf{R}_+`
  * {functionSymbol concave}[]
  * {functionSymbol notMonotone}[]
*
  * `Real.sqrt x`
  * $`\sqrt{x}`
  * $`x\in\mathbf{R}_+`
  * {functionSymbol concave}[]
  * {functionSymbol increasing}[]
*
  * [`Fn.softplus x`](api/Morew/Fn/Exponential.html#Morew.Fn.softplus)
  * $`\log(1+e^x)`
  * $`x\in\mathbf{R}`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[]
*
  * [`Fn.relEntr x y`](api/Morew/Fn/Exponential.html#Morew.Fn.relEntr)
  * $`x\log(x/y)`
  * $`x\in\mathbf{R}_+`, $`y\in\mathbf{R}_{++}`
  * {functionSymbol convex}[]
  * {functionSymbol decreasing}[] in $`y`; {functionSymbol notMonotone}[] in $`x`
*
  * [`Fn.klDiv x y`](api/Morew/Fn/Exponential.html#Morew.Fn.klDiv)
  * $`x\log(x/y)-x+y`
  * $`x\in\mathbf{R}_+`, $`y\in\mathbf{R}_{++}`
  * {functionSymbol convex}[]
  * {functionSymbol notMonotone}[]
:::

`dcp` also recognizes `Real.negMulLog x`, `-x * Real.log x`, and `-(x * Real.log x)`
for entropy, `Real.log (1 + Real.exp x)` for softplus, `x * Real.log (x / y)`
for relative entropy, and `x * Real.log (x / y) - x + y` for KL divergence.

Entropy and relative entropy have value zero at $`x=0`. KL divergence has value
$`y` at $`x=0` and value zero at $`x=y`; its denominator remains positive.

# Powers

Here `p` and `α` are fixed real parameters. `Real.rpow x p` can also be written `x ^ p`.

:::table (tag := "functions-powers") +header
*
  * Lean expression
  * Definition
  * Domain
  * Convexity
  * Monotonicity
*
  * `Real.rpow x p`
  * $`x^p`, $`p<0`
  * $`x\in\mathbf{R}_{++}`
  * {functionSymbol convex}[]
  * {functionSymbol decreasing}[]
*
  * `Real.rpow x p`
  * $`x^p`, $`0<p<1`
  * $`x\in\mathbf{R}_+`
  * {functionSymbol concave}[]
  * {functionSymbol increasing}[]
*
  * `Real.rpow x p`
  * $`x^p`, $`p>1`
  * $`x\in\mathbf{R}_+`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[]
*
  * `x ^ α * y ^ (1 - α)`
  * $`x^\alpha y^{1-\alpha}`, $`0<\alpha<1`
  * $`x,y\in\mathbf{R}_+`
  * {functionSymbol concave}[]
  * {functionSymbol increasing}[]
:::

The zeroth power is the constant $`1` and the first power is the identity $`x`
on all real bases. Each factor in the weighted geometric mean may use `Real.rpow`
or `^`, with exponents `α` and `1 - α` in that order.

# Vector functions

In this table $`x\in\mathbf{R}^n` with $`n>0`.
The vector norms, `Fn.sumLargest`, and vector quadratic-over-linear forms
also accept empty vectors, with value zero on their stated domains.
`Fn.geoMean` and `Fn.invProd` take the value one on empty vectors.

:::table (tag := "functions-vector") +header
*
  * Lean expression
  * Definition
  * Domain
  * Convexity
  * Monotonicity
*
  * [`Fn.norm1 x`](api/Morew/Fn/Norm.html#Morew.Fn.norm1)
  * $`\sum_i |x_i|`
  * $`x\in\mathbf{R}^n`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x_i|`
*
  * [`Fn.norm2 x`](api/Morew/Fn/Norm.html#Morew.Fn.norm2)
  * $`\sqrt{\sum_i x_i^2}`
  * $`x\in\mathbf{R}^n`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x_i|`
*
  * [`Fn.normInf x`](api/Morew/Fn/Norm.html#Morew.Fn.normInf)
  * $`\max_i |x_i|`
  * $`x\in\mathbf{R}^n`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x_i|`
*
  * `‖WithLp.toLp p x‖`
  * $`(\sum_i |x_i|^p)^{1/p}`
  * $`x\in\mathbf{R}^n`, $`1\leq p<\infty`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x_i|`
*
  * `∑ i, x i ^ 2`
  * $`\sum_i x_i^2`
  * $`x\in\mathbf{R}^n`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x_i|`
*
  * `(∑ i, x i ^ 2) / y`
  * $`\lVert x\rVert_2^2/y`
  * $`x\in\mathbf{R}^n`, $`y\in\mathbf{R}_{++}`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x_i|`; {functionSymbol decreasing}[] in $`y`
*
  * `s.sup' hs x`
  * $`\max_{i\in s}x_i`
  * $`s\ne\varnothing`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[]
*
  * `s.inf' hs x`
  * $`\min_{i\in s}x_i`
  * $`s\ne\varnothing`
  * {functionSymbol concave}[]
  * {functionSymbol increasing}[]
*
  * [`Fn.sumLargest k x`](api/Morew/Fn/SumLargest.html#Morew.Fn.sumLargest)
  * $`\sum_{i=1}^{\min(k,n)}x_{[i]}`
  * $`x\in\mathbf{R}^n`, $`k\in\mathbf{N}`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[]
*
  * [`Fn.cvar β x`](api/Morew/Fn/Cvar.html#Morew.Fn.cvar)
  * $`\operatorname{CVaR}_{\beta}(x)`
  * $`x\in\mathbf{R}^n`, $`0\leq\beta<1`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[]
*
  * [`Fn.logSumExp x`](api/Morew/Fn/Exponential.html#Morew.Fn.logSumExp)
  * $`\log\sum_i e^{x_i}`
  * $`x\in\mathbf{R}^n`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[]
*
  * [`Fn.geoMean x`](api/Morew/Fn/Power.html#Morew.Fn.geoMean)
  * $`(\prod_i x_i)^{1/n}`
  * $`x\in\mathbf{R}_+^n`
  * {functionSymbol concave}[]
  * {functionSymbol increasing}[]
*
  * [`Fn.invProd x`](api/Morew/Fn/Power.html#Morew.Fn.invProd)
  * $`1/\prod_i x_i`
  * $`x\in\mathbf{R}_{++}^n`
  * {functionSymbol convex}[]
  * {functionSymbol decreasing}[]
:::

The native norm of `Fin n → ℝ` is the infinity norm. Write the sum of squares
as `x ⬝ᵥ x` or `Fn.norm2 x ^ 2` on `Fin n → ℝ`, or as `‖x‖ ^ 2` on
`EuclideanSpace`. Each form can also serve as the numerator in
the quadratic-over-linear function.

For `WithLp.toLp p` with `p : ℝ≥0∞`, the finite formula uses `p.toReal`.
The exponents `1`, `2`, and `∞` give the three named norms.

For finite extrema, `s` is a `Finset` and `hs : s.Nonempty`.
For `Fn.sumLargest`, $`x_{[1]}\geq\cdots\geq x_{[n]}` are the sorted coordinates.
The value is zero for $`k=0` and the full sum for $`k\geq n`.
Its linear epigraph representation requires $`k\leq n`.
`Fn.cvar β x` is affine for $`\beta=0` or $`n=1`.
`Fn.logSumExp x` may also be written `Real.log (∑ i, Real.exp (x i))`.

# Matrix functions

The sets $`\mathbf{S}^n`, $`\mathbf{S}_+^n`, and $`\mathbf{S}_{++}^n` contain
the symmetric, positive semidefinite, and positive definite $`n\times n`
matrices, respectively. The order $`A\preceq B` means $`B-A\in\mathbf{S}_+^n`.
The `dcp` command requires matrix arguments to be affine in the optimization
variables. In `Fn.matFrac x P`, both `x` and `P` may vary affinely.
The DCP rules for the extreme eigenvalues and the log-determinant require $`n>0`.

:::table (tag := "functions-matrix") +header
*
  * Lean expression
  * Definition
  * Domain
  * Convexity
  * Monotonicity
*
  * [`Fn.lambdaMax A`](api/Morew/Fn/Matrix.html#Morew.Fn.lambdaMax)
  * $`\lambda_{\max}(A)`
  * $`A\in\mathbf{S}^n`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] under $`\preceq`
*
  * [`Fn.lambdaMin A`](api/Morew/Fn/Matrix.html#Morew.Fn.lambdaMin)
  * $`\lambda_{\min}(A)`
  * $`A\in\mathbf{S}^n`
  * {functionSymbol concave}[]
  * {functionSymbol increasing}[] under $`\preceq`
*
  * `‖A‖`
  * $`\sup_{\lVert u\rVert_2\leq1}\lVert Au\rVert_2`
  * $`A\in\mathbf{R}^{m\times n}`
  * {functionSymbol convex}[]
  * {functionSymbol notMonotone}[]
*
  * [`Fn.normNuc A`](api/Morew/Fn/Matrix.html#Morew.Fn.normNuc)
  * $`\sum_i\sigma_i(A)`
  * $`A\in\mathbf{R}^{m\times n}`
  * {functionSymbol convex}[]
  * {functionSymbol notMonotone}[]
*
  * [`Fn.quadForm x Q`](api/Morew/Fn/Matrix.html#Morew.Fn.quadForm)
  * $`x^TQx`
  * $`x\in\mathbf{R}^n`, fixed $`Q\succeq0`
  * {functionSymbol convex}[]
  * {functionSymbol notMonotone}[]
*
  * [`Fn.matFrac x P`](api/Morew/Fn/Matrix.html#Morew.Fn.matFrac)
  * $`x^T P^{-1}x`
  * $`x\in\mathbf{R}^n`, $`P\in\mathbf{S}_{++}^n`
  * {functionSymbol convex}[]
  * {functionSymbol decreasing}[] in $`P` under $`\preceq`; {functionSymbol notMonotone}[] in $`x`
*
  * [`Fn.logDet P`](api/Morew/Fn/Matrix.html#Morew.Fn.logDet)
  * $`\log\det P`
  * $`P\in\mathbf{S}_{++}^n`
  * {functionSymbol concave}[]
  * {functionSymbol increasing}[] under $`\preceq`
:::

For the spectral norm, use `open scoped Matrix.Norms.L2Operator`.
The numbers $`\sigma_i(A)` are the singular values of $`A`.
`Fn.quadForm x Q`, `Fn.matFrac x P`, and `Fn.logDet P` may also be written
`x ⬝ᵥ (Q *ᵥ x)`, `x ⬝ᵥ (P⁻¹ *ᵥ x)`, and `Real.log P.det`, respectively.
`Fn.quadForm x Q` is defined for every real square `Q` and is zero on empty vectors.
For fixed $`Q\preceq0`, `dcp` certifies concavity using `(-Q).PosSemidef`.

The [matrix constraints](api/Morew/Conic/PSD.html) `P.IsSymm`, `P.PosSemidef`,
and `P.PosDef` express membership in the convex sets $`\mathbf{S}^n`,
$`\mathbf{S}_+^n`, and $`\mathbf{S}_{++}^n`, respectively.

# Other smooth functions

:::table (tag := "functions-smooth") +header
*
  * Lean expression
  * Definition
  * Domain
  * Convexity
  * Monotonicity
*
  * `Real.sin x`
  * $`\sin x`
  * $`x\in\mathbf{R}`
  * {functionSymbol neither}[]
  * {functionSymbol notMonotone}[]
*
  * `Real.cos x`
  * $`\cos x`
  * $`x\in\mathbf{R}`
  * {functionSymbol neither}[]
  * {functionSymbol notMonotone}[]
*
  * `Real.sinh x`
  * $`\sinh x`
  * $`x\in\mathbf{R}`
  * {functionSymbol neither}[]
  * {functionSymbol increasing}[]
*
  * `Real.cosh x`
  * $`\cosh x`
  * $`x\in\mathbf{R}`
  * {functionSymbol convex}[]
  * {functionSymbol increasing}[] in $`|x|`
*
  * `Real.tanh x`
  * $`\tanh x`
  * $`x\in\mathbf{R}`
  * {functionSymbol neither}[]
  * {functionSymbol increasing}[]
:::

Smooth nonlinear formulations also support arithmetic and finite sums.
Logarithms, square roots, and general real powers require positive arguments
for smoothness; division requires a nonzero denominator. See the
[smoothness API](api/Morew/NLP/Smooth.html) and [domain API](api/Morew/NLP/Domain.html).
