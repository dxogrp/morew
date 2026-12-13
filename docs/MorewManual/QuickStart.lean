module

public import VersoManual

public section

open Verso.Genre Manual
open Verso.Code.External

set_option verso.exampleProject "."
set_option verso.exampleModule "Examples.Models.SecondOrder"

#doc (Manual) "Quick start" =>
%%%
tag := "quick-start"
file := "quick-start"
htmlSplit := .never
%%%

We consider nonnegative least squares in norm form:

$$`\begin{array}{ll}
\text{minimize} & \lVert Ax-b\rVert_2 \\
\text{subject to} & x \succeq 0
\end{array}`

The optimization variable is $`x\in\mathbf{R}^n`, with parameters
$`A\in\mathbf{R}^{m\times n}` and $`b\in\mathbf{R}^m`.
The symbol $`\succeq` means componentwise inequality.

Import the DCP and conic commands and open the required namespaces.

```anchor nonnegLSSetup -defSite
module

public import Morew.Reformulation.DCP
public import Morew.Reformulation.Conic
open Morew
open scoped Matrix
```

Define the problem with parameters $`A` and $`b`.

```anchor nonnegLS -defSite
noncomputable def nonnegLS
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :=
  problem (x : Fin n → ℝ)
    minimize Fn.norm2 (A *ᵥ x - b)
    subject to
      nonneg : x ≥ 0
```

The objective is convex as the norm of an affine function. Use disciplined
convex programming (DCP) to certify convexity of the objective and feasible set.

```anchor dcpNonnegLS -defSite
variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

reformulation dcpNonnegLS : (nonnegLS A b) := by
  dcp
```

The `dcp` command ends the script and preserves the problem. Start a new
reformulation from `dcpNonnegLS`. Introduce an epigraph variable $`t`, express
$`\lVert Ax-b\rVert_2\leq t` as a second-order cone constraint, and certify the conic form.

```anchor conicNonnegLS -defSite
reformulation conicNonnegLS : (dcpNonnegLS A b) := by
  epigraph t as residualBound
  conic at residualBound
  rename residualBound_conic_1 to residualCone
  conic
```

Check both forms and compose the equivalence certificates with `.trans`.

```anchor nonnegLSCertificate -defSite
example : IsDCP (dcpNonnegLS A b) := dcpNonnegLS.isDCP A b
example : IsConic (conicNonnegLS A b) := conicNonnegLS.isConic A b

noncomputable example : GlobalEquiv (nonnegLS A b) (conicNonnegLS A b) :=
  (dcpNonnegLS.equiv A b).trans (conicNonnegLS.equiv A b)
```

Print the conic reformulation with `#printp`.

```anchor printNonnegLS -defSite
#printp conicNonnegLS
```

```anchorInfo printNonnegLS
problem (x : Fin n → ℝ) (t : ℝ)
  minimize t
  subject to
    nonneg : x ∈ ℝ₊^n
    residualCone : (t, A *ᵥ x - b) ∈ SOC m
```
