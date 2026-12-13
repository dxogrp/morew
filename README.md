# Morew

[![CI](https://github.com/dxogrp/morew/actions/workflows/ci.yml/badge.svg?branch=main&event=push)](https://github.com/dxogrp/morew/actions/workflows/ci.yml) [![Release](https://img.shields.io/github/v/release/dxogrp/morew.svg)](https://github.com/dxogrp/morew/releases/latest) [![Reservoir](https://img.shields.io/badge/Reservoir-morew-blue.svg)](https://reservoir.lean-lang.org/@dxogrp/morew) [![Documentation](https://img.shields.io/badge/docs-latest-blue.svg)](https://dxogrp.github.io/morew/) [![License](https://img.shields.io/github/license/dxogrp/morew.svg)](https://github.com/dxogrp/morew/blob/main/LICENSE)

**Morew** (pronounced “MOH-roo”) is a mathematical optimization rewriting system in Lean 4 for expressing optimization problems and certifying their reformulations.

Morew is under active development.
We try our best to keep the API stable, but breaking changes might still occur without notice.

## Installation

Install [Lean through elan](https://lean-lang.org/install/).
Copy the `lean-toolchain` file from the matching
[Morew release](https://github.com/dxogrp/morew/releases) into your project.

Add Morew from Reservoir to your `lakefile.toml`.

```toml
[[require]]
name = "morew"
scope = "dxogrp"
rev = "v0.5.0"
```

Then run `lake update`.

## Quickstart

Use disciplined convex programming (DCP) to verify convexity of a nonnegative
least-squares problem, then reformulate it as a second-order cone program.

```lean
module

import Morew

open Morew
open scoped Matrix

noncomputable def nonnegLS
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :=
  problem (x : Fin n → ℝ)
    minimize Fn.norm2 (A *ᵥ x - b)
    subject to
      nonneg : x ≥ 0

variable (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)

reformulation dcpNonnegLS : (nonnegLS A b) := by
  dcp

reformulation conicNonnegLS : (dcpNonnegLS A b) := by
  epigraph t as residualBound
  conic at residualBound
  rename residualBound_conic_1 to residualCone
  conic

example : IsDCP (dcpNonnegLS A b) := dcpNonnegLS.isDCP A b
example : IsConic (conicNonnegLS A b) := conicNonnegLS.isConic A b

noncomputable example : GlobalEquiv (nonnegLS A b) (conicNonnegLS A b) :=
  (dcpNonnegLS.equiv A b).trans (conicNonnegLS.equiv A b)

#printp conicNonnegLS
```

`#printp` displays the resulting cone program.

```text
problem (x : Fin n → ℝ) (t : ℝ)
  minimize t
  subject to
    nonneg : x ∈ ℝ₊^n
    residualCone : (t, A *ᵥ x - b) ∈ SOC m
```

See [Examples](Examples) for more models and reformulations.

## Documentation

Read the [manual](https://dxogrp.github.io/morew/) and
[API reference](https://dxogrp.github.io/morew/api/).

To build and preview the guide, examples, and API reference from the repository root:

```sh
make docs
make preview
```

## Citing

If you find Morew useful in your research, please consider citing [our paper](https://haozhu10015.github.io/papers/morew.html) by

```bibtex
@article{zhu2026morew,
  title = {{Morew}: {A} {L}ean-embedded Rewriting System for Mathematical Optimization},
  author = {H. Zhu and J. Boedecker},
  journal = {arXiv},
  volume = {2612.07195},
  year = {2026}
}
```

## License

Morew is licensed under the [Apache License, Version 2.0](LICENSE).
