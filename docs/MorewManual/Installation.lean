module

public import VersoManual

public section

open Verso.Genre Manual

#doc (Manual) "Installation" =>
%%%
tag := "installation"
file := "installation"
htmlSplit := .never
%%%

Install [Lean through elan](https://lean-lang.org/install/).

# Use Morew in a project

Copy the `lean-toolchain` file from the matching
[Morew release](https://github.com/dxogrp/morew/releases) into your project.

Add Morew from Reservoir to your `lakefile.toml`.

```
[[require]]
name = "morew"
scope = "dxogrp"
rev = "v0.5.1"
```

Then run `lake update`.

# Build the repository

With Make installed, run:

```
git clone https://github.com/dxogrp/morew.git
cd morew
make cache  # Download precompiled Mathlib files.
make build  # Build the library, tests, and examples.
```

Run `make help` to see all available commands.

# Imports

To import the whole package:

```imports
import Morew
```

For basic modeling commands:

```imports
import Morew.Reformulation.Basic
```

The module for `dcp` includes basic modeling commands and the default atoms.

```imports
import Morew.Reformulation.DCP
```

For `conic`, `qconic`, and `conic at`, including basic modeling commands and
default rules:

```imports
import Morew.Reformulation.Conic
```

For NLP commands and default rules, including basic modeling commands:

```imports
import Morew.Reformulation.NLP
```

Combine these imports as needed or import `Morew.Reformulation` for all commands.

For predefined atomic functions:

```imports
import Morew.Fn
```

For mathematical definitions and proofs:

```imports
import Morew.Core
import Morew.Transform
import Morew.DCP
import Morew.Conic
import Morew.QuadConic
import Morew.NLP
```

These cover problems and equivalence, transformations, and target forms.

Register {ref "dcp-atoms"}[DCP atoms] with `@[morew_dcp]` and
{ref "custom-rules"}[custom representations] with `@[morew_conic]` or `@[morew_nlp]`.
