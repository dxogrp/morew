/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Meta.AppBuilder

/-! Construction of dependent functions on finite index types. -/

public meta section

namespace Morew.Elab

open Lean Lean.Meta

/-- Construct a term of `∀ i : Fin values.size, motive i` from values in index order.
Each value must have the corresponding type given by `motive`. -/
def mkFiniteFamily (motive : Expr) (values : Array Expr) : MetaM Expr := do
  let rec go (n : Nat) (motive : Expr) (offset : Nat) : MetaM Expr := do
    match n with
    | 0 =>
      withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit 0]) fun i => do
        mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[some (mkApp motive i), some i])
    | n + 1 =>
      let restMotive ← withLocalDeclD `i (← mkAppM ``Fin #[mkNatLit n]) fun i => do
        mkLambdaFVars #[i] (mkApp motive (← mkAppM ``Fin.succ #[i]))
      let rest ← go n restMotive (offset + 1)
      mkAppOptM ``Fin.cases #[some (mkNatLit n), some motive,
        some values[offset]!, some rest]
  go values.size motive 0

end Morew.Elab
