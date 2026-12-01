/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/

module

import Morew.Elab.Cone.MatrixDomain
import MorewTest.ElabSupport

/-!
# Positive-definite domain recognition

Accepted premises prove the original proposition from the retained rows.
Rejected instances, pivots, margins, and incomplete evidence leave caller
metavariables unchanged.
-/

namespace MorewTest.Conic.MatrixDomain

open Lean Lean.Meta Lean.Elab.Term Lean.Elab.Command
open Morew Morew.Conic MorewTest.Affine

private abbrev SquareMatrixAlias (n : Nat) := Matrix (Fin n) (Fin n) ℝ
private abbrev MatrixRowAlias (_i : Fin 2) := Fin 2 → ℝ
private abbrev MatrixScalarAlias (_i _j : Fin 2) := ℝ

/-! Shared matrix shape recognition accepts aliases and equal dimensions,
and rejects dependent, rectangular, non-real, and non-`Fin` coordinates. -/

run_cmd liftTermElabM do
  let cases : Array (TSyntax `term × Option Nat) := #[
    (← `(SquareMatrixAlias 3), some 3),
    (← `(Matrix (Fin (1 + 2)) (Fin 3) ℝ), some 3),
    (← `(Matrix (Fin 0) (Fin 0) ℝ), some 0),
    (← `((i : Fin 2) → MatrixRowAlias i), some 2),
    (← `((i j : Fin 2) → MatrixScalarAlias i j), some 2),
    (← `((i : Fin 2) → Fin i.val → ℝ), none),
    (← `((i j : Fin 2) → if i = j then ℝ else ℤ), none),
    (← `(Matrix (Fin 2) (Fin 3) ℝ), none),
    (← `(Matrix (Fin 2) (Fin 2) ℤ), none),
    (← `(Matrix Bool Bool ℝ), none),
    (← `(Fin 2 → ℝ), none)]
  for (stx, expected) in cases do
    let type ← elaborate stx
    match ← Morew.Elab.Expr.squareRealMatrixDimension? type, expected with
    | some dimension, some expected =>
      unless ← isDefEq dimension (mkNatLit expected) do
        throwError "matrix shape recognition returned the wrong dimension for {type}"
    | none, none => pure ()
    | _, _ => throwError "unexpected matrix shape recognition result for {type}"

private meta def checkUnchanged (before : MetavarContext) : MetaM Unit := do
  let after ← getMCtx
  assertExprMVarStateUnchanged before "matrix domain recognition"
  for (id, value) in before.lAssignment.toList do
    unless after.lAssignment.find? id == some value do
      throwError "matrix domain recognition changed a caller universe assignment"
  for (id, _) in before.lDecls.toList do
    unless before.lAssignment.contains id || !(after.lAssignment.contains id) do
      throwError "matrix domain recognition assigned a caller universe metavariable"

private meta def checkDomain (point goal : Expr) (retained : Array Expr) (proof : Expr)
    (accepted : Bool) : MetaM Unit := do
  let unrelated ← mkFreshExprMVar (mkConst ``Nat)
  let assigned ← mkFreshExprMVar (mkConst ``Nat)
  assigned.mvarId!.assign (mkNatLit 7)
  let before ← getMCtx
  let messagesBefore ← Core.getMessageLog
  let result ← Morew.Elab.Cone.MatrixDomain.prove? point goal retained proof
  checkUnchanged before
  unless (← Core.getMessageLog).toList.length == messagesBefore.toList.length do
    throwError "matrix domain recognition leaked diagnostics"
  unless result.isSome == accepted do
    throwError "unexpected matrix domain result ({result.isSome}) for {goal}; rows: {retained}"
  if let some evidence := result then
    checkCompleteWithKernel evidence "incomplete matrix domain certificate"
    unless ← isDefEq (← inferType evidence) goal do
      throwError "matrix domain certificate proves the wrong proposition"
  if ← unrelated.mvarId!.isAssigned then throwError "assigned an unrelated caller metavariable"
  unless (← instantiateMVars assigned) == mkNatLit 7 do
    throwError "discarded an unrelated caller assignment"

private meta def assertDomain (stx : TSyntax `term) (parameters : Nat := 0)
    (accepted : Bool := true) : TermElabM Unit := do
  let expression ← elaborate stx
  lambdaBoundedTelescope expression parameters fun _ source => do
    lambdaTelescope source fun points pair => do
      unless points.size == 1 do throwError "matrix domain test needs one decision binder"
      let pair ← Morew.Elab.Expr.reduceStructure pair
      unless pair.isAppOfArity ``Prod.mk 4 do throwError "expected a goal/retained pair"
      let goal := pair.getAppArgs[2]!
      let some rows ← getArrayLit? pair.getAppArgs[3]!
        | throwError "expected a literal array of retained propositions"
      let conjunction := mkAndN rows.toList
      withLocalDeclD `remainder conjunction fun proof =>
        checkDomain points[0]! goal rows proof accepted

/-! Independent constant and universal evidence retain their actual domains. -/

run_cmd liftTermElabM do
  assertDomain (← `(fun (n : Nat) (P : Matrix (Fin n) (Fin n) ℝ) (_h : P.PosDef) =>
    fun _ : ℝ => (P.PosDef, (#[] : Array Prop)))) 3
  assertDomain (← `(fun (n : Nat) (P : Matrix (Fin n) (Fin n) ℝ)
      (_h : True ∧ (True ∧ P.PosDef)) =>
    fun _ : ℝ => (P.PosDef, (#[] : Array Prop)))) 3
  assertDomain (← `(fun (n : Nat) (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (_h : ∀ x, (F x).PosDef) =>
    fun x : ℝ => ((F x).PosDef, (#[] : Array Prop)))) 3
  assertDomain (← `(fun (n : Nat) (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (_h : ∀ x, True ∧ (F x).PosDef) =>
    fun x : ℝ => ((F x).PosDef, (#[] : Array Prop)))) 3
  assertDomain (← `(fun (n : Nat) (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (_h : ∀ x, (F x).PosDef) =>
    fun point : (ℝ × (Fin n → ℝ)) × ℝ =>
      ((F point.1.1).PosDef, (#[] : Array Prop)))) 3
  assertDomain (← `(fun (n : Nat) (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (_h : ∀ x, True ∧ (F x).PosDef) =>
    fun point : ((ℝ × (Fin n → ℝ)) × ℝ) × (SymmMatrix n × SymmMatrix n) =>
      ((F point.1.1.1).PosDef, (#[] : Array Prop)))) 3
  assertDomain (← `(fun (n : Nat) (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (_h : ∀ x, (F 0).PosDef ∧ (F x).PosDef) =>
    fun _ : ℝ => ((F 0).PosDef, (#[] : Array Prop)))) 3

/-! Retained raw domains preserve conjunctions and local lets, including
bindings that depend on the decision point. -/

run_cmd liftTermElabM do
  assertDomain (← `(fun n : Nat => fun P : Matrix (Fin n) (Fin n) ℝ =>
    (P.PosDef, #[P.PosDef]))) 1
  assertDomain (← `(fun n : Nat => fun P : Matrix (Fin n) (Fin n) ℝ =>
    (P.PosDef, #[True, True ∧ (P.PosDef ∧ True), True]))) 1
  assertDomain (← `(fun n : Nat => fun P : Matrix (Fin n) (Fin n) ℝ =>
    (P.PosDef, #[let Q := P; True ∧ Q.PosDef]))) 1
  assertDomain (← `(fun (n : Nat) (P : Matrix (Fin n) (Fin n) ℝ) => fun _ : ℝ =>
    (P.PosDef, #[let Q := P; True ∧ Q.PosDef]))) 2

/-! Strictly positive independent margins work as native predicates or genuine
PSD memberships; zero, negative, and decision-dependent margins do not. -/

run_cmd liftTermElabM do
  assertDomain (← `(fun n : Nat => fun P : SquareMatrixAlias n =>
    (P.PosDef, #[(P - (1 : ℝ) • 1).PosSemidef]))) 1
  assertDomain (← `(fun (n : Nat) (epsilon : ℝ) (_h : 0 < epsilon) =>
    fun P : Matrix (Fin n) (Fin n) ℝ =>
      (P.PosDef, #[(P - epsilon • 1).PosSemidef]))) 3
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef, #[(P.toMatrix - (1 / 2 : ℝ) • 1).PosSemidef]))) 1
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef, #[SymmMatrix.ofMatrix (P.toMatrix - (2 : ℝ) • 1)
      (P.toMatrix_isSymm.sub (Matrix.isSymm_one.smul 2)) ∈ PSD n]))) 1
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef, #[let epsilon : ℝ := 2;
      True ∧ (P - epsilon • SymmMatrix.ofMatrix 1 Matrix.isSymm_one) ∈ PSD n]))) 1
  assertDomain (← `(fun n : Nat => fun P : Matrix (Fin n) (Fin n) ℝ =>
    (P.PosDef, #[(P - (0 : ℝ) • 1).PosSemidef]))) 1 false
  assertDomain (← `(fun n : Nat => fun P : Matrix (Fin n) (Fin n) ℝ =>
    (P.PosDef, #[(P - (-1 : ℝ) • 1).PosSemidef]))) 1 false
  assertDomain (← `(fun n : Nat => fun p : Matrix (Fin n) (Fin n) ℝ × ℝ =>
    (p.1.PosDef, #[(p.1 - p.2 • 1).PosSemidef, 0 < p.2]))) 1 false

/-! The block-matrix representation requires the same diagonal block and both
identity blocks. Native predicates and cone membership give the same condition. -/

run_cmd liftTermElabM do
  assertDomain (← `(fun n : Nat =>
    fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      (p.1.PosDef, #[(Matrix.fromBlocksFin p.1 1 1 p.2).PosSemidef]))) 1
  assertDomain (← `(fun n : Nat => fun p : SymmMatrix n × SymmMatrix n =>
    (p.1.toMatrix.PosDef, #[SymmMatrix.fromBlocks p.1 1 p.2 ∈ PSD (n + n)]))) 1
  assertDomain (← `(fun n : Nat => fun p : SymmMatrix n × SymmMatrix n =>
    (p.1.toMatrix.PosDef, #[let W := p.2;
      True ∧ SymmMatrix.fromBlocks p.1 1 W ∈ PSD (n + n)]))) 1
  assertDomain (← `(fun n : Nat =>
    fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      (p.1.PosDef, #[(Matrix.fromBlocksFin p.2 1 1 p.2).PosSemidef]))) 1 false
  assertDomain (← `(fun n : Nat =>
    fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      (p.1.PosDef, #[(Matrix.fromBlocksFin p.1 0 1 p.2).PosSemidef]))) 1 false
  assertDomain (← `(fun n : Nat =>
    fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      (p.1.PosDef, #[(Matrix.fromBlocksFin p.1 1 0 p.2).PosSemidef]))) 1 false

/-! Missing domains and merely semidefinite or singular pivots remain rejected. -/

run_cmd liftTermElabM do
  assertDomain (← `(fun n : Nat => fun P : Matrix (Fin n) (Fin n) ℝ =>
    (P.PosDef, (#[] : Array Prop)))) 1 false
  assertDomain (← `(fun n : Nat => fun P : Matrix (Fin n) (Fin n) ℝ =>
    (P.PosDef, #[P.PosSemidef]))) 1 false
  assertDomain (← `(fun _ : ℝ =>
    ((0 : Matrix (Fin 1) (Fin 1) ℝ).PosDef,
      #[(0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef]))) 0 false
  assertDomain (← `(fun p : Σ n : Nat, Matrix (Fin n) (Fin n) ℝ =>
    (p.2.PosDef, #[p.2.PosDef]))) 0 false

/-! Domain recognition requires canonical relations and operations. -/

run_cmd liftTermElabM do
  assertDomain (← `(fun n : Nat => fun p : SymmMatrix n × SymmMatrix n =>
    (p.1.toMatrix.PosDef,
      #[@Membership.mem (SymmMatrix (n + n))
        (ConvexCone ℝ (SymmMatrix (n + n))) ⟨fun _ _ => True⟩
        (PSD (n + n)) (SymmMatrix.fromBlocks p.1 1 p.2)]))) 1 false
  assertDomain (← `(fun [PartialOrder ℝ] => fun P : Matrix (Fin 2) (Fin 2) ℝ =>
    (P.PosDef, #[P.PosDef]))) 1 false
  assertDomain (← `(fun n : Nat => fun P : Matrix (Fin n) (Fin n) ℝ =>
    (P.PosDef, #[(@HSub.hSub (Matrix (Fin n) (Fin n) ℝ)
      (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)
      ⟨fun _ _ => 1⟩ P ((1 : ℝ) • 1)).PosSemidef]))) 1 false
  assertDomain (← `(fun n : Nat => fun P : Matrix (Fin n) (Fin n) ℝ =>
    (P.PosDef, #[(P - @HSMul.hSMul ℝ (Matrix (Fin n) (Fin n) ℝ)
      (Matrix (Fin n) (Fin n) ℝ) ⟨fun _ _ => 0⟩ 1 1).PosSemidef]))) 1 false
  assertDomain (← `(fun n : Nat => fun P : Matrix (Fin n) (Fin n) ℝ =>
    (P.PosDef, #[(P - @HSMul.hSMul ℝ (Matrix (Fin n) (Fin n) ℝ)
      (Matrix (Fin n) (Fin n) ℝ) ⟨fun _ A => A⟩ 1 1).PosSemidef]))) 1 false
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef,
      #[(@HSub.hSub (SymmMatrix n) (SymmMatrix n) (SymmMatrix n)
        ⟨fun _ _ => 0⟩ P (2 • SymmMatrix.ofMatrix 1 Matrix.isSymm_one)) ∈ PSD n])))
    1 false
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef,
      #[(P - @HSMul.hSMul ℝ (SymmMatrix n) (SymmMatrix n)
        ⟨fun _ _ => 0⟩ 2 (SymmMatrix.ofMatrix 1 Matrix.isSymm_one)) ∈ PSD n])))
    1 false
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef,
      #[(@HSub.hSub (SymmMatrix n) (SymmMatrix n) (SymmMatrix n)
        ⟨fun Q _ => Q - (2 : ℝ) • SymmMatrix.ofMatrix 1 Matrix.isSymm_one⟩
        P (SymmMatrix.ofMatrix 1 Matrix.isSymm_one)) ∈ PSD n]))) 1 false
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef,
      #[(P - @HSMul.hSMul ℝ (SymmMatrix n) (SymmMatrix n)
        ⟨fun _ Q => (2 : ℝ) • Q⟩ 1
        (SymmMatrix.ofMatrix 1 Matrix.isSymm_one)) ∈ PSD n]))) 1 false
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef,
      #[(@HSub.hSub ℝ ℝ (SymmMatrix n) ⟨fun _ _ => 0⟩ 0 0) ∈ PSD n]))) 1 false
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef,
      #[(P - @HSMul.hSMul Nat (SymmMatrix n) (SymmMatrix n)
        ⟨fun _ Q => Q⟩ 2 (SymmMatrix.ofMatrix 1 Matrix.isSymm_one)) ∈ PSD n]))) 1 false
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef,
      #[(@HSub.hSub ℝ ℝ (SymmMatrix n) ⟨fun _ _ => 0⟩ 0 0) ∈ PSD n,
        P.toMatrix.PosDef]))) 1
  assertDomain (← `(fun n : Nat => fun P : SymmMatrix n =>
    (P.toMatrix.PosDef,
      #[(P - @HSMul.hSMul Nat (SymmMatrix n) (SymmMatrix n)
        ⟨fun _ Q => Q⟩ 2 (SymmMatrix.ofMatrix 1 Matrix.isSymm_one)) ∈ PSD n,
        P.toMatrix.PosDef]))) 1

/-! Incomplete proofs cannot establish domain conditions. Assumptions about the
selected constraint cannot justify its own replacement. -/

run_cmd liftTermElabM do
  let expression ← elaborate (← `(fun P : Matrix (Fin 2) (Fin 2) ℝ => P.PosDef))
  lambdaTelescope expression fun points goal => do
    let point := points[0]!
    let truth := Lean.mkConst ``True.intro
    withLocalDeclD `selectedRow goal fun _ =>
      checkDomain point goal #[] truth false
    let universal ← mkForallFVars points goal
    let independentHole ← mkFreshExprMVar universal
    withLetDecl `unfinishedDomain universal independentHole fun _ =>
      checkDomain point goal #[] truth false
    if ← independentHole.mvarId!.isAssigned then
      throwError "assigned an independent domain proof hole"
    let independentSorry ← mkSorry universal true
    withLetDecl `placeholderDomain universal independentSorry fun _ =>
      checkDomain point goal #[] truth false
    let retainedHole ← mkFreshExprMVar goal
    checkDomain point goal #[goal] retainedHole false
    withLetDecl `unfinishedRetained goal retainedHole fun proof =>
      checkDomain point goal #[goal] proof false
    if ← retainedHole.mvarId!.isAssigned then
      throwError "assigned a retained domain proof hole"
    let retainedSorry ← mkSorry goal true
    checkDomain point goal #[goal] retainedSorry false
    withLetDecl `placeholderRetained goal retainedSorry fun proof =>
      checkDomain point goal #[goal] proof false
    let matrixHole ← mkFreshExprMVar (← inferType point)
    let unfinishedGoal ← mkAppM ``Matrix.PosDef #[matrixHole]
    checkDomain point unfinishedGoal #[] truth false
    if ← matrixHole.mvarId!.isAssigned then
      throwError "assigned a matrix-expression hole"
    let arguments := goal.getAppArgs
    for index in #[3, 4] do
      withLocalDeclD `customScalarInstance (← inferType arguments[index]!) fun binding => do
        let customGoal := mkAppN goal.getAppFn (arguments.set! index binding)
        withLocalDeclD `customDomain customGoal fun proof =>
          checkDomain point goal #[customGoal] proof false
    let instanceHole ← mkFreshExprMVar (← inferType arguments[3]!)
    let unfinishedInstanceGoal := mkAppN goal.getAppFn (arguments.set! 3 instanceHole)
    checkDomain point unfinishedInstanceGoal #[] truth false
    withLetDecl `unfinishedOrder (← inferType instanceHole) instanceHole fun binding => do
      let hiddenGoal := mkAppN goal.getAppFn (arguments.set! 3 binding)
      checkDomain point hiddenGoal #[] truth false
    if ← instanceHole.mvarId!.isAssigned then
      throwError "assigned a scalar-order instance hole"

end MorewTest.Conic.MatrixDomain
