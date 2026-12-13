/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Morew.Elab.Finite
public meta import Morew.Elab.DCP.Evidence.Signs

/-! Index propositions and instantiate finite families at observed operands. -/

public meta section

namespace Morew.Elab.DCP.Evidence.Search

open Lean Lean.Meta Qq Comparison

/-- Preserve matrix predicates as whole obligations, including their operation instances. -/
def isMatrixPredicate (type : Expr) : Bool :=
  type.isAppOf ``Matrix.IsSymm || type.isAppOf ``Matrix.PosSemidef || type.isAppOf ``Matrix.PosDef

-- Preprocessing can create auxiliary lemmas. Keep the rules in the same
-- environment as their declarations and respect their export visibility.
private initialize membershipExtension : EnvExtension (Option SimpTheorems × Option SimpTheorems) ←
  registerEnvExtension (pure (none, none)) (asyncMode := .local)

/-- Read membership simplification rules in the current environment and export scope. -/
def membershipContext : MetaM Simp.Context := do
  let environment ← getEnv
  let (internal, exported) := membershipExtension.getState environment
  let exporting := environment.isExporting
  let theorems? := if exporting then exported else internal
  let theorems ← if let some theorems := theorems? then pure theorems
    else do
      let mut theorems : SimpTheorems := {}
      for name in #[``Set.mem_univ, ``Set.mem_setOf_eq, ``Set.mem_inter_iff,
          ``Set.mem_Ioi, ``Set.mem_Iio, ``Set.mem_Ici, ``Set.mem_Iic,
          ``Set.mem_Icc, ``Set.mem_Ico, ``Set.mem_Ioc, ``Set.mem_Ioo, ``Set.mem_pi, ``Finset.mem_coe,
          ``true_implies] do
        theorems ← theorems.addConst name
      let updated := if exporting then (internal, some theorems) else (some theorems, exported)
      modifyEnv fun env => membershipExtension.setState env updated
      pure theorems
  Simp.mkContext (config := { zeta := false, contextual := false })
    (simpTheorems := #[theorems])

/-- Projected certificate domains may not match the membership simp rules.
Expose their predicates without reducing the instances of real comparisons. -/
def reduceMembership (expression : Expr) : MetaM Expr :=
  whnfHeadPred expression fun expression =>
    pure (!(isMatrixPredicate expression || expression.isForall ||
      #[``And, ``Or, ``Not, ``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt,
      ``True, ``False].any expression.isAppOf))

/-- Tell the user which condition needs an independent domain certificate. -/
def missingDomainEvidence (obligation : MessageData) (supplied : Bool) : MessageData :=
  let message := m!"missing domain evidence: {obligation}\n\n"
  if supplied then
    message ++ m!"DCP could not establish this condition from the supplied evaluation domain and guards."
  else
    message ++ m!"Automatic domain inference could not establish this condition.\n\n\
      Supply a certified evaluation domain with\n  dcp (domain := ...)"

private def exposeMembership? (proof type : Expr) : MetaM (Option Expr) := do
  unless type.isAppOf ``Membership.mem do return none
  let simplified ← simp type (← membershipContext)
  if simplified.1.expr != type then return some (← simplified.1.mkEqMP proof)
  let reduced ← reduceMembership type
  if reduced != type then return some (← mkAppOptM ``id #[some reduced, some proof])
  return none

private def support (type : Expr) : Bool :=
  type.isAppOfArity ``Membership.mem 5 && type.getAppArgs[1]!.isAppOfArity ``Finset 1

private def headKey (type : Expr) : Name :=
  match type.consumeMData with
  | .forallE _ _ body _ => if body.isConstOf ``False then ``Ne else `forall
  | t => if t.isAppOf ``Not then ``Ne else t.getAppFn.constName?.getD .anonymous

private def Facts.insert (index : Facts) (type proof : Expr) (parameters : Array Expr) :
    MetaM Facts := do
  let template : ScopedTemplate :=
    { proof := ← mkLambdaFVars parameters proof, arity := parameters.size }
  let key := headKey type
  let previous := index.templates[key]?.getD #[]
  return { index with templates := index.templates.insert key (previous.push template) }

/-- Separate applications from their projections, including (x i).1.
The key retains the component, and the tuple retains the original typed indices. -/
partial def familyView (term : Expr) : Expr × Array Expr :=
  match term.getAppFn with
  | .proj name idx base =>
    let (head, indices) := familyView base
    (.proj name idx head, indices ++ term.getAppArgs)
  | head => (head, term.getAppArgs)

/-- A discovery key shared by local comparisons and admitted guards.
Only original, typed terms are used to specialize proof templates. -/
def linkKey (term : Expr) : Expr :=
  let (head, indices) := familyView (comparisonTermKey term)
  mkAppN head indices

/-- Use only fixed operands and family heads independent of the bound coordinates. -/
def comparisonOperands (comparison : Expr) (parameters : Array Expr)
    (key : Expr → Expr) : MetaM Operands := do
  let mut terms := #[]
  let mut families := #[]
  for term in ← connectedTerms comparison do
    if parameters.any (fun i => term.containsFVar i.fvarId!) then
      let head := (familyView term).1
      unless parameters.any (fun i => head.containsFVar i.fvarId!) do
        families := families.push (key head)
    else
      terms := terms.push (key term)
  return { terms, families }

/-- Record every comparison before looking up any of its neighbors. -/
def OperandIndex.push (index : OperandIndex α) (row : Operands) (value : α) : OperandIndex α := Id.run do
  let position := index.rows.size
  let mut occurrences := index.occurrences
  for term in row.terms do
    occurrences := occurrences.insert term ((occurrences[term]?.getD #[]).push position)
  let mut families := index.families
  for head in row.families do
    families := families.insert head ((families[head]?.getD #[]).push position)
  return { rows := index.rows.push (row, value), occurrences, families }

/-- Follow fixed terms and transfer observed coordinate tuples across related
families. The keys select candidates only. Proofs use the original typed operands. -/
def OperandIndex.connected [Inhabited α] (index : OperandIndex α) (roots : Array Expr)
    (neighbors : Expr → Array Expr := fun _ => #[]) : MetaM (Array Nat) := do
  let mut pending := roots
  let mut visited : Std.HashSet Nat := {}
  let mut seen : ExprSet := {}
  let mut selected := #[]
  let mut cursor := 0
  while let some term := pending[cursor]? do
    cursor := cursor + 1
    if seen.contains term then continue
    seen := seen.insert term
    Core.checkSystem "DCP comparison selection"
    pending := pending ++ neighbors term
    let ground := index.occurrences[term]?.getD #[]
    let templates := index.families[term.getAppFn]?.getD #[]
    if term.isApp then
      for position in templates do
        for head in index.rows[position]!.1.families do
          let other := mkAppN head term.getAppArgs
          unless seen.contains other do pending := pending.push other
    for position in ground ++ templates do
      if visited.contains position then continue
      visited := visited.insert position
      selected := selected.push position
      let row := index.rows[position]!.1
      pending := pending ++ row.terms ++ row.families
  return selected.qsort (· < ·)

/-- A pointwise vector bound supplies exactly its coordinate comparisons.
Check the whole proposition so a local order instance cannot change the rule. -/
def vectorBound? (type : Expr) : MetaM (Option Expr) := do
  let reversed := type.isAppOfArity ``GE.ge 4
  unless reversed || type.isAppOfArity ``LE.le 4 do return none
  let args := type.getAppArgs
  let .forallE _ index target _ ← whnf args[0]! | return none
  unless (← whnf index).isAppOfArity ``Fin 1 && !target.hasLooseBVars &&
      (← isDefEq target q(ℝ)) do return none
  let expected ← withLocalDeclD `i index fun i => do
    let left : Q(ℝ) := mkApp args[if reversed then 3 else 2]! i
    let right : Q(ℝ) := mkApp args[if reversed then 2 else 3]! i
    mkForallFVars #[i] (RealOrder.le left right)
  return if ← isDefEq type expected then some expected else none

/-- Unfold predicate aliases consistently on facts and goals. Stop before
reducing the operation so its instances remain available for validation. -/
def predicateShape (type : Expr) : MetaM Expr := do
  withReducible <| whnfHeadPred (← Expr.reduceStructure type) fun t =>
    pure (!t.isForall && !isMatrixPredicate t &&
      !#[``And, ``Eq, ``Ne, ``Not, ``Set.MapsTo, ``Membership.mem,
        ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].any t.isAppOf)

/-- Split conjunctions once, retaining the actual proof and support binders.
No implication other than a finite-support premise is used as a rule. -/
partial def Facts.add (index : Facts) (proof : Expr) (parameters : Array Expr := #[]) :
    SearchM Facts := do
  let type ← inferType proof
  if parameters.isEmpty && index.exact.contains type then return index
  unless ← spend do return index
  let index := if parameters.isEmpty then { index with exact := index.exact.insert type proof }
    else index
  let shape ← predicateShape type
  if parameters.isEmpty && shape != type && index.exact.contains shape then return index
  let proof ← if shape == type then pure proof else mkAppOptM ``id #[some shape, some proof]
  let index := if parameters.isEmpty && shape != type then
      { index with exact := index.exact.insert shape proof }
    else index
  if shape.isAppOfArity ``Set.MapsTo 5 then return ← index.insert shape proof parameters
  if let some cmp ← realComparison? shape then
    let normalized ← normalizeComparisonOperands cmp spend
    let proof ← mkAppOptM ``id #[some normalized, some proof]
    let operands ← comparisonOperands normalized parameters linkKey
    let template := { proof := ← mkLambdaFVars parameters proof, arity := parameters.size }
    return { index with
      exact := if parameters.isEmpty then index.exact.insert normalized proof else index.exact
      comparisons := index.comparisons.push operands template }
  if let some bound ← vectorBound? shape then
    return ← index.add (← mkAppOptM ``id #[some bound, some proof]) parameters
  if isMatrixPredicate shape then return ← index.insert shape proof parameters
  if support shape then
    return if parameters.isEmpty then { index with memberships := index.memberships.push proof }
      else index
  if let some exposed ← exposeMembership? proof shape then
    return ← index.add exposed parameters
  if shape.isAppOfArity ``And 2 then
    let left ← index.add (← mkAppM ``And.left #[proof]) parameters
    return ← left.add (← mkAppM ``And.right #[proof]) parameters
  if let .forallE name domain body info := shape then
    let allowed ← if ← isProp domain then
        support <$> withReducible (whnfHeadPred domain fun t => pure (!support t))
      else pure true
    if allowed then
      return ← withLocalDecl name info domain fun argument =>
        index.add (mkApp proof argument) (parameters.push argument)
    unless body.isConstOf ``False do return index
  let shape ← reduceLinearCoordinates shape spend
  index.insert shape (← mkAppOptM ``id #[some shape, some proof]) parameters

/-- Collect the independent parameter facts once for this evaluation. -/
def collectFacts (supplied : Array Expr) : SearchM Facts := do
  let mut index : Facts := {}
  for proof in supplied do index ← index.add proof
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail || index.exact.contains declaration.type then continue
    let proof ←
      if declaration.type.isAppOfArity ``Fact 1 then
        mkAppOptM ``Fact.out #[some declaration.type.appArg!, some declaration.toExpr]
      else if ← isProp declaration.type then pure declaration.toExpr
      else continue
    if ← Morew.Elab.Evidence.complete proof then index ← index.add proof
  return index

/-- Open a template without sharing assignments between specializations. -/
def ScopedTemplate.openFact (template : ScopedTemplate) : MetaM ScopedFact := do
  let (pending, _, _) ← lambdaMetaTelescope template.proof (some template.arity)
  return { proof := template.proof.beta pending, pending }

/-- Match only a complete support proposition. An unassigned coordinate without
a corresponding membership is never guessed from the local context. -/
partial def specialize (fact : ScopedFact) (memberships : Array Expr) (i : Nat := 0) :
    SearchM (Array Expr) := do
  let some arg := fact.pending[i]? | do
    let proof ← instantiateMVars fact.proof
    return if proof.hasMVar then #[] else #[proof]
  let arg ← instantiateMVars arg
  if !arg.isMVar then return ← specialize fact memberships (i + 1)
  let premise ← instantiateMVars (← inferType arg)
  unless ← isProp premise do return ← specialize fact memberships (i + 1)
  let premise ← withReducible <| whnfHeadPred premise fun t => pure (!support t)
  unless support premise do return #[]
  if !premise.hasMVar then
    if let some proof ← proveFinsetMembership? premise then
      arg.mvarId!.assign proof
      return ← specialize fact memberships (i + 1)
  let mut result := #[]
  for proof in memberships do
    unless ← spend do break
    let found ← controlAt MetaM fun run => withoutModifyingMCtx <| run do
      unless ← withReducible (isDefEq premise (← inferType proof)) do return #[]
      arg.mvarId!.assign proof
      specialize fact memberships (i + 1)
    result := result ++ found
  return result

-- When a family uses the value of an index in a finset subtype, match that
-- value to an observed coordinate and keep membership as a separate premise.
-- Leave indices used at their original subtype unchanged.
private def matchSupport (fact : ScopedFact) (indices args : Array Expr) : MetaM ScopedFact := do
  let mut pending := fact.pending
  for x in indices, y in args do
    unless x.hasMVar do continue
    let .proj ``Subtype 0 i ← Expr.reduceStructure x (reduceSubtypes := true) | continue
    unless i.isMVar && fact.pending.contains i && !(← i.mvarId!.isAssigned) do continue
    let subtype ← withReducible (whnf (← inferType i))
    if let .proj ``Subtype 0 j ← Expr.reduceStructure y (reduceSubtypes := true) then
      if ← withReducible (isDefEq subtype (← inferType j)) then continue
    unless subtype.isAppOfArity ``Subtype 2 do continue
    let type := subtype.getAppArgs[0]!
    unless ← withReducible (isDefEq type (← inferType y)) do continue
    let predicate := subtype.appArg!
    let premise ← withReducible <| whnfHeadPred (mkApp predicate y) fun e => pure (!support e)
    unless support premise do continue
    let h ← mkFreshExprMVar premise
    let arg ← mkAppOptM ``Subtype.mk #[some type, some predicate, some y, some h]
    i.mvarId!.assign arg
    pending := pending.push h
  return { fact with pending }

/-- Align subtype coordinates with an observed operand. The caller must
still check the full predicate and discharge all support premises. -/
def ScopedFact.matchOperand (fact : ScopedFact) (pattern target : Expr) : MetaM ScopedFact := do
  let pattern ← Expr.reduceStructure pattern
  let target ← Expr.reduceStructure target
  matchSupport fact (familyView pattern).2 (familyView target).2

/-- Exact matching includes quantified matrix predicates and nonzero premises. -/
def Facts.direct? (index : Facts) (goal : Expr) : SearchM (Option Expr) := do
  if let some proof := index.exact[goal]? then return some proof
  let key := headKey goal
  let candidates := index.templates[key]?.getD #[]
  for template in candidates do
    unless ← spend do break
    let result ← controlAt MetaM fun run => withoutModifyingMCtx <| run do
      let fact ← template.openFact
      let type ← inferType fact.proof
      let fact ← if template.arity > 0 && (isMatrixPredicate goal || goal.getAppFn.isProj) &&
          type.isApp && goal.isApp then do
          fact.matchOperand type.appArg! goal.appArg!
        else pure fact
      -- Certified preimages and matrix aliases can contain projections
      -- through a standard affine or linear map.
      let mode := if isMatrixPredicate goal then TransparencyMode.default else .reducible
      unless ← withTransparency mode (isDefEq type goal) do return none
      -- The conclusion must determine every index. A support premise
      -- discharges membership, but cannot select an unrelated coordinate.
      for arg in fact.pending do
        if (← instantiateMVars arg).isMVar && !(← isProp (← inferType arg)) then return none
      return (← specialize fact index.memberships)[0]?
    if result.isSome then return result
  return none

/-- Instantiate at existing typed operands only. Specialized facts cannot
supply new indices, so a reindexing lemma cannot grow its own input. -/
def Facts.atOperands (index : Facts) (goal : Expr) : SearchM (Array Expr) := do
  if index.comparisons.rows.isEmpty then return #[]
  let roots := (← comparisonTargets #[goal]).map linkKey
  let mut result := #[]
  let mut families := #[]
  for position in ← index.comparisons.connected roots do
    let template := index.comparisons.rows[position]!.2
    if template.arity == 0 then result := result.push template.proof
    else families := families.push template
  if families.isEmpty then return result
  let sources := #[goal] ++ (← result.mapM fun e => do inferType e)
  let targets := (← comparisonTargets sources).map fun target => (target, familyView target)
  let mut seen : ExprSet := {}
  for template in families do
    let fact ← template.openFact
    let some cmp ← realComparison? (← inferType fact.proof) | continue
    let patterns ← comparisonTargets #[cmp]
    for pattern in patterns do
      let (head, indices) := familyView pattern
      for (target, other, args) in targets do
        let sameHead := head == other
        let indexed (term : Expr) := term.isFVar || term.isProj
        unless sameHead || (indexed head && indexed other && !indices.isEmpty &&
            indices.size == args.size) do continue
        unless ← spend do return result
        let matches' ← controlAt MetaM fun run => withoutModifyingMCtx <| run do
          let fact ← matchSupport fact indices args
          if sameHead then
            unless ← withReducible (isDefEq pattern target) do return #[]
          else
            -- Transfer only complete observed coordinate tuples across families.
            for x in indices, y in args do
              unless ← withReducible (isDefEq (← inferType x) (← inferType y)) do return #[]
              unless ← withReducible (isDefEq x y) do return #[]
          specialize fact index.memberships
        for proof in matches' do
          let cmp ← normalizeComparisonOperands (← inferType proof) spend
          if seen.contains cmp then continue
          seen := seen.insert cmp
          result := result.push (← mkAppOptM ``id #[some cmp, some proof])
  return result

/-- Project a checked output range at the current decision point. -/
def Facts.withRanges (index : Facts) (point domain h : Expr) (ranges : Array Range) :
    SearchM Facts := do
  let mut index := index
  let hypotheses := (index.templates[``Set.MapsTo]?.getD #[]).map fun t =>
    ({ proof := t.proof, arity := t.arity } : Range)
  for entry in hypotheses ++ ranges do
    unless ← spend do break
    index ← lambdaBoundedTelescope entry.proof entry.arity fun args proof => do
      let type ← Expr.reduceStructure (← inferType proof)
      unless type.isAppOfArity ``Set.MapsTo 5 && (← isDefEq type.getAppArgs[3]! domain) do
        return index
      index.add (mkApp2 proof point h) args
  return index

end Morew.Elab.DCP.Evidence.Search
