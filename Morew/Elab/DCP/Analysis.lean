/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Rules
public meta import Morew.Elab.DCP.Context
public meta import Morew.Elab.DCP.Match
public meta import Morew.Elab.DCP.Atoms
public meta import Morew.Elab.DCP.Evidence
public meta import Morew.Elab.Affine
public meta import Morew.Elab.Finite
public meta import Morew.Elab.DCP.Normalize
public meta import Morew.Elab.RealOrder
public meta import Morew.Elab.DCP.Support
public meta import Morew.Elab.DCP.Certificate

/-! Analyze typed nodes on a fixed domain. Each rule consumes child summaries
and returns a certificate construction and its checked ranges. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

open Check

private meta def retainEvidenceFailure (earlier? : Option Expr.Error)
    (action : CheckM α) : CheckM α :=
  tryCatchThe Expr.Error action fun error =>
    throwThe Expr.Error (preferEvidenceFailure error (earlier?.getD error))

-- Only an unsolved domain obligation can justify looking for more bounds.
-- Reuse summaries of children without pending alternatives across the retry.
private meta def checkInputs (ctx : Check.Context) (domain : Expr)
    (domainProof : OutputRanges → CheckM Expr) (derive : Check.Context → CheckM (α × OutputRanges)) :
    CheckM (α × OutputRanges × Expr) := do
  let mut request := if domain.isAppOf ``Set.univ then ctx else ctx.withRanges
  let (cert, initial) ← derive request
  let mut ranges := initial
  while ranges.pending do
    match ← liftM (m := MetaM) (domainProof ranges).run with
    | .ok proof => return (cert, ranges, proof)
    | .error error =>
      if ← ctx.session.exhausted then throwThe Expr.Error error
      request := request.moreRanges
      ranges := (← derive request).2
  return (cert, ranges, ← domainProof ranges)

/-- Compute the summary requested by the parent. Only explicit selection
restricts the applicable atoms. -/
meta partial def analyze (ctx : Check.Context) (point original : Expr) (required : Curvature)
    (selection? : Option AtomSelection := none) : CheckM Result := do
  let node ← ctx.node point original
  unless ← isDefEq node.type q(ℝ) do reject original "expected a real expression"
  let body := node.body
  ctx.memoize body required selection? <| ctx.session.withActive body required do
    tryCatchThe Expr.Error (summarize ctx point body required selection?) fun error =>
      throwThe Expr.Error (clearArgumentFailure error)
where
  summarize (ctx : Check.Context) (point body : Expr) (required : Curvature)
      (selection? : Option AtomSelection) : CheckM Result := do
    if let .letE name type value rest _ := body then
      if (← Expr.depends point type) || (← Expr.depends point value) then
        return ← analyze ctx point (rest.instantiate1 value) required selection?
      return ← withLetDecl name type value fun binding => do
        let child ← analyze (← ctx.enterBinder) point (rest.instantiate1 binding) required selection?
        let close := fun e => mkLetFVars #[binding] e (generalizeNondepLet := false)
        return {
          derivation := ← deferProof do close (← child.derivation.build)
          ranges := ← child.ranges.closeLet close }
    if let some selection := selection? then
      let app ← matchAtom ctx point body selection
      return ← compose ctx point body required app
    -- Fixed expressions have a constant certificate independently of any
    -- atom. A matching atom can still certify a range used by the parent.
    let constant? ← if ← Expr.depends point body then pure none else do
      let certificate := application ``Morew.DCP.Derivation.const
        #[.inl ctx.domain.convexity, .inl body]
      pure (some (← finish ctx point body certificate required))

    if let some derivation := constant? then
      if ctx.rangeLimit == 0 then return { derivation }
    -- In stable declaration order, use the first applicable curvature proof.
    -- A later variant can supply a bound absent from that proof.
    let mut chosen? : Option Result := constant?.map fun derivation => { derivation }
    let mut matchError? : Option Expr.Error := none
    let mut failure? : Option Expr.Error := none
    let candidates ← Registry.candidateEntries body (some point)
    let mut successes := 0
    for entry in candidates, i in [:candidates.size] do
      let result ← attempt ctx body do
        let matched ← liftM (m := MetaM) <|
          (matchAtom ctx point body (.declaration entry.declaration)).run
        match matched with
        | .error error => return Except.error error
        | .ok app =>
          if let some derivation := constant? then
            let source ← mkLambdaFVars #[point] app.argument
            let ranges ← outputRanges ctx point body source app
              (fixedInputs := fun ctx => fixedInputRanges ctx point app.argument)
            return .ok { derivation, ranges }
          return .ok (← compose ctx point body required app)
      match result with
      | .ok (.ok summary) =>
        if ctx.rangeLimit == 0 then return summary
        let first := chosen?.getD summary
        let ranges := if successes == 0 then summary.ranges else first.ranges.join summary.ranges
        successes := successes + 1
        let stop := successes ≥ ctx.rangeLimit
        let pending := ranges.pending || (stop && i + 1 < candidates.size)
        chosen? := some { first with ranges := { ranges with pending } }
        if stop then break
      | .error error =>
        failure? := some (preferEvidenceFailure (failure?.getD error) error)
      | .ok (.error error) =>
        let error ← if let some curvature := entry.curvature? then do
            if (← weakening? curvature required).isNone then pure (markConstantInputPremise error)
            else pure error
          else pure error
        matchError? := some (preferEvidenceFailure (matchError?.getD error) error)
    if let some summary := chosen? then
      -- An affine input can bypass coordinate composition. The sign of a
      -- minimum or maximum still depends on the ranges of fixed operands.
      let extremum := body.isAppOfArity ``Min.min 4 || body.isAppOfArity ``Max.max 4
      if constant?.isNone && !extremum then return summary
      let ranges ← structuralRanges ctx point body
      return { summary with ranges := summary.ranges.join ranges }
    match ← attempt ctx body (arithmetic ctx point body required) with
    | .ok result => return result
    | .error error =>
      let primary := failure?.orElse fun _ => matchError?
      let error := markOperandFailure body error
      throwThe Expr.Error (preferEvidenceFailure (primary.getD error) error)

  -- Keep explicitly supplied coordinates and indexed families symbolic.
  -- No index is enumerated to infer a fixed atom's input domain.
  fixedInputRanges (ctx : Check.Context) (point argument : Expr) : CheckM OutputRanges := do
    if let .lam name index value info := argument then
      unless value.hasLooseBVars do return ← fixedRanges ctx point #[value]
      return ← withLocalDecl name info index fun i => do
        let ranges ← fixedRanges (← ctx.enterBinder) point #[value.instantiate1 i]
        ranges.abstractBinder i
    unless argument.isAppOfArity ``Matrix.vecCons 4 do
      return ← fixedRanges ctx point #[argument]
    let mut operands := #[]
    let mut tail := argument
    while tail.isAppOfArity ``Matrix.vecCons 4 do
      operands := operands.push tail.appFn!.appArg!
      tail := tail.appArg!
    fixedRanges ctx point operands

  fixedRanges (ctx : Check.Context) (point : Expr) (operands : Array Expr) :
      CheckM OutputRanges := do
    let mut ranges : OutputRanges := {}
    for operand in operands do
      let node ← ctx.node point operand
      let operand := node.body
      unless operand.isLet || (operand.isApp && !operand.isAppOf ``OfNat.ofNat) do continue
      unless ← isDefEq node.type q(ℝ) do continue
      let child ← if ← Expr.depends point operand then
          structuralRanges ctx point operand
        else pure (← analyze ctx point operand .constant).ranges
      ranges := ranges.join child
    return ranges

  -- A direct affine proof does not visit the scalar expression graph.
  -- Recover fixed leaves only along edges used by structural sign rules.
  structuralRanges (ctx : Check.Context) (point body : Expr) : CheckM OutputRanges :=
    ctx.memoizeRanges body do
      if let .letE _ _ value rest _ := body then
        return ← fixedRanges ctx point #[rest.instantiate1 value]
      let sum := body.isAppOfArity ``Finset.sum 5
      if sum || body.isAppOfArity ``Finset.sup' 6 || body.isAppOfArity ``Finset.inf' 6 then
        let args := body.getAppArgs
        let index := args[if sum then 0 else 1]!
        let set := args[3]!
        if ← Expr.depends point set then return {}
        return ← withLocalDeclD `i index fun i => do
          let member ← mkAppM ``Membership.mem #[set, i]
          withLocalDeclD `hi member fun hi => do
            let ranges ← fixedRanges (← ctx.enterBinder) point #[mkApp body.appArg! i]
            (← ranges.abstractBinder hi).abstractBinder i
      fixedRanges ctx point (Evidence.Search.signOperands body)

  compose (ctx : Check.Context) (point body : Expr) (required : Curvature)
      (app : Match.Application) : CheckM Result := do
    let source ← mkLambdaFVars #[point] app.argument
    -- Direct and monotone composition may ask for the same input domain.
    -- Retry only when a child supplied different checked range proofs.
    let failures ← IO.mkRef ([] : List (OutputRanges × Expr.Error))
    let domainProof (ranges : OutputRanges) : CheckM Expr := do
      for (previous, error) in ← failures.get do
        if previous.pending == ranges.pending && previous.entries.isEqv ranges.entries (fun a b =>
            a.arity == b.arity && a.proof == b.proof) then
          throwThe Expr.Error error
      tryCatchThe Expr.Error (inputRange ctx source app ranges) fun error => do
        failures.modify ((ranges, error) :: ·)
        throwThe Expr.Error error
    let composeArguments (constantInputs : Bool) : CheckM Result := do
      let inputCurvature := if constantInputs then Curvature.constant else .affine
      let (certificate, ranges, range) ← if ← isDefEq app.inputType (mkConst ``Real) then do
          let (child, ranges, range) ← checkInputs ctx app.domain domainProof fun ctx => do
            let child ← analyze ctx point app.argument inputCurvature
            return (child.derivation, child.ranges)
          let certificate := application (if constantInputs then
            ``Morew.DCP.Derivation.compConstantScalar else ``Morew.DCP.Derivation.compAffineScalar)
            #[.inl app.atom, .inr child, .inl range]
          pure (certificate, ranges, range)
        else do
          let .forallE _ index scalar _ ← whnf app.inputType
            | reject app.argument "expected a scalar or family of real arguments"
          unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
            reject app.argument "expected a family of real arguments"
          let (family, ranges, range) ← checkInputs ctx app.domain domainProof fun ctx =>
            argumentFamily ctx point app.argument index
              (fun _ => pure (curvatureExpr inputCurvature))
          let certificate := application (if constantInputs then
            ``Morew.DCP.Derivation.compConstantArgs else ``Morew.DCP.Derivation.compAffineArgs)
            #[.inl app.atom, .inl ctx.domain.convexity, .inr family, .inl range]
          pure (certificate, ranges, range)
      return {
        derivation := ← finish ctx point body certificate required
        ranges := (← outputRanges ctx point body source app range).join ranges }
    -- Constant inputs can establish stronger curvature than the outer atom.
    unless (← weakening? app.curvature required).isSome do
      return ← tryCatchThe Expr.Error (composeArguments (constantInputs := true)) fun error =>
        retainEvidenceFailure (some error) (rejectCurvature body required app.curvature)
    -- PSD-order comparisons on matrix atoms do not authorize nonlinear composition.
    let input ← whnfHeadPred app.inputType fun type => pure (!type.isAppOf ``Matrix)
    let matrixInput ← if input.isAppOfArity ``Prod 2 then do
        pure (← whnfUntil input.appArg! ``Matrix).isSome
      else pure (input.isAppOf ``Matrix)
    -- Constant outer atoms need only domain evidence; otherwise try exact affine inputs.
    let direct ← attempt ctx body do
      let (certificate, range) ← if app.curvature == .constant then
          let range ← domainProof {}
          let certificate ← mkAppM ``Morew.DCP.Derivation.compConstantOuter
            #[app.atom, source, ctx.domain.convexity, range]
          pure (certificate, range)
        else if (← Normalize.reduce point app.argument) == point then
          let range ← domainProof {}
          let smaller ← withLocalDeclD `x (← inferType point) fun x => do
            let membership ← mkAppM ``Set.Mem #[ctx.domain.domain, x]
            withLocalDeclD `hx membership fun hx => do
              mkLambdaFVars #[x, hx] (mkApp2 range x hx)
          let certificate ← mkAppM ``Morew.DCP.Derivation.restrict
            #[← mkAppM ``Morew.DCP.Derivation.atom #[app.atom], smaller, ctx.domain.convexity]
          pure (certificate, range)
        else
          let composeAffine : Expr → CheckM Expr := fun argument => do
            mkAppM ``Morew.DCP.Derivation.compCertifiedAffine
              #[app.atom, argument, ctx.domain.convexity]
          let composition ← if matrixInput then
              withMatrixAffine ctx source app.argument composeAffine
            else do
              let .ok argument ← liftM (m := MetaM) (affine ctx source)
                | reject app.argument "the atom argument is not affine"
              composeAffine argument
          -- Use the domain of the certified matrix composition verbatim.
          let range ← if matrixInput then
              mapsTo ctx (← inferType composition).bindingDomain! app.argument
            else domainProof {}
          pure (mkApp composition range, range)
      return {
        derivation := ← finish ctx point body ⟨pure certificate⟩ required
        ranges := ← outputRanges ctx point body source app range : Result }
    match direct with
    | .ok result => return result
    | .error directError =>
      if matrixInput then throwThe Expr.Error directError
      -- Monotone composition admits both nonlinear and affine children.
      match ← attempt ctx body (composeMonotone ctx point body source required app domainProof) with
      | .ok result => return result
      | .error error =>
        match ← attempt ctx body (composeArguments (constantInputs := false)) with
        | .ok result => return result
        | .error affineError =>
          throwThe Expr.Error
            (preferEvidenceFailure (preferEvidenceFailure error directError) affineError)

  composeMonotone (ctx : Check.Context) (point body source : Expr) (required : Curvature)
      (app : Match.Application) (domainProof : OutputRanges → CheckM Expr) :
      CheckM Result := do
    let app ← if app.curvature != required && (required == .convex || required == .concave) then do
        let some weakening ← weakening? app.curvature required
          | reject body "incompatible atom curvature"
        pure { app with
          atom := ← mkAppM ``Morew.DCP.Atom.weaken #[app.atom, weakening]
          curvature := required }
      else pure app
    unless app.curvature == .convex || app.curvature == .concave do
      reject app.argument "this atom requires an affine argument"
    let some (relation, monoProof) ← relation? app
      | reject body "monotonicity evidence is unavailable"
    if ← isDefEq app.inputType (mkConst ``Real) then
      let some increasing ← scalarDirection? relation
        | reject app.argument "this scalar atom has no supported monotonicity evidence"
      let childCurvature := if increasing then app.curvature else app.curvature.neg
      let constructor := match app.curvature, increasing with
        | .convex, true => ``Morew.DCP.Derivation.compConvexMonotone
        | .convex, false => ``Morew.DCP.Derivation.compConvexAntitone
        | _, true => ``Morew.DCP.Derivation.compConcaveMonotone
        | _, false => ``Morew.DCP.Derivation.compConcaveAntitone
      let function : Q(ℝ → ℝ) := app.function
      let domain : Q(Set ℝ) := app.domain
      let monoType := if increasing then RealOrder.monotoneOn function domain
        else RealOrder.antitoneOn function domain
      let monoProof ← if increasing then pure monoProof else do
        withLocalDeclD `a (mkConst ``Real) fun a => do
        let a : Q(ℝ) := a
        let haType ← mkAppM ``Membership.mem #[app.domain, a]
        withLocalDeclD `ha haType fun ha => do
        withLocalDeclD `b (mkConst ``Real) fun b => do
        let b : Q(ℝ) := b
        let hbType ← mkAppM ``Membership.mem #[app.domain, b]
        withLocalDeclD `hb hbType fun hb => do
        withLocalDeclD `h (RealOrder.le a b) fun h =>
          mkLambdaFVars #[a, ha, b, hb, h] (mkAppN monoProof #[b, hb, a, ha, h])
      unless ← isDefEq (← inferType monoProof) monoType do
        reject body "monotonicity evidence does not prove the required scalar relation"
      let (child, ranges, range) ← checkInputs ctx app.domain domainProof fun ctx => do
        let child ← analyze ctx point app.argument childCurvature
        return (child.derivation, child.ranges)
      let result := application constructor
        #[.inl app.atom, .inr child, .inl range, .inl monoProof]
      return {
        derivation := ← finish ctx point body result required
        ranges := (← outputRanges ctx point body source app range).join ranges }
    let input ← whnf app.inputType
    if input.isAppOfArity ``Prod 2 && app.curvature == .convex then
      unless ← isDefEq input.appArg! (mkConst ``Real) do
        reject app.argument "expected a real second argument"
      let monotoneType ← mkAppM ``Morew.DCP.AntitoneRightOn #[app.function, app.domain]
      unless ← isDefEq (← inferType monoProof) monotoneType do
        reject app.argument "expected monotonicity in the second argument with the first fixed"
      let first ← mkProjection app.argument `fst
      let firstSource ← mkLambdaFVars #[point] first
      let denominator ← mkProjection app.argument `snd
      let deriveDenominator (ctx : Check.Context) : CheckM Result :=
        tryCatchThe Expr.Error (analyze ctx point denominator .concave) fun error =>
          throwThe Expr.Error (argumentFailure 1 error)
      let first ← match ← liftM (m := MetaM) (affine ctx firstSource) with
        | .ok certificate => pure certificate
        | .error _ =>
          -- Only these matched templates identify their numerator with the
          -- squared norm. Reify the norm once, without retrying the quotient.
          let adapter ← match app.atom.getAppFn.constName? with
            | some ``Morew.DCP.Atoms.sumSquaresDiv => pure ``Morew.DCP.Derivation.compSumSquaresDiv
            | some ``Morew.DCP.Atoms.dotProductSelfDiv =>
              pure ``Morew.DCP.Derivation.compDotProductSelfDiv
            | _ => reject first "the first argument is not affine"
          let normSource ← mkAppM ``Morew.Fn.norm2 #[first]
          let ((norm, second), ranges, range) ← checkInputs ctx app.domain domainProof
            fun ctx => do
              let norm ← analyze ctx point normSource .convex
              let second ← deriveDenominator ctx
              return ((norm.derivation, second.derivation), norm.ranges.join second.ranges)
          let secondSource ← mkLambdaFVars #[point] denominator
          let result := application adapter #[.inl firstSource, .inl secondSource,
            .inr norm, .inr second, .inl range]
          return {
            derivation := ← finish ctx point body result required
            ranges := (← outputRanges ctx point body source app range).join ranges }
      let (second, ranges, range) ← checkInputs ctx app.domain domainProof fun ctx => do
        let second ← deriveDenominator ctx
        return (second.derivation, second.ranges)
      let result := application ``Morew.DCP.Derivation.compCertifiedProdAntitone
        #[.inl app.atom, .inl first, .inr second, .inl range, .inl monoProof]
      return {
        derivation := ← finish ctx point body result required
        ranges := (← outputRanges ctx point body source app range).join ranges }
    let .forallE _ index scalar _ := input | reject app.argument "unsupported nonlinear argument space"
    unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
      reject app.argument "expected a family of real arguments"
    if app.curvature == .convex then
      let monotoneType ← mkAppM ``Morew.DCP.MonotoneAbsArgsOn #[app.function]
      if ← isDefEq (← inferType monoProof) monotoneType then
        let magnitudes ← withLocalDeclD `i index fun i => do
          let value : Q(ℝ) := mkApp app.argument i
          mkLambdaFVars #[i] q(|$value|)
        let (family, ranges, range) ← checkInputs ctx app.domain domainProof fun ctx =>
          argumentFamily ctx point magnitudes index (fun _ => pure (curvatureExpr .convex))
        let result := application ``Morew.DCP.Derivation.compAbsArgsConvex
          #[.inl app.atom, .inl ctx.domain.convexity, .inr family, .inl monoProof]
        return {
          derivation := ← finish ctx point body result required
          ranges := (← outputRanges ctx point body source app range).join ranges }
    let some directions ← argsDirections? relation index
      | reject body "no supported coordinate monotonicity evidence"
    let (family, ranges, range) ← checkInputs ctx app.domain domainProof fun ctx =>
      argumentFamily ctx point app.argument index (fun i =>
        mkAppM (if app.curvature == .convex then
          ``Morew.DCP.Monotonicity.convexInput else ``Morew.DCP.Monotonicity.concaveInput)
          #[mkApp directions i])
    let result := application (if app.curvature == .convex then
      ``Morew.DCP.Derivation.compArgsConvex else ``Morew.DCP.Derivation.compArgsConcave)
      #[.inl app.atom, .inl directions, .inl ctx.domain.convexity,
        .inr family, .inl range, .inl monoProof]
    return {
      derivation := ← finish ctx point body result required
      ranges := (← outputRanges ctx point body source app range).join ranges }

  argumentFamily (ctx : Check.Context) (point argument index : Expr)
      (required : Expr → MetaM Expr) : CheckM (Certificate × OutputRanges) := do
    let motiveAt (i : Expr) : MetaM Expr := do
      let curvature ← required i
      let function ← mkLambdaFVars #[point] (mkApp argument i)
      mkAppM ``Morew.DCP.Derivation #[ctx.domain.domain, curvature, function]
    indexedFamily ctx argument index motiveAt fun ctx i => do
      let some curvature := Normalize.curvature? (← whnf (← required i))
        | reject argument "unresolved coordinate direction"
      let child ← analyze ctx point (mkApp argument i) curvature
      return (child.derivation, child.ranges)

  indexedFamily (ctx : Check.Context) (argument index : Expr) (motiveAt : Expr → MetaM Expr)
      (deriveAt : Check.Context → Expr → CheckM (Certificate × OutputRanges)) :
      CheckM (Certificate × OutputRanges) := do
    let (symbolic, uniform) ← withLocalDeclD `i index fun i => do
      let result ← attempt ctx argument do
        let (derivation, ranges) ← deriveAt (← ctx.enterBinder) i
        return (← abstractProof i derivation, ← ranges.abstractBinder i)
      return (i, result)
    match uniform with
      | .ok result => return result
      | .error error =>
        let indexShape ← whnf index
        unless indexShape.isAppOfArity ``Fin 1 do throwThe Expr.Error error
        let some n ← getNatValue? (← whnf indexShape.getAppArgs[0]!) | throwThe Expr.Error error
        tick ctx argument
        let mut values := #[]
        let mut ranges : OutputRanges := {}
        for k in [:n] do
          tick ctx argument
          let i ← mkAppM ``Fin.ofNat #[mkNatLit n, mkNatLit k]
          let (derivation, childRanges) ← tryCatchThe Expr.Error (deriveAt ctx i) fun specialized => do
            -- A symbolic failure on one operand can disappear at a concrete index.
            let failure := if error.expression.replaceFVar symbolic i != specialized.expression then
                specialized
              else preferUniformEvidenceFailure error specialized
            throwThe Expr.Error (argumentFailure k failure)
          values := values.push derivation
          ranges := ranges.join childRanges
        let familyType ← withLocalDeclD `i index fun i => do
          mkLambdaFVars #[i] (← motiveAt i)
        let proof ← deferProof do mkFiniteFamily familyType (← values.mapM (·.build))
        return (proof, ranges)

  arithmetic (ctx : Check.Context) (point body : Expr) (required : Curvature) : CheckM Result := do
    let args := body.getAppArgs
    let head := body.getAppFn.constName?
    let compound := ((head == some ``HAdd.hAdd || head == some ``HSub.hSub) && args.size == 6) ||
      (head == some ``Neg.neg && args.size == 3)
    if required != .constant && !compound then
      let source ← mkLambdaFVars #[point] body
      if let .ok certificate ← liftM (m := MetaM) (affine ctx source) then
        let certificate := application ``Morew.DCP.Derivation.ofAffine
          #[.inl certificate, .inl ctx.domain.convexity]
        return { derivation := ← finish ctx point body certificate required
                 ranges := ← structuralRanges ctx point body }
    if head == some ``Neg.neg && args.size == 3 then
      let value : Q(ℝ) := args[2]!
      unless (← Expr.operationPrefixMismatch? body q(-$value) 1).isNone do
        reject body "unsupported negation instance"
      let child ← analyze ctx point args[2]! required.neg
      let result := application ``Morew.DCP.Derivation.neg
        #[.inr child.derivation]
      return { child with
        derivation := ← finish ctx point body result required (some 1) }
    if (head == some ``HAdd.hAdd || head == some ``HSub.hSub) && args.size == 6 then
      let left : Q(ℝ) := args[4]!
      let right : Q(ℝ) := args[5]!
      let expected := if head == some ``HSub.hSub then q($left - $right) else q($left + $right)
      unless (← Expr.operationPrefixMismatch? body expected 2).isNone do
        reject body "unsupported addition or subtraction instance"
      let left ← analyze ctx point args[4]! required
      let right ← analyze ctx point args[5]!
        (if head == some ``HSub.hSub then required.neg else required)
      let result := application (if head == some ``HSub.hSub then ``Morew.DCP.Derivation.sub
        else ``Morew.DCP.Derivation.add)
        #[.inr left.derivation, .inr right.derivation]
      return {
        derivation := ← finish ctx point body result required (some 2)
        ranges := left.ranges.join right.ranges }
    if (head == some ``HMul.hMul || head == some ``HSMul.hSMul || head == some ``HDiv.hDiv) &&
        args.size == 6 then
      let left : Q(ℝ) := args[4]!
      let right : Q(ℝ) := args[5]!
      let expected := if head == some ``HMul.hMul then q($left * $right)
        else if head == some ``HDiv.hDiv then q($left / $right) else q($left • $right)
      unless (← Expr.operationPrefixMismatch? body expected 2).isNone do
        reject body "unsupported multiplication or division instance"
      let leftIndependent := !(← Expr.depends point args[4]!)
      let rightIndependent := !(← Expr.depends point args[5]!)
      let division := head == some ``HDiv.hDiv
      unless (division && rightIndependent) || (!division && (leftIndependent || rightIndependent)) do
        reject body "multiplication requires an independent scalar coefficient"
      let coefficient : Q(ℝ) := if division then args[5]!
        else if leftIndependent then args[4]! else args[5]!
      let value := if division || !leftIndependent then args[4]! else args[5]!
      let scalar : Q(ℝ) := if division then q($coefficient⁻¹) else coefficient
      let signGoal (nonnegative : Bool) :=
        if nonnegative then RealOrder.le q(0) scalar else RealOrder.le scalar q(0)
      let scaled : CheckM (Result × Certificate × OutputRanges) := do
        let mut failure? : Option Expr.Error := none
        let mut signLimit? : Option (Expr × Evidence.Failure) := none
        let mut request := ctx.withRanges
        let mut ranges ← fixedRanges request point #[coefficient]
        repeat
          let facts := ranges.independentProofs
          -- Zero has both signs; a failed child check must leave the other rule available.
          for nonnegative in #[true, false] do
            let goal := signGoal nonnegative
            let signed ← attempt ctx body do
              match ← proveEvidence ctx goal facts (deferSplits := ranges.pending) with
              | .error failure => return Except.error failure
              | .ok sign =>
                let child ← analyze ctx point value (if nonnegative then required else required.neg)
                let result := application (if nonnegative then ``Morew.DCP.Derivation.smulNonneg
                  else ``Morew.DCP.Derivation.smulNonpos)
                  #[.inr child.derivation, .inl scalar, .inl sign]
                return .ok (child, result, ranges)
            match signed with
            | .ok (.ok result) => return result
            | .ok (.error failure) =>
              if failure != .unavailable && signLimit?.isNone then signLimit? := some (goal, failure)
            | .error error =>
              if failure?.isNone then failure? := some error
          if !ranges.pending || (← ctx.session.exhausted) then break
          request := request.moreRanges
          ranges ← fixedRanges request point #[coefficient]
        if let some error := failure? then throwThe Expr.Error error
        let curvature := if required == .constant then Curvature.constant else .affine
        let child ← tryCatchThe Expr.Error (analyze ctx point value curvature) fun error => do
          unless required == .convex || required == .concave do throwThe Expr.Error error
          let reason := m!"missing scalar sign evidence for {body}. \
            Supply evidence of {signGoal true} or {signGoal false}."
          let reason := match signLimit? with
            | none => reason
            | some (goal, failure) =>
              reason ++ m!"\nDCP analysis {ctx.session.evidenceFailure failure} while proving {goal}."
          throwThe Expr.Error (preferEvidenceFailure error (← scalarSignFailure body reason))
        let result := application (if required == .constant then ``Morew.DCP.Derivation.smulConstant
          else ``Morew.DCP.Derivation.smulAffine)
          #[.inr child.derivation, .inl scalar]
        pure (child, result, ranges)
      let (child, result, ranges) ← scaled
      -- Transport multiplication orientation and total division by a fixed scalar.
      let sourceFunction ← mkLambdaFVars #[point] (← mkAppM ``HSMul.hSMul #[scalar, value])
      let equality ← withLocalDeclD `x (← inferType point) fun x => do
        let original := body.replaceFVar point x
        let produced ← Expr.reduceStructure (mkApp sourceFunction x)
        let proof ← if division then
            let v : Q(ℝ) := value.replaceFVar point x
            let inverseProduct ← mkAppM ``mul_comm #[scalar, v]
            let divide ← mkAppM ``div_eq_mul_inv #[v, coefficient]
            mkAppM ``Eq.trans #[inverseProduct, ← mkAppM ``Eq.symm #[divide]]
          else if !leftIndependent then mkAppM ``mul_comm #[scalar, value.replaceFVar point x]
          else mkEqRefl produced
        unless ← isDefEq (← inferType proof) (← mkEq produced original) do
          throwError "unsupported multiplication or division instance"
        mkLambdaFVars #[x] proof
      let result := application ``Morew.DCP.Derivation.transport #[.inr result, .inl equality]
      return {
        derivation := ← finish ctx point body result required
        ranges := child.ranges.join ranges }
    if head == some ``Finset.sum && args.size == 5 then
      let set := args[3]!
      let (family, ranges) ← supportFamily ctx point args[0]! set args[4]! required
      let result := application ``Morew.DCP.Derivation.sum
        #[.inl set, .inl ctx.domain.convexity, .inr family]
      return { derivation := ← finish ctx point body result required (some 2), ranges }
    if (head == some ``Finset.sup' || head == some ``Finset.inf') && args.size == 6 then
      let sup := head == some ``Finset.sup'
      let curvature := if sup then Curvature.convex else .concave
      let set := args[3]!
      let nonempty := args[4]!
      let terms := args[5]!
      let expected ← mkAppOptM (if sup then ``Finset.sup' else ``Finset.inf')
        #[some (mkConst ``Real), some args[1]!, none, some set, some nonempty, some terms]
      unless (← Expr.operationPrefixMismatch? body expected 3).isNone do
        reject body "unsupported finite extremum instance"
      unless curvature == required do rejectCurvature body required curvature
      if ← Expr.depends point nonempty then
        reject nonempty "the finite extremum nonemptiness proof depends on a decision"
      let (family, ranges) ← supportFamily ctx point args[1]! set terms curvature
      let result := application
        (if sup then ``Morew.DCP.Derivation.sup' else ``Morew.DCP.Derivation.inf')
        #[.inl set, .inl nonempty, .inl ctx.domain.convexity, .inr family]
      return { derivation := ← finish ctx point body result required (some 3), ranges }
    reject body "unsupported operation or atom"

  supportFamily (ctx : Check.Context) (point index set terms : Expr)
      (required : Curvature) : CheckM (Certificate × OutputRanges) := do
    if ← Expr.depends point set then reject set "the finite index set depends on a decision"
    let membershipAt (i : Expr) : MetaM Expr := mkAppM ``Membership.mem #[set, i]
    let derivationType (i : Expr) : MetaM Expr := do
      let function ← mkLambdaFVars #[point] (mkApp terms i)
      mkAppM ``Morew.DCP.Derivation #[ctx.domain.domain, curvatureExpr required, function]
    let motiveAt (i : Expr) : MetaM Expr := do
      mkArrow (← membershipAt i) (← derivationType i)
    indexedFamily ctx terms index motiveAt fun ctx i => do
      let membership ← membershipAt i
      withLocalDeclD `hi membership fun hi => do
        unless i.isFVar do
          tick ctx membership .evidence
          if let some absent ← proveFinsetMembership? membership (negated := true) then
            let impossible ← mkFalseElim (← derivationType i) (mkApp absent hi)
            return (⟨pure (← mkLambdaFVars #[hi] impossible)⟩, {})
        let child ← analyze (← ctx.enterBinder) point (mkApp terms i) required
        return (← abstractProof hi child.derivation,
          ← child.ranges.abstractBinder hi)


end Morew.Elab.DCP
