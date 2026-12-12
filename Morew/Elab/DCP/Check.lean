/-
Copyright 2026 Hao Zhu
SPDX-License-Identifier: Apache-2.0
-/
module

public import Morew.DCP.Rules
public meta import Morew.Elab.DCP.Check.Context
public meta import Morew.Elab.DCP.Match
public meta import Morew.Elab.DCP.Atoms
public meta import Morew.Elab.DCP.Evidence
public meta import Morew.Elab.Affine
public meta import Morew.Elab.Finite
public meta import Morew.Elab.DCP.Reduction
public meta import Morew.Elab.RealOrder
public meta import Morew.Elab.DCP.Check.Support

/-! Proof-producing DCP expression analysis on a supplied convex domain. -/

public meta section

namespace Morew.Elab.DCP

open Lean Lean.Meta Qq
open Morew.DCP (Curvature)

open Check

private meta structure DeferredAtom where
  entry : Registry.Entry
  matched? : Option MatchedAtom := none
  requiresConstantInputs : Bool := false

private meta def retainEvidenceFailure (earlier? : Option Expr.Error)
    (action : CheckM α) : CheckM α :=
  tryCatchThe Expr.Error action fun error =>
    throwThe Expr.Error (preferEvidenceFailure error (earlier?.getD error))

private meta partial def reify (ctx : Check.Context) (point original : Expr) (required : Curvature)
    (depth : Nat := 0) (selection? : Option AtomSelection := none)
    (expandAfterMatch : Bool := true) : CheckM Result := do
  tick ctx original
  ctx.memoize original required selection? <|
    tryCatchThe Expr.Error (analyze ctx point original required depth selection?) fun error =>
      throwThe Expr.Error (clearArgumentFailure error)
where
  analyze (ctx : Check.Context) (point original : Expr) (required : Curvature)
      (depth : Nat) (selection? : Option AtomSelection) : CheckM Result := do
    ctx.withActive original required do
      let body ← ctx.reduction.reduce point original
      if let .letE name type value rest _ := body then
        -- A decision-dependent alias must stay inside the function's point binder.
        if (← Expr.depends point type) || (← Expr.depends point value) then
          let body ← ctx.reduction.substituteLet type value rest
          return ← reify ctx point body required depth selection?
        -- Certificate types can depend on source bindings, including nondependent `have` lets.
        return ← withLetDecl name type value fun binding => do
          let result ← reify (← ctx.enterBinder) point (rest.instantiate1 binding) required depth selection?
          let close := fun expression =>
            mkLetFVars #[binding] expression (generalizeNondepLet := false)
          return {
            derivation := ← close result.derivation
            ranges := ← result.ranges.bind close }
      let expand (selection? : Option AtomSelection) : CheckM (Option Result) := do
        let some step ← ExceptT.mk (ctx.reduction.unfoldStep? body depth) | return none
        let expanded := step.expression
        let instances ← Expr.sourceFiniteInstancesSyntax expanded
        let instances ← instances.filterM fun inst => do
          return !(← Expr.depends point inst)
        let expandedCtx := ctx.enterHelper step.helper instances.toList
        let result ← reify expandedCtx point expanded required (depth + 1) selection?
        return some { result with
          derivation := ← finish ctx point original result.derivation required
          directlyAffine := false }
      -- Recursive affine probes must not spend helper resources on speculative constancy.
      let phases := if ctx.allowConstantInputs then #[false, true] else #[false]
      let mut failure? : Option Expr.Error := none
      if let some selection := selection? then
        tick ctx body .atom
        match ← matchAtom ctx point body selection with
        | .error error => failure? := some error
        | .ok matched =>
          let marker ← ctx.constantMarker
          for allowConstantInputs in phases do
            if allowConstantInputs && (← ctx.constantMarker) == marker then break
            let denials ← denialMarker ctx.session
            let candidate ← attempt ctx body do
              setEnv matched.environment
              compose (ctx.withConstantInputs allowConstantInputs) point body required depth matched.application
            match candidate with
            | .ok result => return result
            | .error error =>
              failure? := some (if (← denialMarker ctx.session) != denials then
                preferEvidenceFailure error (failure?.getD error) else error)
        -- Field selection retains the explicitly chosen atom through charged container unfolding.
        let head := body.getAppFn
        if head.isConstOf ``Morew.Problem.objective || head.isConstOf ``Morew.Problem.feasible ||
            (match head with | .proj ``Morew.Problem .. => true | _ => false) then
          if let some result ← retainEvidenceFailure failure? (expand selection?) then
            return result
        if let some error := failure? then throwThe Expr.Error error
        reject body "the selected atom does not establish the requested curvature"
      -- Independent expressions are constant without any atom or domain premise.
      if !(← Expr.depends point body) then
        let certificate ← mkAppM ``Morew.DCP.Derivation.const #[ctx.domain.convexity, body]
        return { derivation := ← finish ctx point body certificate required, directlyAffine := true }
      let candidates ← Registry.candidateEntries body (ctx.reduction.probe point)
        (cacheReductions := true)
      let mut pending : Array DeferredAtom := candidates.map fun entry => { entry }
      let mut retryNative := true
      -- A complete match fixes the parameter regime for this application.
      -- Competing rules can require false premises, even when composition
      -- fails on a different expression inside a matched argument.
      let mut matchedAtom := false
      let mut matchFailure? : Option Expr.Error := none
      -- A retry can match a child's parameter regime and invalidate the first
      -- diagnosis. Keep provisional failures only if the retry runs out of steps.
      let mut provisional? : Option Expr.Error := none
      for allowConstantInputs in phases do
        if pending.isEmpty && !retryNative then break
        let canRetry := ctx.allowConstantInputs && !allowConstantInputs
        let denials ← denialMarker ctx.session
        let phaseCtx := ctx.withConstantInputs allowConstantInputs
        let mut phaseFailure? : Option Expr.Error := none
        let mut deferred : Array DeferredAtom := #[]
        for { entry, matched?, requiresConstantInputs } in pending do
          unless allowConstantInputs do
            if let some curvature := entry.curvature? then
              if (← weakening? curvature required).isNone then
                ctx.deferConstantInputs
                deferred := deferred.push { entry, requiresConstantInputs := true }
                continue
          let matched ← if let some matched := matched? then pure (.ok matched)
            else do
              retainEvidenceFailure matchFailure? <| retainEvidenceFailure failure? <|
                retainEvidenceFailure phaseFailure? <| retainEvidenceFailure provisional? <|
                tick ctx body .atom
              matchAtom ctx point body (.declaration entry.declaration)
          match matched with
          | .error error =>
            unless matchedAtom do
              let error := if requiresConstantInputs then markConstantInputPremise error else error
              matchFailure? := some (preferEvidenceFailure (matchFailure?.getD error) error)
          | .ok matched =>
            matchedAtom := true
            matchFailure? := none
            let marker ← ctx.constantMarker
            let candidate ← attempt ctx body do
              setEnv matched.environment
              compose (phaseCtx.withSkipCompoundAffine false)
                point body required depth matched.application
            match candidate with
            | .ok result => return result
            | .error error =>
              if canRetry && (← ctx.constantMarker) != marker then
                deferred := deferred.push { entry, matched? := some matched }
                provisional? := some (preferEvidenceFailure (provisional?.getD error) error)
              else
                phaseFailure? := some (preferEvidenceFailure (phaseFailure?.getD error) error)
        if retryNative then
          let marker ← ctx.constantMarker
          match ← attempt ctx body (arithmetic phaseCtx point body required depth) with
          | .ok result => return result
          | .error error =>
            let error := markOperandFailure body error
            retryNative := canRetry && (← ctx.constantMarker) != marker
            if retryNative then
              provisional? := some (preferEvidenceFailure (provisional?.getD error) error)
            else
              phaseFailure? := some (preferEvidenceFailure (phaseFailure?.getD error) error)
        pending := deferred
        if allowConstantInputs && (← denialMarker ctx.session) != denials then
          if let some error := provisional? then
            phaseFailure? := some (preferEvidenceFailure (phaseFailure?.getD error) error)
        if let some error := phaseFailure? then
          failure? := some (preferEvidenceFailure error (failure?.getD error))
      if let some error := matchFailure? then
        failure? := some (preferEvidenceFailure error (failure?.getD error))
      if matchedAtom && !expandAfterMatch then
        if let some error := failure? then throwThe Expr.Error error
      let expanded ← retainEvidenceFailure failure? (expand none)
      if let some result := expanded then return result
      -- Nested helpers in native affine operations become available only after ordinary DCP rules.
      -- Earlier affine shortcuts remain non-expanding so failed nonlinear alternatives consume no helpers.
      if (← weakening? .affine required).isSome then
        retainEvidenceFailure failure? (tick ctx body)
        let source ← mkLambdaFVars #[point] body
        match ← liftM (m := MetaM) (affine ctx source (.expanding depth)) with
        | .ok certificate =>
          let certificate ← mkAppM ``Morew.DCP.Derivation.ofAffine
            #[certificate, ctx.domain.convexity]
          return { derivation := ← finish ctx point original certificate required }
        | .error error =>
          failure? := some (preferEvidenceFailure error (failure?.getD error))
      if let some error := failure? then throwThe Expr.Error error
      reject body "no applicable registered atom or arithmetic rule"

  compose (ctx : Check.Context) (point body : Expr) (required : Curvature) (depth : Nat)
      (app : Match.Application) : CheckM Result := do
    let source ← mkLambdaFVars #[point] app.argument
    let domainProof ← inputRange ctx source app
    let composeArguments (constantInputs : Bool) : CheckM Result := do
      let inputCurvature := if constantInputs then Curvature.constant else .affine
      let (certificate, ranges, range) ← if ← isDefEq app.inputType (mkConst ``Real) then do
          let child ← reify ctx point app.argument inputCurvature depth
          let range ← domainProof child.ranges
          let certificate ← mkAppM (if constantInputs then
            ``Morew.DCP.Derivation.compConstantScalar else ``Morew.DCP.Derivation.compAffineScalar)
            #[app.atom, child.derivation, range]
          pure (certificate, child.ranges, range)
        else do
          let .forallE _ index scalar _ ← whnf app.inputType
            | reject app.argument "expected a scalar or family of real arguments"
          unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
            reject app.argument "expected a family of real arguments"
          let (family, ranges) ← argumentFamily ctx point app.argument index
            (fun _ => pure (curvatureExpr inputCurvature)) depth
          let range ← domainProof ranges
          let certificate ← mkAppM (if constantInputs then
            ``Morew.DCP.Derivation.compConstantArgs else ``Morew.DCP.Derivation.compAffineArgs)
            #[app.atom, ctx.domain.convexity, family, range]
          pure (certificate, ranges, range)
      return {
        derivation := ← finish ctx point body certificate required
        ranges := (← outputRanges ctx point body source app range).join ranges }
    -- Constant inputs can establish stronger curvature than the outer atom.
    -- Constant-input search follows ordinary composition, including explicit selection.
    unless (← weakening? app.curvature required).isSome do
      unless ctx.allowConstantInputs do
        ctx.deferConstantInputs
        rejectCurvature body required app.curvature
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
          let range ← domainProof none
          let certificate ← mkAppM ``Morew.DCP.Derivation.compConstantOuter
            #[app.atom, source, ctx.domain.convexity, range]
          pure (certificate, range)
        else if (← ctx.reduction.reduce point app.argument) == point then
          let range ← domainProof none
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
              withMatrixAffine ctx source app.argument depth composeAffine
            else do
              let .ok argument ← liftM (m := MetaM) (affine ctx source .direct)
                | reject app.argument "the atom argument is not affine"
              composeAffine argument
          -- The remaining premise retains the checked expansion of named helpers,
          -- so structural symmetry can use their matrix operations directly.
          let range ← if matrixInput then
              mapsTo ctx (← inferType composition).bindingDomain! app.argument
            else domainProof none
          pure (mkApp composition range, range)
      return {
        derivation := ← finish ctx point body certificate required
        ranges := ← outputRanges ctx point body source app range : Result }
    match direct with
    | .ok result => return result
    | .error directError =>
      if matrixInput then throwThe Expr.Error directError
      -- A supported monotone direction already admits affine children. Trying
      -- it first avoids repeated affine probes in a chain of nonlinear atoms.
      match ← attempt ctx body (composeMonotone ctx point body source required depth app domainProof) with
      | .ok result => return result
      | .error error =>
        match ← attempt ctx body (composeArguments (constantInputs := false)) with
        | .ok result => return result
        | .error affineError =>
          throwThe Expr.Error
            (preferEvidenceFailure (preferEvidenceFailure error directError) affineError)

  composeMonotone (ctx : Check.Context) (point body source : Expr) (required : Curvature)
      (depth : Nat) (app : Match.Application) (domainProof : OutputRanges → CheckM Expr) :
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
      let child ← reify ctx point app.argument childCurvature depth
      let range ← domainProof child.ranges
      let result ← mkAppM constructor #[app.atom, child.derivation, range, monoProof]
      return {
        derivation := ← finish ctx point body result required
        ranges := (← outputRanges ctx point body source app range).join child.ranges }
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
      let deriveDenominator : CheckM Result :=
        tryCatchThe Expr.Error (reify ctx point denominator .concave depth) fun error =>
          throwThe Expr.Error (argumentFailure 1 error)
      let first ← match ← liftM (m := MetaM) (affine ctx firstSource .direct) with
        | .ok certificate => pure certificate
        | .error _ =>
          if let .ok certificate ← liftM (m := MetaM) (affine ctx firstSource (.expanding depth)) then
            pure certificate
          else
            -- Only these matched templates identify their numerator with the
            -- squared norm. Reify the norm once, without retrying the quotient.
            let adapter ← match app.atom.getAppFn.constName? with
              | some ``Morew.DCP.Atoms.sumSquaresDiv => pure ``Morew.DCP.Derivation.compSumSquaresDiv
              | some ``Morew.DCP.Atoms.dotProductSelfDiv =>
                pure ``Morew.DCP.Derivation.compDotProductSelfDiv
              | _ => reject first "the first argument is not affine"
            -- Try all scoped rules, but do not unfold the generated norm into
            -- equivalent spellings after a matched rule failed to compose.
            let normSource ← mkAppM ``Morew.Fn.norm2 #[first]
            let norm ← reify ctx point normSource .convex depth (expandAfterMatch := false)
            let second ← deriveDenominator
            let ranges := norm.ranges.join second.ranges
            let range ← domainProof ranges
            let result ← mkAppM adapter #[firstSource, ← mkLambdaFVars #[point] denominator,
              norm.derivation, second.derivation, range]
            return {
              derivation := ← finish ctx point body result required
              ranges := (← outputRanges ctx point body source app range).join ranges }
      let second ← deriveDenominator
      let range ← domainProof second.ranges
      let result ← mkAppM ``Morew.DCP.Derivation.compCertifiedProdAntitone
        #[app.atom, first, second.derivation, range, monoProof]
      return {
        derivation := ← finish ctx point body result required
        ranges := (← outputRanges ctx point body source app range).join second.ranges }
    let .forallE _ index scalar _ := input | reject app.argument "unsupported nonlinear argument space"
    unless !scalar.hasLooseBVars && (← isDefEq scalar (mkConst ``Real)) do
      reject app.argument "expected a family of real arguments"
    if app.curvature == .convex then
      let monotoneType ← mkAppM ``Morew.DCP.MonotoneAbsArgsOn #[app.function]
      if ← isDefEq (← inferType monoProof) monotoneType then
        let magnitudes ← withLocalDeclD `i index fun i => do
          let value : Q(ℝ) := mkApp app.argument i
          mkLambdaFVars #[i] q(|$value|)
        let (family, ranges) ← argumentFamily ctx point magnitudes index
          (fun _ => pure (curvatureExpr .convex)) depth
        let range ← domainProof ranges
        let result ← mkAppM ``Morew.DCP.Derivation.compAbsArgsConvex
          #[app.atom, ctx.domain.convexity, family, monoProof]
        return {
          derivation := ← finish ctx point body result required
          ranges := (← outputRanges ctx point body source app range).join ranges }
    let some directions ← argsDirections? relation index
      | reject body "no supported coordinate monotonicity evidence"
    let (family, ranges) ← argumentFamily ctx point app.argument index (fun i =>
      mkAppM (if app.curvature == .convex then
        ``Morew.DCP.Monotonicity.convexInput else ``Morew.DCP.Monotonicity.concaveInput)
        #[mkApp directions i]) depth
    let range ← domainProof ranges
    let result ← mkAppM (if app.curvature == .convex then
      ``Morew.DCP.Derivation.compArgsConvex else ``Morew.DCP.Derivation.compArgsConcave)
      #[app.atom, directions, ctx.domain.convexity, family, range, monoProof]
    return {
      derivation := ← finish ctx point body result required
      ranges := (← outputRanges ctx point body source app range).join ranges }

  argumentFamily (ctx : Check.Context) (point argument index : Expr)
      (required : Expr → MetaM Expr) (depth : Nat) : CheckM (Expr × OutputRanges) := do
    let motiveAt (i : Expr) : MetaM Expr := do
      let curvature ← required i
      let function ← mkLambdaFVars #[point] (mkApp argument i)
      mkAppM ``Morew.DCP.Derivation #[ctx.domain.domain, curvature, function]
    indexedFamily ctx argument index motiveAt fun ctx i => do
      let some curvature ← readCurvature (← required i)
        | reject argument "unresolved coordinate direction"
      let child ← reify ctx point (mkApp argument i) curvature depth
      return (child.derivation, child.ranges)

  indexedFamily (ctx : Check.Context) (argument index : Expr) (motiveAt : Expr → MetaM Expr)
      (deriveAt : Check.Context → Expr → CheckM (Expr × OutputRanges)) :
      CheckM (Expr × OutputRanges) := do
    let (symbolic, uniform) ← withLocalDeclD `i index fun i => do
      let result ← attempt ctx argument do
        let (derivation, ranges) ← deriveAt (← ctx.enterBinder) i
        return (← mkLambdaFVars #[i] derivation, ← ranges.bind (mkLambdaFVars #[i] ·))
      return (i, result)
    match uniform with
      | .ok result => return result
      | .error error =>
        let indexShape ← whnf index
        unless indexShape.isAppOfArity ``Fin 1 do throwThe Expr.Error error
        let some n ← getNatValue? (← whnf indexShape.getAppArgs[0]!) | throwThe Expr.Error error
        if n > (← ctx.session.remaining) then
          reject argument "coordinate family exceeds the remaining search budget"
        let mut values := #[]
        let mut ranges : OutputRanges := none
        for k in [:n] do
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
        return (← mkFiniteFamily familyType values, ranges)

  arithmetic (ctx : Check.Context) (point body : Expr) (required : Curvature) (depth : Nat) : CheckM Result := do
    let args := body.getAppArgs
    let head := body.getAppFn.constName?
    let compound := ((head == some ``HAdd.hAdd || head == some ``HSub.hSub) && args.size == 6) ||
      (head == some ``Neg.neg && args.size == 3)
    if required != .constant && !(ctx.skipCompoundAffine && compound) then
      let source ← mkLambdaFVars #[point] body
      if let .ok certificate ← liftM (m := MetaM) (affine ctx source .direct) then
        let certificate ← mkAppM ``Morew.DCP.Derivation.ofAffine #[certificate, ctx.domain.convexity]
        return { derivation := ← finish ctx point body certificate required, directlyAffine := true }
    -- Other arithmetic can fail its affine probe because of scalar evidence,
    -- so its children still need their own affine shortcut.
    let ctx := ctx.withSkipCompoundAffine compound
    if head == some ``Neg.neg && args.size == 3 then
      let value : Q(ℝ) := args[2]!
      unless (← Expr.operationPrefixMismatch? body q(-$value) 1).isNone do
        reject body "unsupported negation instance"
      let child ← reify ctx point args[2]! required.neg depth
      let result ← mkAppM ``Morew.DCP.Derivation.neg #[child.derivation]
      return { child with
        derivation := ← finish ctx point body result required (some 1)
        directlyAffine := false }
    if (head == some ``HAdd.hAdd || head == some ``HSub.hSub) && args.size == 6 then
      let left : Q(ℝ) := args[4]!
      let right : Q(ℝ) := args[5]!
      let expected := if head == some ``HSub.hSub then q($left - $right) else q($left + $right)
      unless (← Expr.operationPrefixMismatch? body expected 2).isNone do
        reject body "unsupported addition or subtraction instance"
      -- Keep the shortcut for affine subtrees on either side. Only an affine
      -- prefix makes another full probe of the remaining suffix redundant.
      let left ← reify (ctx.withSkipCompoundAffine false) point args[4]! required depth
      let right ← reify (ctx.withSkipCompoundAffine left.directlyAffine) point args[5]!
        (if head == some ``HSub.hSub then required.neg else required) depth
      let result ← mkAppM (if head == some ``HSub.hSub then ``Morew.DCP.Derivation.sub
        else ``Morew.DCP.Derivation.add) #[left.derivation, right.derivation]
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
      let scaled : CheckM (Result × Expr) := do
        let mut failure? : Option Expr.Error := none
        let mut signLimit? : Option (Expr × Evidence.Failure) := none
        -- Zero has both signs; a failed child check must leave the other rule available.
        for nonnegative in #[true, false] do
          let goal := signGoal nonnegative
          let signed ← attempt ctx body do
            match ← proveEvidence ctx goal with
            | .error failure => return Except.error failure
            | .ok sign =>
              let child ← reify ctx point value (if nonnegative then required else required.neg) depth
              let result ← mkAppM (if nonnegative then ``Morew.DCP.Derivation.smulNonneg
                else ``Morew.DCP.Derivation.smulNonpos) #[child.derivation, scalar, sign]
              return .ok (child, ← instantiateMVars result)
          match signed with
          | .ok (.ok result) => return result
          | .ok (.error failure) =>
            if failure != .unavailable && signLimit?.isNone then signLimit? := some (goal, failure)
          | .error error =>
            if failure?.isNone then failure? := some error
        if let some error := failure? then throwThe Expr.Error error
        let curvature := if required == .constant then Curvature.constant else .affine
        let child ← tryCatchThe Expr.Error (reify ctx point value curvature depth) fun error => do
          unless required == .convex || required == .concave do throwThe Expr.Error error
          let reason := m!"missing scalar sign evidence for {body}. \
            Supply evidence of {signGoal true} or {signGoal false}."
          let reason := match signLimit? with
            | none => reason
            | some (goal, failure) =>
              reason ++ m!"\nDCP analysis {ctx.session.evidenceFailure failure} while proving {goal}."
          throwThe Expr.Error (preferEvidenceFailure error (← scalarSignFailure body reason))
        let result ← mkAppM (if required == .constant then ``Morew.DCP.Derivation.smulConstant
          else ``Morew.DCP.Derivation.smulAffine) #[child.derivation, scalar]
        pure (child, result)
      let (child, result) ← scaled
      -- Transport multiplication orientation and total division by a fixed scalar.
      let sourceFunction := (← inferType result).getAppArgs.back!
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
      let result ← mkAppM ``Morew.DCP.Derivation.transport #[result, equality]
      return { child with
        derivation := ← finish ctx point body result required
        directlyAffine := false }
    if head == some ``Finset.sum && args.size == 5 then
      let set := args[3]!
      let (family, ranges) ← supportFamily ctx point args[0]! set args[4]! required depth
      let result ← mkAppM ``Morew.DCP.Derivation.sum #[set, ctx.domain.convexity, family]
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
      let (family, ranges) ← supportFamily ctx point args[1]! set terms curvature depth
      let result ← mkAppM (if sup then ``Morew.DCP.Derivation.sup' else ``Morew.DCP.Derivation.inf')
        #[set, nonempty, ctx.domain.convexity, family]
      return { derivation := ← finish ctx point body result required (some 3), ranges }
    reject body "no applicable arithmetic rule"

  supportFamily (ctx : Check.Context) (point index set terms : Expr)
      (required : Curvature) (depth : Nat) : CheckM (Expr × OutputRanges) := do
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
            return (← mkLambdaFVars #[hi] impossible, none)
        let child ← reify (← ctx.enterBinder) point (mkApp terms i) required depth
        return (← mkLambdaFVars #[hi] child.derivation,
          ← child.ranges.bind (mkLambdaFVars #[hi] ·))

/-- Prove a domain obligation using the same evidence and resource limits as derivation. -/
meta def AnalysisSession.proveWithReason (session : AnalysisSession) (domain : DomainContext)
    (goal : Expr) (facts : Array Expr := #[]) (point? : Option Expr := none) :
    MetaM (Except Evidence.Failure Expr) := do
  proveEvidence (← Check.Context.create session domain) goal facts (point? := point?)

/-- Prove a domain obligation, leaving proof failures unreported. -/
meta def AnalysisSession.prove (session : AnalysisSession) (domain : DomainContext)
    (goal : Expr) (facts : Array Expr := #[]) : MetaM (Option Expr) :=
  return (← session.proveWithReason domain goal facts).toOption

private meta def AnalysisSession.deriveCore (session : AnalysisSession) (source : Expr)
    (prepared : PreparedDomain) (required : Curvature) (selection? : Option AtomSelection) :
    CheckM Expr := do
  let type ← whnf (← inferType source)
  let .forallE _ input output _ := type | throwError "expected a real-valued function"
  unless (← isDefEq input prepared.input) && (← isDefEq output (mkConst ``Real)) do
    throwError "expected a real-valued function on the prepared decision space"
  let ctx ← Check.Context.create session prepared.domain
  let instances := ((← Expr.sourceFiniteInstancesSyntax source) ++
    (← session.finiteInstances prepared.domain.domain)).toList.eraseDups
  let result ← prepared.withAlgebra do
    withInstances `_dcpFinite instances do
      withLocalDeclD `point prepared.input fun point => do
        return (← reify ctx point (mkApp source point) required 0 selection?).derivation
  let result ← instantiateMVars result
  let expected ← prepared.derivationType source required
  unless (← isDefEq (← inferType result) expected) && (← Morew.Elab.Evidence.complete result) do
    throwError "DCP analysis returned incomplete or mismatched evidence"
  checkWithKernel result
  return result

/-- Check another source on an already validated domain and algebra. -/
meta def AnalysisSession.derivePrepared (session : AnalysisSession) (source : Expr)
    (prepared : PreparedDomain) (required : Curvature) : MetaM (Except Expr.Error Expr) :=
  runDerivation session source do
    unless ← Morew.Elab.Evidence.complete source do
      reject source "the source contains unresolved terms or proof placeholders"
    session.deriveCore source prepared required none

/-- Derive the exact source while retaining this analysis's accounting across attempts. -/
meta def AnalysisSession.derive (session : AnalysisSession) (source : Expr)
    (domain : DomainContext) (required : Curvature)
    (selection? : Option AtomSelection := none) : MetaM (Except Expr.Error Expr) :=
  runDerivation session source do
    let prepared ← ExceptT.mk (prepareDomain source domain)
    session.deriveCore source prepared required selection?

/-- Produce a kernel-checked derivation for the exact original function. No domain
inference or constraint insertion occurs. Explicit atom selection never falls back. -/
meta def derive (source : Expr) (domain : DomainContext) (required : Curvature)
    (config? : Option Config := none) (evidence : EvidenceProvider := {})
    (selection? : Option AtomSelection := none) : MetaM (Except Expr.Error Expr) := do
  let session ← AnalysisSession.create config? evidence
  try session.derive source domain required selection?
  finally session.traceSearch

end Morew.Elab.DCP
