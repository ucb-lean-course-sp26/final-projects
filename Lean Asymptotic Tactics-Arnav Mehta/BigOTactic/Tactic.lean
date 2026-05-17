/-
Copyright (c) 2026 Arnav Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arnav Mehta
-/

/-
  Tactic.lean — Entry point for the `bigO` tactic.

  Usage: `by bigO`

  Closes goals of the form `f =O[atTop] g` where f and g are expressions
  built from polynomials, logarithms, products, and sums over ℝ.
-/

import BigOTactic.ProofBuilder
import BigOTactic.Parser

open Lean Meta Elab Tactic Asymptotics Filter

elab "bigO" : tactic => withMainContext do
  let goal ← getMainGoal
  let goalType ← instantiateMVars (← goal.getType)

  match ← BigOTactic.matchBigOGoal? goalType with
  | none => throwError "bigO: goal is not of the form `f =O[l] g`"
  | some (l, f, g) =>

  unless (match l.getAppFn with | .const n _ => n == ``Filter.atTop | _ => false) do
    throwError "bigO: only `Filter.atTop` is supported"

  let fGrowth ← match ← parseLambdaToGrowth f with
    | some r => pure r | none => throwError "bigO: could not parse LHS"
  let gGrowth ← match ← parseLambdaToGrowth g with
    | some r => pure r | none => throwError "bigO: could not parse RHS"

  trace[bigO.debug] "LHS: {repr fGrowth.terms}"
  trace[bigO.debug] "RHS: {repr gGrowth.terms}"

  let gDom := gGrowth.dominant
  for t in fGrowth.terms do
    unless GrowthTerm.le t gDom do
      throwError m!"bigO: term n^{t.polyExp}·(log n)^{t.logExp} exceeds O(n^{gDom.polyExp}·(log n)^{gDom.logExp})"

  let runProof := fun (theGoal : MVarId) => do
    if gGrowth.terms.length ≤ 1 then
      BigOTactic.buildProof fGrowth.terms gDom theGoal
    else
      let transConst ← mkConstWithFreshMVarLevels ``isBigO_trans_real
      let subgoals ← theGoal.apply transConst
      let mut bigOGoals : Array MVarId := #[]
      for sg in subgoals do
        if ← sg.isAssigned then continue
        let sgType ← instantiateMVars (← sg.getType)
        if sgType.getAppFn.constName? == some ``Asymptotics.IsBigO then
          bigOGoals := bigOGoals.push sg
        else
          try sg.assign (← synthInstance sgType) catch _ => pure ()
      if bigOGoals.size < 2 then
        throwError "bigO: transitivity step produced unexpected number of goals"
      BigOTactic.buildProof fGrowth.terms gDom bigOGoals[0]!
      let domGoal := bigOGoals[1]!
      if !(← domGoal.isAssigned) then
        BigOTactic.proveDominantOfSum domGoal

  let saved ← saveState
  try
    runProof goal
  catch directErr =>
    saved.restore
    trace[bigO.debug] "Direct proof failed, trying canonical form fallback"

    let canonicalLHS ← buildCanonicalLambda fGrowth.terms f
    let realTy := mkConst ``Real
    let atTopExpr ← mkAppOptM ``Filter.atTop #[realTy, none]

    let canonGoalType ← mkAppM ``Asymptotics.IsBigO #[atTopExpr, canonicalLHS, g]
    let canonGoalMVar ← mkFreshExprMVar canonGoalType
    runProof canonGoalMVar.mvarId!
    let canonProof ← instantiateMVars canonGoalMVar

    let eqType ← withLocalDeclD `n realTy fun nVar => do
      let lhsBody := Expr.beta canonicalLHS #[nVar]
      let rhsBody := Expr.beta f #[nVar]
      let eq ← mkEq lhsBody rhsBody
      mkForallFVars #[nVar] eq
    let eqMVar ← mkFreshExprMVar eqType
    let savedGoals ← getGoals
    setGoals [eqMVar.mvarId!]
    try
      evalTactic (← `(tactic| intro n; ring_nf))
    catch _ =>
      setGoals savedGoals
      throw directErr
    setGoals savedGoals
    let eqProof ← instantiateMVars eqMVar

    let finalProof ← mkAppM ``Asymptotics.IsBigO.congr_left #[canonProof, eqProof]
    goal.assign finalProof
