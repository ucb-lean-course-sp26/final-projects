/-
Copyright (c) 2026 Arnav Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arnav Mehta
-/

/-
  ProofBuilder.lean — Proof term construction for the bigO tactic.

  Every proof is built via mkAppM + mkDecideProof referencing helper lemmas.
  Zero evalTactic calls for Big-O reasoning.

  mkDecideProof proves `a < b`, `a ≤ b`, `0 < k` for concrete Nats
  by reducing the Decidable instance in the kernel.
-/

import BigOTactic.Lemmas
import BigOTactic.GrowthTerm
import BigOTactic.GoalMatch

open Lean Meta Asymptotics Filter

initialize registerTraceClass `bigO.debug

/-- Prove a < b for concrete Nats via kernel reduction. -/
private def proveNatLt (a b : Nat) : MetaM Expr := do
  mkDecideProof (← mkAppM ``LT.lt #[mkNatLit a, mkNatLit b])

/-- Prove a ≤ b for concrete Nats via kernel reduction. -/
private def proveNatLe (a b : Nat) : MetaM Expr := do
  mkDecideProof (← mkAppM ``LE.le #[mkNatLit a, mkNatLit b])

/-- Apply a helper lemma to the goal, then close all arithmetic subgoals
    via mkDecideProof. -/
private def applyAndCloseArith (goal : MVarId) (lemmaName : Name) : MetaM Unit := do
  let c ← mkConstWithFreshMVarLevels lemmaName
  let subgoals ← goal.apply c
  for sg in subgoals do
    if ← sg.isAssigned then continue
    let sgType ← instantiateMVars (← sg.getType)
    try
      let proof ← mkDecideProof sgType
      sg.assign proof
    catch _ =>
      try
        let inst ← synthInstance sgType
        sg.assign inst
      catch _ =>
        throwError m!"bigO: could not close subgoal: {sgType}"

/-- Try primary lemma; if ANY step fails, restore state and try fallback. -/
private def applyWithFallback (goal : MVarId) (primary fallback : Name) : MetaM Unit := do
  let saved ← Meta.saveState
  try
    applyAndCloseArith goal primary
  catch _ =>
    saved.restore
    applyAndCloseArith goal fallback

namespace BigOTactic

/-- Build proof for a single leaf term. -/
private def proveLeaf (fTerm gTerm : GrowthTerm) (goal : MVarId)
    : MetaM Unit := do
  let cmp := GrowthTerm.compare fTerm gTerm
  let fk := fTerm.polyExp.toNat
  let fm := fTerm.logExp.toNat
  let gk := gTerm.polyExp.toNat
  trace[bigO.debug] "proveLeaf: ({fk},{fm}) vs ({gk},{gTerm.logExp.toNat}) → {repr cmp}"

  match cmp with
| .equal =>
  applyAndCloseArith goal ``Asymptotics.isBigO_refl

| .polyLt =>
  if fm == 0 && fk ≥ 1 then
    applyWithFallback goal ``bigO_poly_lt_poly ``bigO_id_poly

  else if fk == 0 && fm == 0 then
    applyWithFallback goal ``bigO_const_poly ``bigO_const_id

  else if fk == 0 && fm == 1 then
    applyWithFallback goal ``bigO_log_poly ``bigO_log_id

  else if fk == 0 && fm > 1 then
    applyWithFallback goal ``bigO_logPow_poly ``bigO_logPow_id

  else if fk ≥ 1 && fm ≥ 1 then
    if fk == 1 && fm == 1 then
      applyWithFallback goal
        ``bigO_polyMulLog_poly
        ``bigO_idMulLog_poly
    else if fm == 1 then
      applyWithFallback goal
        ``bigO_polyMulLog_poly
        ``bigO_polyMulBareLog_poly
    else
      applyAndCloseArith goal ``bigO_polyMulLog_poly

  else
    applyWithFallback goal ``bigO_poly_lt_poly ``bigO_id_poly

| .polyEqLogLe =>
  if fk == 0 then
    if fm == 1 then
      applyWithFallback goal
        ``bigO_logPow_logPow
        ``bigO_log_logPow
    else
      applyAndCloseArith goal ``bigO_logPow_logPow
  else
    if fm == 1 then
      applyWithFallback goal
        ``bigO_polyMulLog_polyMulLog
        ``bigO_polyMulBareLog_polyMulLogPow
    else
      applyAndCloseArith goal ``bigO_polyMulLog_polyMulLog

| .impossible =>
  throwError m!"bigO: impossible — ({fk},{fm}) ≰ ({gk},{gTerm.logExp.toNat})"

/-- Build proof for a sum by applying IsBigO.add, then recursing. -/
partial def buildProof
    (fTerms : List GrowthTerm) (gDom : GrowthTerm) (goal : MVarId)
    (depth : Nat := 0) : MetaM Unit := do
  if depth > 30 then throwError "bigO: recursion depth exceeded"
  if ← goal.isAssigned then return

  match fTerms with
  | [] => throwError "bigO: empty term list"
  | [single] => proveLeaf single gDom goal
  | _terms =>
    let addConst ← mkConstWithFreshMVarLevels ``Asymptotics.IsBigO.add
    let newGoals ← goal.apply addConst
    trace[bigO.debug] "IsBigO.add → {newGoals.length} subgoals"

    let mut bigOGoals : Array MVarId := #[]
    for g in newGoals do
      if ← g.isAssigned then continue
      let gType ← instantiateMVars (← g.getType)
      let isBigOGoal := gType.getAppFn.constName? == some ``Asymptotics.IsBigO
      if isBigOGoal then
        bigOGoals := bigOGoals.push g
      else
        try
          let inst ← synthInstance gType
          g.assign inst
        catch _ => pure ()

    let initTerms := fTerms.dropLast
    let lastTerm := fTerms.getLast!

    if bigOGoals.size >= 2 then
      if !(← bigOGoals[0]!.isAssigned) then
        buildProof initTerms gDom bigOGoals[0]! (depth + 1)
      if !(← bigOGoals[1]!.isAssigned) then
        proveLeaf lastTerm gDom bigOGoals[1]!
    else if bigOGoals.size == 1 then
      proveLeaf fTerms.head! gDom bigOGoals[0]!
    else
      throwError m!"bigO: IsBigO.add produced {bigOGoals.size} Big-O subgoals"

/-- Close a goal of the form `∀ᶠ x in atTop, 0 ≤ expr(x)`. -/
private partial def closeEventuallyNonneg (goal : MVarId) : MetaM Unit := do
  if ← goal.isAssigned then return
  for lemmaName in [``eventually_atTop_nonneg_id,
                    ``eventually_atTop_nonneg_log,
                    ``eventually_atTop_nonneg_pow,
                    ``eventually_atTop_nonneg_logPow,
                    ``eventually_atTop_nonneg_polyMulLogPow] do
    let saved ← Meta.saveState
    try
      applyAndCloseArith goal lemmaName; return
    catch _ => saved.restore
  let saved ← Meta.saveState
  try
    let sgs ← goal.apply (← mkConstWithFreshMVarLevels ``eventually_atTop_nonneg_add)
    for sg in sgs do
      if ← sg.isAssigned then continue
      closeEventuallyNonneg sg
    return
  catch _ => saved.restore
  throwError "bigO: could not prove eventual non-negativity"

/-- Prove `dominant =O[atTop] sum` where `dominant` is one summand in `sum`. -/
partial def proveDominantOfSum (goal : MVarId) (depth : Nat := 0) : MetaM Unit := do
  if depth > 20 then throwError "bigO: sum recursion depth exceeded"
  if ← goal.isAssigned then return

  let saved ← Meta.saveState
  try applyAndCloseArith goal ``Asymptotics.isBigO_refl; return
  catch _ => saved.restore

  let saved ← Meta.saveState
  try
    let sgs ← goal.apply (← mkConstWithFreshMVarLevels ``isBigO_left_add)
    for sg in sgs do
      if ← sg.isAssigned then continue
      let sgType ← instantiateMVars (← sg.getType)
      if sgType.getAppFn.constName? == some ``Asymptotics.IsBigO then
        throwError "unexpected"
      else if sgType.isAppOf ``Filter.Eventually then
        closeEventuallyNonneg sg
      else
        sg.assign (← synthInstance sgType)
    return
  catch _ => saved.restore

  let saved ← Meta.saveState
  try
    let sgs ← goal.apply (← mkConstWithFreshMVarLevels ``isBigO_right_add)
    for sg in sgs do
      if ← sg.isAssigned then continue
      let sgType ← instantiateMVars (← sg.getType)
      if sgType.isAppOf ``Filter.Eventually then
        closeEventuallyNonneg sg
      else
        sg.assign (← synthInstance sgType)
    return
  catch _ => saved.restore

  let saved ← Meta.saveState
  try
    let sgs ← goal.apply (← mkConstWithFreshMVarLevels ``isBigO_trans_real)
    let mut bigOGoals : Array MVarId := #[]
    for sg in sgs do
      if ← sg.isAssigned then continue
      let sgType ← instantiateMVars (← sg.getType)
      if sgType.getAppFn.constName? == some ``Asymptotics.IsBigO then
        bigOGoals := bigOGoals.push sg
      else
        try sg.assign (← synthInstance sgType) catch _ => pure ()
    if bigOGoals.size < 2 then throwError "unexpected"
    let saved2 ← Meta.saveState
    try
      let subsgs ← bigOGoals[1]!.apply (← mkConstWithFreshMVarLevels ``isBigO_left_add)
      for ssg in subsgs do
        if ← ssg.isAssigned then continue
        let ssgType ← instantiateMVars (← ssg.getType)
        if ssgType.isAppOf ``Filter.Eventually then
          closeEventuallyNonneg ssg
        else
          ssg.assign (← synthInstance ssgType)
      if !(← bigOGoals[0]!.isAssigned) then
        proveDominantOfSum bigOGoals[0]! (depth + 1)
      return
    catch _ => saved2.restore
    let subsgs ← bigOGoals[1]!.apply (← mkConstWithFreshMVarLevels ``isBigO_right_add)
    for ssg in subsgs do
      if ← ssg.isAssigned then continue
      let ssgType ← instantiateMVars (← ssg.getType)
      if ssgType.isAppOf ``Filter.Eventually then
        closeEventuallyNonneg ssg
      else
        ssg.assign (← synthInstance ssgType)
    if !(← bigOGoals[0]!.isAssigned) then
      proveDominantOfSum bigOGoals[0]! (depth + 1)
    return
  catch _ => saved.restore

  throwError "bigO: could not prove dominant =O(sum)"

end BigOTactic
