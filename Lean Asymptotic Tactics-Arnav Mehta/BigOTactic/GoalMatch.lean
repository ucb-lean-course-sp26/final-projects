/-
Copyright (c) 2026 Arnav Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arnav Mehta
-/

/-
  GoalMatch.lean — Pattern matching for Big-O goals.

  Extracts the filter, LHS, and RHS from a goal of the form `f =O[l] g`.
-/

import BigOTactic.GrowthTerm

open Lean Meta Asymptotics

namespace BigOTactic

def matchBigOGoal? (goalType : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let extractLFG (e : Expr) : Option (Expr × Expr × Expr) :=
    let args := e.getAppArgs
    if args.size ≥ 3 then
      some (args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!)
    else none
  let e := goalType.consumeMData
  if e.getAppFn.constName? == some ``Asymptotics.IsBigO then return extractLFG e
  let e ← withReducible <| whnf goalType
  if e.getAppFn.constName? == some ``Asymptotics.IsBigO then return extractLFG e
  return none

end BigOTactic
