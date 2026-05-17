/-
Copyright (c) 2026 Arnav Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arnav Mehta
-/

/-
  Parser.lean — Lean Expr → GrowthExpr parser.

  Walks the expression tree to identify polynomial and logarithmic
  components, producing a GrowthExpr for downstream comparison.
-/

import BigOTactic.GrowthTerm

open Lean Meta

private def extractNatLit? (e : Expr) : MetaM (Option Nat) := do
  if let .lit (.natVal n) := e then return some n
  match e.getAppFnArgs with
  | (``OfNat.ofNat, args) =>
    if h : args.size > 1 then
      if let .lit (.natVal n) := args[1] then return some n
  | _ => pure ()
  let e ← withReducible <| whnf e
  if let .lit (.natVal n) := e then return some n
  match e.getAppFnArgs with
  | (``OfNat.ofNat, args) =>
    if h : args.size > 1 then
      if let .lit (.natVal n) := args[1] then return some n
      else return none
    else return none
  | _ => return none

private def isNumericLit? (e : Expr) : MetaM Bool := do
  return (← extractNatLit? e).isSome

private def matchLog? (e : Expr) : MetaM (Option Expr) := do
  let e ← withReducible <| whnf e
  match e.getAppFnArgs with
  | (``Real.log, args) =>
    if h : args.size ≥ 1 then return some args[0] else return none
  | _ => return none

private def matchAdd? (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``HAdd.hAdd, args) =>
    if h : args.size ≥ 6 then some (args[4]!, args[5]!) else none
  | _ => none

private def matchMul? (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``HMul.hMul, args) =>
    if h : args.size ≥ 6 then some (args[4]!, args[5]!) else none
  | _ => none

private def matchPow? (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``HPow.hPow, args) =>
    if h : args.size ≥ 6 then some (args[4]!, args[5]!) else none
  | _ => none

private def mulGrowthExprs (a b : GrowthExpr) : GrowthExpr :=
  let terms := a.terms.flatMap fun ta =>
    b.terms.map fun tb =>
      { polyExp := ta.polyExp + tb.polyExp, logExp := ta.logExp + tb.logExp }
  ⟨terms⟩

partial def parseExpr (e : Expr) (var : Expr) : MetaM GrowthExpr := do
  let e ← withReducible <| whnf e
  if let some (a, b) := matchAdd? e then
    return ⟨(← parseExpr a var).terms ++ (← parseExpr b var).terms⟩
  if let some (a, b) := matchMul? e then
    return mulGrowthExprs (← parseExpr a var) (← parseExpr b var)
  if let some (base, exp) := matchPow? e then
    if ← isDefEq base var then
      if let some k ← extractNatLit? exp then
        return ⟨[{ polyExp := Int.ofNat k, logExp := 0 }]⟩
    if let some logArg ← matchLog? base then
      if ← isDefEq logArg var then
        if let some m ← extractNatLit? exp then
          return ⟨[{ polyExp := 0, logExp := Int.ofNat m }]⟩
  if ← isDefEq e var then return ⟨[{ polyExp := 1, logExp := 0 }]⟩
  if let some logArg ← matchLog? e then
    if ← isDefEq logArg var then return ⟨[{ polyExp := 0, logExp := 1 }]⟩
  if ← isNumericLit? e then return ⟨[{ polyExp := 0, logExp := 0 }]⟩
  if !(e.hasAnyFVar (· == var.fvarId!)) then return ⟨[{ polyExp := 0, logExp := 0 }]⟩
  throwError m!"bigO: cannot parse sub-expression: {e}"

def parseLambdaToGrowth (fn : Expr) : MetaM (Option GrowthExpr) := do
  let tryParseLam (e : Expr) : MetaM (Option GrowthExpr) := do
    if let .lam name ty body bi := e then
      withLocalDecl name bi ty fun fvar => do
        return some (← parseExpr (body.instantiate1 fvar) fvar)
    else return none
  if let some r ← tryParseLam fn.consumeMData then return some r
  if let some r ← tryParseLam (← withReducible <| whnf fn) then return some r
  if let some r ← tryParseLam (← whnf fn) then return some r
  let fnType ← whnf (← inferType fn)
  if let .forallE name dom _ bi := fnType then
    withLocalDecl name bi dom fun fvar => do
      return some (← parseExpr (mkApp fn fvar) fvar)
  else return none
