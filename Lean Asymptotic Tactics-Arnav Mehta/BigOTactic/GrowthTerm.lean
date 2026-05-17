/-
Copyright (c) 2026 Arnav Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arnav Mehta
-/

/-
  GrowthTerm.lean — Growth term representation and canonical lambda builder.

  A GrowthTerm encodes n^k * (log n)^m as a (polyExp, logExp) pair.
  GrowthExpr is a sum of GrowthTerms, representing the asymptotic structure
  of a function.
-/

import BigOTactic.Lemmas

open Lean Meta

structure GrowthTerm where
  polyExp : Int
  logExp  : Int
  deriving Repr, BEq, Inhabited

namespace GrowthTerm

def le (a b : GrowthTerm) : Bool :=
  if a.polyExp < b.polyExp then true
  else if a.polyExp == b.polyExp then a.logExp ≤ b.logExp
  else false

def lt (a b : GrowthTerm) : Bool :=
  if a.polyExp < b.polyExp then true
  else if a.polyExp == b.polyExp then a.logExp < b.logExp
  else false

inductive Comparison where
  | equal | polyLt | polyEqLogLe | impossible
  deriving Repr

def compare (a b : GrowthTerm) : Comparison :=
  if a.polyExp == b.polyExp && a.logExp == b.logExp then .equal
  else if a.polyExp < b.polyExp then .polyLt
  else if a.polyExp == b.polyExp && a.logExp ≤ b.logExp then .polyEqLogLe
  else .impossible

end GrowthTerm

structure GrowthExpr where
  terms : List GrowthTerm
  deriving Repr

def GrowthExpr.dominant (ge : GrowthExpr) : GrowthTerm :=
  ge.terms.foldl (fun best t => if GrowthTerm.lt best t then t else best)
    { polyExp := -1000, logExp := -1000 }

/-- Convert a GrowthTerm back to a canonical Lean expression body.
    Produces forms matching what proveLeaf expects:
    bare `n` not `n^1`, bare `log n` not `(log n)^1`. -/
private def growthTermToExpr (t : GrowthTerm) (var : Expr) : MetaM Expr := do
  let k := t.polyExp.toNat
  let m := t.logExp.toNat
  let polyPart : Option Expr ←
    if k == 0 then pure none
    else if k == 1 then pure (some var)
    else pure (some (← mkAppM ``HPow.hPow #[var, mkNatLit k]))
  let logPart : Option Expr ←
    if m == 0 then pure none
    else do
      let logVar ← mkAppM ``Real.log #[var]
      if m == 1 then pure (some logVar)
      else pure (some (← mkAppM ``HPow.hPow #[logVar, mkNatLit m]))
  match polyPart, logPart with
  | none, none =>
    return ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkNatLit 1, none]
  | some p, none => return p
  | none, some l => return l
  | some p, some l => mkAppM ``HMul.hMul #[p, l]

/-- Build a lambda `fun n : ℝ => canonicalBody(n)` from a list of GrowthTerms. -/
def buildCanonicalLambda (terms : List GrowthTerm) (originalLam : Expr)
    : MetaM Expr := do
  let tryBuild (e : Expr) : MetaM (Option Expr) := do
    match e with
    | .lam name ty _body bi =>
      withLocalDecl name bi ty fun fvar => do
        match terms with
        | [] => return none
        | [t] =>
          let body ← growthTermToExpr t fvar
          return some (← mkLambdaFVars #[fvar] body)
        | t :: ts =>
          let mut body ← growthTermToExpr t fvar
          for t' in ts do
            let term ← growthTermToExpr t' fvar
            body ← mkAppM ``HAdd.hAdd #[body, term]
          return some (← mkLambdaFVars #[fvar] body)
    | _ => return none
  if let some r ← tryBuild originalLam.consumeMData then return r
  if let some r ← tryBuild (← withReducible <| whnf originalLam) then return r
  withLocalDeclD `n (mkConst ``Real) fun var => do
    match terms with
    | [] => throwError "bigO: empty term list"
    | [t] =>
      let body ← growthTermToExpr t var
      mkLambdaFVars #[var] body
    | t :: ts =>
      let mut body ← growthTermToExpr t var
      for t' in ts do
        let term ← growthTermToExpr t' var
        body ← mkAppM ``HAdd.hAdd #[body, term]
      mkLambdaFVars #[var] body
