# BigOTactic

A proof-term-driven `bigO` tactic for Lean 4 / Mathlib that closes goals of the form:

```lean
f =O[atTop] g
```

where `f` and `g` are built from polynomials, logarithms, products, and sums over `ℝ`.

## Usage

```lean
import BigOTactic.Tactic

example : (fun n : ℝ => n^3 + n^2 * Real.log n + 1) =O[atTop] (fun n => n^3) := by bigO
```

## Project structure

| File | Contents |
|------|----------|
| `Lemmas.lean` | Helper theorems proven once at compile time (poly, log, sum bounds) |
| `GrowthTerm.lean` | `GrowthTerm` / `GrowthExpr` types and canonical lambda builder |
| `Parser.lean` | Lean `Expr` → `GrowthExpr` parser |
| `GoalMatch.lean` | Pattern matching for `f =O[l] g` goals |
| `ProofBuilder.lean` | Proof term construction via `mkAppM` + `mkDecideProof` |
| `Tactic.lean` | `elab "bigO"` entry point |
| `Tests.lean` | Full test suite |

## How it works

1. **Parse** — both sides of the goal are walked as `Expr` trees and converted to `GrowthExpr` (a list of `(polyExp, logExp)` pairs representing n^k · (log n)^m terms).
2. **Compare** — the dominant term of the RHS is identified; every LHS term is checked to be ≤ it in the lexicographic (polyExp, logExp) order.
3. **Build proof** — helper lemmas in `Lemmas.lean` are assembled via `mkAppM`. Arithmetic side conditions (`a < b`, `a ≤ b`) are discharged by `mkDecideProof`. No `evalTactic` is used for Big-O reasoning.
4. **Fallback** — if direct proof fails (e.g. non-canonical products like `n^8 * n^8`), the tactic normalises the LHS to canonical form and uses `IsBigO.congr_left` + `ring_nf`.

## Debug tracing

```lean
set_option trace.bigO.debug true
```
