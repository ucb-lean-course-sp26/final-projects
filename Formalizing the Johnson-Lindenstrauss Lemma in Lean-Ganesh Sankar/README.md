# Johnson–Lindenstrauss in Lean 4 / Mathlib

**Author:** Ganesh Sankar  
**Course:** CS 294-268 (UC Berkeley, Spring 2026) · **Date:** May 2026

A formalization of the Johnson–Lindenstrauss flattening lemma: any finite
set of `n` points in a Euclidean space embeds into dimension
`k = O(log n / ε²)` via a random linear map that preserves all pairwise
squared distances up to factor `(1 ± ε)`.

The Gaussian path is **fully proved** end-to-end (no `sorry`, no `axiom`).
The Rademacher specialization — explicit `±1/√k` random matrix on a
nested-Pi sample space, with row-projection sub-Gaussian + exact variance
both proved from scratch — is also fully assembled. The only project-local
axiom along the Rademacher path is a single classical-fact axiom
(Hanson–Wright / Vershynin Lemma 2.7.6) used inside
`jl_concentration_single_subgaussian`.

## Build

From the project root:

```bash
lake build finalproject
```

The first build downloads Mathlib (~10 minutes); incremental builds take
~3 seconds. Build is **clean**: no errors, no warnings, no `sorry`s.

## Reading order

The four files in [main/](main/) form a linear chain — abstraction at
the top, the headline JL theorems at the bottom. Arrows are
`import` direction.

```
┌─────────────────────────────────────────────────────────────────┐
│  bernstein.lean                                                 │
│  HasBernsteinMGF predicate + iid closure + Bernstein tail       │
│  (distribution-agnostic abstraction; no JL content)             │
└────────────────────────────┬────────────────────────────────────┘
                             │ imported by
                             ▼
┌─────────────────────────────────────────────────────────────────┐
│  concentration_bound.lean                                       │
│  Single-vector concentration: ℙ[ |‖Ax‖²−‖x‖²| > ε‖x‖² ] ≤ …     │
│    • Gaussian-direct  (chi-squared MGF + Taylor inequality)     │
│    • abstract         (any HasBernsteinMGF instance)            │
└────────────────────────────┬────────────────────────────────────┘
                             │ imported by
                             ▼
┌─────────────────────────────────────────────────────────────────┐
│  rademacher.lean                                                │
│  Sub-Gaussian abstraction + Rademacher matrix specialization    │
│    • subgaussian_centered_sq_bernstein  (Hanson-Wright axiom)   │
│    • jl_concentration_single_subgaussian / _rademacher          │
│    • rademacherReal, radJointMeasure, radMatrix                 │
└────────────────────────────┬────────────────────────────────────┘
                             │ imported by
                             ▼
┌─────────────────────────────────────────────────────────────────┐
│  main.lean                                                      │
│  Headline JL theorems (union bound + probabilistic method)      │
│    • johnson_lindenstrauss               (Gaussian, axiom-free) │
│    • johnson_lindenstrauss_subgaussian   (Rademacher, +1 axiom) │
│    • dist / dim corollaries                                     │
└─────────────────────────────────────────────────────────────────┘
```

### Where each proof lives

The project proves three closely-related JL variants. Here's how they
map onto the file structure:

| Variant | Where the proof lives | Axiom posture |
| --- | --- | --- |
| **Gaussian JL** | `concentration_bound.lean` (chi-squared analysis) → `main.lean` §6–§7 (matrix construction + headline) | axiom-free |
| **Sub-Gaussian JL** (parametric) | `rademacher.lean` Part I (Hanson-Wright axiom + abstract concentration) → `main.lean` §4 + §7 (structural extraction + headline, internally instantiated with Rademacher) | uses Hanson-Wright |
| **Rademacher JL** (concrete instance) | `rademacher.lean` Part II (the `±1/√k` matrix, sub-Gaussian property + exact variance for row projections) feeding `jl_concentration_single_rademacher` | inherits Hanson-Wright |

The Gaussian and sub-Gaussian paths in `main.lean` share the same
union-bound + probabilistic-method skeleton, factored through the
private helper `jl_failure_bound_of_dim`. Only the per-distribution
concentration input differs.

### Two ways to read

- **Top-down (proof-first).** Start at `bernstein.lean` (~255 LoC) for
  the abstract Bernstein MGF condition, descend through
  `concentration_bound.lean` for the analytic core and
  `rademacher.lean` for the sub-Gaussian extension, and finish in
  `main.lean` for the headline JL theorems.
- **Bottom-up (theorem-first).** Open `main.lean`, jump to
  `theorem johnson_lindenstrauss` (or `_subgaussian`), and trace upward
  through the dependencies as they're invoked.

## File-by-file

Each file follows the same pattern: a one-line role, a table of the key
declarations, and a short note on how it fits into the chain.

### 1. [`main/bernstein.lean`](main/bernstein.lean) — abstraction layer

**Role:** a reusable "two-parameter sub-exponential" predicate,
distribution-agnostic, no JL content.

This file packages a generic concentration tool. Given a random variable
whose moment-generating function is bounded by a Gaussian envelope
`exp(c·t²)` on a finite radius `|t| ≤ tmax`, you automatically get
Chernoff-style tail bounds. The file states the predicate, shows it
closes under iid sums (parameter `c` adds linearly, `tmax` is preserved),
and derives a clean two-sided tail bound. Pure probability theory — no
mention of JL anywhere.

| Declaration | What it gives you |
| --- | --- |
| `HasBernsteinMGF X μ c tmax` | the predicate: `mgf X μ t ≤ exp(c·t²)` on `\|t\| ≤ tmax`, plus integrability |
| `.sum_of_iIndepFun` | iid closure — parameter `c` adds, `tmax` is preserved |
| `.measure_ge_le`, `.measure_le_le` | one-sided Bernstein/Chernoff tail bounds |
| `.measure_abs_gt_le` | two-sided tail bound |

**Why it's the architectural lever:** the JL concentration argument is
stated against `HasBernsteinMGF`, so plugging in a different distribution
only requires producing one new instance — the rest of the chain doesn't
change.

---

### 2. [`main/concentration_bound.lean`](main/concentration_bound.lean) — analytic core

**Role:** proves the single-vector concentration
`ℙ[ |‖Ax‖² − ‖x‖²| > ε‖x‖² ] ≤ 2·exp(−kε²/8)` for the iid `N(0, 1/k)`
matrix.

This is where the genuine analysis happens. For a fixed point `x`, the
random variable `‖Ax‖²` is a sum of `k` independent chi-squared terms
(each row's projection `(Ax)_i` is Gaussian, so `(Ax)_i²` is chi-squared
with one degree of freedom). The file proves this sum concentrates
exponentially around its mean by computing the chi-squared MGF in closed
form (via the Gaussian quadratic integral) and bounding it via a Taylor
inequality, then packages the result as a `HasBernsteinMGF` instance and
runs it through `bernstein.lean`'s tail-bound machinery. Two flavours
are exported: a Gaussian-specific one and a distribution-agnostic one.

| Declaration | What it gives you |
| --- | --- |
| `integral_exp_mul_sq_gaussianReal_zero` | **Gaussian quadratic integral**: `∫ exp(s·y²) ∂N(0,v) = (1−2sv)^{−1/2}` |
| `neg_log_one_sub_two_mul_le_two_sq` | **Taylor inequality**: `−s − ½ log(1−2s) ≤ 2s²` on `\|s\| ≤ 1/4` |
| `centered_chi_squared_step` | combines the two above into a `HasBernsteinMGF` instance for `Y² − 1/k` with `Y ~ N(0, 1/k)` |
| `rows_indep`, `sum_scaled_iid_gaussian_map` | rows of `Ax` are iid `N(0, ‖x‖²/k)` |
| `chi_squared_tail` | tail bound for `\|Σᵢ Yᵢ² − 1\| > ε`, the analytic heart |
| `jl_concentration_single_via_chi_squared` | the Gaussian-specific export, used by `main.lean` |
| `jl_concentration_single_via_bernstein` | the **distribution-agnostic** export — takes any `HasBernsteinMGF` on the centered row-square; used by `rademacher.lean` |

**Why two exports?** `_via_chi_squared` is the direct Gaussian path
(axiom-free). `_via_bernstein` is parametric in the row-square's MGF,
which is what makes the sub-Gaussian extension possible.

---

### 3. [`main/main.lean`](main/main.lean) — the Gaussian JL theorem

**Role:** assembles single-vector concentration + union bound +
probabilistic method into the headline embedding theorem.

This file is the JL pipeline at the global level. Single-vector
concentration says one fixed `x` is preserved with high probability; a
union bound over the `n²` pairs of points lifts that to all pairs
simultaneously; the probabilistic method then turns "with positive
probability" into "an explicit embedding exists." The file also constructs
the iid Gaussian matrix as a concrete probability space (nested
`Measure.pi`) so the abstract theorem becomes a fully realized statement
with no quantification over distributions left in the hypotheses.

| Declaration | What it gives you |
| --- | --- |
| `JLDistortion`, `IsJLEmbedding`, `BadPair` | notation for embedding correctness |
| `jl_concentration_single` | thin wrapper invoking `concentration_bound.lean`'s Gaussian export |
| `jl_union_bound` | union bound over the `\|V\|²` ordered pairs |
| `johnson_lindenstrauss_of_gaussian` | structural witness extraction: concentration + failure-prob `< 1` ⇒ ∃ embedding |
| `exists_iid_gaussian_matrix` | builds the iid Gaussian matrix on `Fin k → Fin d → ℝ` via nested `Measure.pi` |
| **`johnson_lindenstrauss`** | **headline theorem (Gaussian)** with explicit bound `k ≥ 32·log n / ε²` |
| `johnson_lindenstrauss_of_subgaussian` | structural sub-Gaussian analog of `_of_gaussian` (uses Hanson-Wright axiom) |
| **`johnson_lindenstrauss_subgaussian`** | **headline theorem (sub-Gaussian)**, instantiated with the Rademacher `±1/√k` matrix from `rademacher.lean`. Same `k ≥ 32·log n / ε²` bound, recovers Achlioptas's variant. |
| `johnson_lindenstrauss_dist` | distance-form corollary (square-root applied) of the Gaussian version |
| `johnson_lindenstrauss_dim_bound` | minimal `k₀` is logarithmic in `n`, inverse-quadratic in `ε` |

**On the constant 32:** chosen so that `|V|² · 2 · exp(−kε²/8) ≤ 1/2`,
keeping the numerical bookkeeping clean. Tighter constants are possible
(Dasgupta–Gupta achieve `4`) but make the proof noisier.

---

### 4. [`main/rademacher.lean`](main/rademacher.lean) — sub-Gaussian + Rademacher

**Role:** plugs into `_via_bernstein` to give a JL concentration bound
for **any** sub-Gaussian matrix, then instantiates concretely for the
Rademacher (`±1/√k`) case.

This file is the architectural payoff: the same JL machinery extends to
non-Gaussian random matrices with no rewrite of the concentration /
union-bound / probabilistic-method core — only the per-distribution MGF
input differs. It builds an explicit `±1/√k` Rademacher matrix on a
nested-Pi sample space, proves each row projection is sub-Gaussian via
Hoeffding's lemma applied to bounded summands, and computes the row
variance exactly via `IndepFun.variance_sum`. A single classical-fact
axiom (Hanson–Wright / Vershynin 2.7.6) converts the per-row sub-Gaussian
property into the Bernstein MGF instance the abstract concentration
theorem demands; everything else is fully proved.

#### 4a. Sub-Gaussian abstraction layer

| Declaration | Status |
| --- | --- |
| `subgaussian_centered_sq_bernstein` | **axiom** (Hanson-Wright / Vershynin 2.7.6): sub-Gaussian `Z` with variance `σ²` ⇒ `Z² − σ²` has Bernstein MGF `(2σ⁴, 1/(4σ²))`. The project's only axiom. Positive-`t` proof sketched in the docstring; negative-`t` blocked on Mathlib's missing Orlicz norms. |
| `jl_concentration_single_subgaussian` | **proved** — distribution-agnostic JL concentration; composes the axiom with `_via_bernstein`. |

#### 4b. Rademacher distribution + matrix

| Declaration | What it gives you (all proved, no new axioms) |
| --- | --- |
| `rademacherReal` | distribution `½ δ₋₁ + ½ δ₊₁` on `ℝ` |
| `rademacherReal_mem_Icc`, `integral_id_rademacherReal`, `integral_sq_rademacherReal` | bounded in `[-1, 1]`, mean `0`, second moment `1` |
| `hasSubgaussianMGF_id_rademacherReal` | identity is sub-Gaussian with parameter `1` (Hoeffding) |
| `radJointMeasure` | nested Pi-product measure on `Fin k → Fin d → ℝ` (iid Rademacher entries) |
| `radJointMeasure_entry_marginal`, `..._row_iid`, `..._rows_iid` | each entry is Rademacher, within-row iid, across-row iid |
| `radMatrix` | the matrix `A ω i j = ω i j / √k` |

#### 4c. Row-projection lemmas (the key chain)

| Declaration | What it gives you |
| --- | --- |
| `hasSubgaussianMGF_row_proj` | row projection is sub-Gaussian with parameter `‖x‖²/k` (Hoeffding per summand + `sum_of_iIndepFun`) |
| `variance_row_proj`, `integral_row_proj`, `integral_sq_row_proj` | `Var[(Ax)_i] = ∫ ((Ax)_i)² = ‖x‖²/k` (via `IndepFun.variance_sum`) |
| `radMatrix_proj_meas`, `radMatrix_proj_indep` | measurability + across-row independence of the row projections |
| **`jl_concentration_single_rademacher`** | **headline Rademacher bound**: `ℙ[ε‖x‖² < \|‖Ax‖² − ‖x‖²\|] ≤ 2 exp(−kε²/8)`. Recovers Achlioptas's `±1` variant. Inherits the Hanson-Wright axiom from `jl_concentration_single_subgaussian`. |

## Axiom and `sorry` audit

Every Lean theorem rests on a set of axioms. Running
`#print axioms <theoremName>` lists them all — including any `sorry`
(which surfaces as `sorryAx`) and any user-declared axioms. Three
axioms are universally accepted as Lean's foundation:
`propext`, `Classical.choice`, and `Quot.sound`. Anything beyond those
three is something the project is asking you to take on faith.

This section names exactly what the project takes on faith and what it
does not. You can verify any line below by running `#print axioms` on
the corresponding theorem.

### What's fully proved (only foundational axioms)

The following theorems all report **`{propext, Classical.choice, Quot.sound}`**
and nothing else:

- `johnson_lindenstrauss` and its corollaries (`_dist`, `_dim_bound`)
- the entire `concentration_bound.lean` chain
- the entire `bernstein.lean` machinery
- the Rademacher infrastructure: `rademacherReal`, `radJointMeasure`,
  `radMatrix`, `hasSubgaussianMGF_row_proj`, `variance_row_proj`,
  `integral_sq_row_proj`, and supporting lemmas

No `sorry`s anywhere in the project.

### The single project-local axiom

The sub-Gaussian path declares **one** axiom:

> `subgaussian_centered_sq_bernstein` — Vershynin, *High-Dimensional
> Probability*, Lemma 2.7.6 (the scalar case of Hanson-Wright):
> sub-Gaussian `Z` with variance `σ²` ⇒ `Z² − σ²` has Bernstein MGF
> `(2σ⁴, 1/(4σ²))`.

It propagates to `jl_concentration_single_subgaussian` and from there
to `jl_concentration_single_rademacher`. The axiom's docstring sketches
the positive-`t` half of the proof; the negative-`t` half is blocked on
Orlicz `ψ_p`-norms not yet present in Mathlib.

### Quick verification

```lean
#print axioms johnson_lindenstrauss
-- {propext, Classical.choice, Quot.sound}

#print axioms jl_concentration_single_rademacher
-- {propext, subgaussian_centered_sq_bernstein, Classical.choice, Quot.sound}
```
