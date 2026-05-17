Name:     Prastik Mohanraj
Term:     Spring 2026
Course:   CS 294-268: Proving TCS and Math Theorems in Lean

# Property Testing in Lean 4

A Lean 4 / Mathlib formalization of property testing results for Boolean functions, built around discrete Fourier analysis.

## Overview

The project formalizes three property tests.

1. **The BLR linearity test** for functions `f : {0,1}ⁿ → {0,1}` — both completeness (linear functions accept with probability 1) and soundness (functions ε-far from every linear function accept with probability ≤ 1 − ε).
2. **The BLR linearity test over `ℤ_k`**, generalizing the analysis to functions `f : ℤ_kⁿ → ℤ_k` for arbitrary `k ≥ 2`. Soundness here is proved through harmonic analysis using complex `k`-th roots of unity, and the resulting bound depends on the totient `φ(k)`, recovering the prime-field bound `((p−1)/p)(1 − cos(2π/p)) ε` as a special case.
3. **Low-degree (Reed–Muller) testing** for functions `f : {0,1}ⁿ → {0,1}` via the multiplicative-derivative / Gowers-norm test. The framework, completeness, qualitative soundness, and the Fourier-analytic bounds are all formalized; two `sorry`s remain in the quantitative soundness bound (see below).

The common analytic backbone — characters, expectations, inner products, Parseval, and the convolution theorem — is developed from scratch in each setting rather than imported from Mathlib's general harmonic analysis, keeping the proofs self-contained and pedagogically clear.

## Files

The files are intended to be read in the order below. Each builds on the previous ones.

### `BoolFourier.lean`

Discrete Fourier analysis on the Boolean hypercube `{0,1}ⁿ`, viewed as `F₂ⁿ`. Sets up:

- **Sets:** symmetric difference of finite sets and the lemmas needed to drive orthogonality.
- **Hypercube:** `hypercube n := Fin n → Bool`, the all-zeros vector, pointwise XOR, and the `Bool → ℝ` embedding sending `false ↦ +1` and `true ↦ −1`. This embedding turns XOR into multiplication, which is what makes Fourier analysis on `F₂ⁿ` work.
- **Boolean functions:** real-valued functions on the hypercube together with expectation, inner product, squared `L²` norm, and convolution under the uniform measure.
- **Characters:** the Fourier characters `χ_S(x) = ∏_{i∈S} (−1)^{x_i}`, their multiplicativity (`χ_S · χ_T = χ_{S Δ T}`), and the orthonormality relations `⟨χ_S, χ_T⟩ = δ_{S,T}`.
- **Fourier coefficients:** `f̂(S) = ⟨f, χ_S⟩`, the Fourier expansion `f = ∑_S f̂(S) χ_S`, **Parseval** (`∑_S f̂(S)² = ‖f‖₂²`), and the **convolution theorem** (`(f∗g)^(S) = f̂(S) · ĝ(S)`).

### `BoolBLR.lean`

The BLR linearity test for `f : F₂ⁿ → F₂`. Builds on `BoolFourier`.

- **Linear functions:** the definition `f(x ⊕ y) = f(x) ⊕ f(y)`, the `±1` lift `(−1)^{f(x)}`, the relative distance `bool_dist f g`, and the predicate `epsilon_far_from_linear`. Proves the key correspondence: `f` is linear if and only if its `±1` lift is exactly some character `χ_S`.
- **The BLR test:** `BLR_accept_prob f` is the probability that `f(x ⊕ y) = f(x) ⊕ f(y)` over uniform `x, y`. Proves the Fourier identity
  `Pr[accept] = (1 + ∑_S f̂(S)³) / 2`,
  the per-coefficient bound `f̂(S) ≤ 1 − 2ε` whenever `f` is ε-far from every linear function, and combines these via Parseval to obtain `∑_S f̂(S)³ ≤ 1 − 2ε`.
- **Main theorems:** `BLR_completeness` (linear functions pass with probability 1) and `BLR_soundness` (functions ε-far from linear pass with probability ≤ 1 − ε).

### `ZkFourier.lean`

The same Fourier-analytic toolkit as `BoolFourier`, but lifted from `F₂` to an arbitrary `ℤ_k` for `k ≥ 2`. Now the codomain is `ℂ` rather than `ℝ`, and the analogue of `(−1)^{x_i}` is `ω_k = exp(2πi/k)`.

- **Domain:** `ZkVec k n := Fin n → ZMod k`, with the inherited `AddCommGroup` and `Module (ZMod k)` structure.
- **Embedding:** the primitive `k`-th root of unity `ω_k` and the lift `toOmega : ZMod k → ℂ`, `a ↦ ω_k^a`. Proves that this embedding is a homomorphism (`ω_k^{a+b} = ω_k^a · ω_k^b`), that conjugation corresponds to negation, that `|ω_k^a| = 1`, and the geometric-sum identity `∑_a ω_k^{ja} = k · 𝟙[j = 0]`, which is the engine behind orthogonality in this setting.
- **Functions, characters, Fourier coefficients:** the analogues of everything in `BoolFourier` — expectation, complex inner product, `L²` norm, convolution; characters `χ_s(x) = ω_k^{s·x}` indexed by `s ∈ ZkVec k n`, and the corresponding orthogonality, Fourier expansion, **Parseval**, and **convolution theorem**.

### `ZkBLR.lean`

The BLR linearity test for `f : ℤ_kⁿ → ℤ_k`. Builds on `ZkFourier`.

- **Linear functions:** `f(x + y) = f(x) + f(y)`, the lift `lift_omega f x = ω_k^{f(x)}`, the distance `zk_dist`, and the predicate `epsilon_far_from_linear`. Proves the correspondence between linear functions and dot-products `x ↦ s · x`. Also handles normalization (`f(0) = 0`), which is automatic for linear `f`.
- **Fourier bounds:** the geometric bound `Re[ω_k^a] ≤ cos(2π/k)` for `a ≠ 0`, which converts ε-farness from a single character into an upper bound on the real part of the corresponding Fourier coefficient.
- **The BLR test:** `BLR_accept_prob` and the key identity expressing it as a weighted Fourier sum
  `Pr[accept] = (1/k) · ∑_j ∑_s |f̂_j(s)|² Re[f̂_j(s)]`,
  where `f̂_j(s)` is the `s`-th Fourier coefficient of `x ↦ ω_k^{j·f(x)}`. Proves a Parseval identity for each lift, and analyzes the contributions of the `j = 0` term, units, and non-units separately.
- **Main theorems:** `BLR_completeness`; the prime-case soundness `BLR_soundness_prime` with bound `1 − ((p−1)/p)(1 − cos(2π/p))ε`; and the general soundness `BLR_soundness_general` with bound `1 − (φ(k)/k)(1 − cos(2π/k))ε`. The general bound recovers the prime-case bound as a special case.

### `LowDegree.lean`

Low-degree (Reed–Muller) testing for `f : F₂ⁿ → F₂` via multiplicative derivatives and the Gowers `U^{d+1}` norm. Builds on both `BoolFourier` and `BoolBLR`.

- **Hypercube algebra and Gowers products:** the multiplicative derivative `(Δ_h f)(x) = f(x) f(x ⊕ h)` and its iterated form `gowers_product f k x (h₁,…,h_k) = ∏_{ω ∈ {0,1}^k} f(x ⊕ ω·h)`.
- **Polynomial degree:** the definition `is_degree_le f d` saying that all `(d+1)`-fold multiplicative derivatives of `f` equal `1`. Proves that degree-`0` functions are exactly the constants, that linear functions have degree ≤ 1, and that degree-1 functions are affine.
- **Reed–Muller codes:** `RM(d, n)` as the set of degree ≤ `d` Boolean functions, with monotonicity in `d` and the inclusion of linear functions in `RM(1, n)`.
- **Gowers norms:** `‖f‖_{U^k}^{2^k}` defined as the average Gowers product, with the key facts `‖f‖_{U^{d+1}} = 1 ↔ deg(f) ≤ d`, the Fourier identity `‖f‖_{U²}^4 = ∑_S f̂(S)^4`, and the `±1`-norm bound `‖f‖_{U^k} ≤ 1`.
- **The test:** `degree_test_accept_prob d f` is the probability the `(d+1)`-fold derivative is `1`, with the identity
  `Pr[accept] = (1 + ‖f‖_{U^{d+1}}^{2^{d+1}}) / 2`.
  Proves **completeness** (`degree_test_completeness`) and **qualitative soundness** (`degree_test_qualitative_soundness`, accept probability strictly less than 1 when `f` is not low-degree).
- **Fourier coefficient bounds:** for `d ≥ 1`, ε-farness from degree ≤ `d` implies `|f̂(S)| ≤ 1 − 2ε` for every `S`. This gives the full **base case** `‖f‖_{U²}^4 ≤ 1 − 2ε`.
- **Quantitative soundness (partial):** the file contains the full statement of the quantitative soundness theorem and the inductive scaffolding around it. Two `sorry`s remain:
  - `gowers_norm_le_of_far` for `d ≥ 2`: the inductive step requires the derivative distance lemma (formalized only in statement, with its proof also a `sorry`) and an inverse-theorem-style argument following Bhattacharyya–Kopparty–Schoenebeck–Sudan–Zuckerman (STOC 2010).
  - `degree_test_quantitative_soundness`: would follow directly from `gowers_norm_le_of_far` together with the accept-probability identity.

## Build

The project depends on a recent version of Mathlib. Each file imports `Mathlib` directly; the cross-file imports are
`BoolBLR → BoolFourier`, `ZkBLR → ZkFourier`, and `LowDegree → BoolFourier, BoolBLR`.
