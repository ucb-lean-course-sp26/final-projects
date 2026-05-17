# Razborov--Smolensky lower bound project

This Lean project formalizes the main Razborov--Smolensky argument separating `MOD q` from `AC⁰[p]` for distinct primes `p ≠ q`.

At a high level, the development proves the following pipeline:

```text
AC⁰[p] circuit
  ⇒ low-degree F_p-polynomial approximation
  ⇒ low-degree polynomial approximation to MOD q
  ⇒ low-degree approximation to the root product on {1,ω}ⁿ
  ⇒ contradiction by Smolensky's counting argument.
```

The final theorem currently has a quantitative, parameter-explicit form.  It does not hide the numerical estimates behind asymptotic notation; instead, it assumes the concrete Smolensky counting inequality as a hypothesis.  After instantiating that inequality with the standard estimates, it gives the usual lower bound

```text
MOD q ∉ AC⁰[p]
```

and, for fixed depth `h`, the familiar size lower bound

```text
size ≥ 2^{Ω(n^(1/(2h)))}.
```

## Main files

The active proof should be read through these files.

| File | Purpose |
| --- | --- |
| `Circuit.lean` | Basic feed-forward circuit model, gates, layers, evaluation, and the `onlyUsesGates` predicate. |
| `ACpApproxBasic_pointwise_v3.lean` | Gate-level approximation facts over `ZMod p`: exact `MOD p` gates and randomized low-degree approximants for Boolean `OR`/`AND`. |
| `ACpApproxCircuit_pointwise_v6.lean` | Composes gate approximants through circuit layers and proves pointwise polynomial-distribution approximation for circuit outputs. |
| `ACpApproxCircuit_pointwise_size_v3.lean` | Refines the approximation theorem so the error bound is expressed using circuit size. |
| `RazborovSmolenskyModqLowerBound_v19.lean` | Stable bridge from the AC⁰[p] approximation theorem to an abstract low-degree lower-bound interface; also contains the root-cube algebraic base. |
| `RazborovSmolenskyModqRoadmap_v18.lean` | Root-cube counting side: squarefree representatives, low-degree candidates, Hamming-ball bound, and the root-product lower bound. |
| `RazborovSmolenskyModqBooleanTransfer_v21.lean` | Boolean transfer from padded `MOD q` to the root product, and the final quantitative circuit lower bound. |


## The AC⁰[p] approximation side

The first part of the project proves that small `AC⁰[p]` circuits admit low-degree polynomial approximations over `F_p = ZMod p`.

The gate-level file proves approximants for the gate set

```lean
ACp_GateOps p
```

which consists of Boolean `AND`, Boolean `OR`, and `MOD p` gates.  The key idea is standard: `MOD p` is represented exactly over characteristic `p`, while `AND` and `OR` are represented by randomized low-degree polynomials with controlled pointwise error.

The circuit-level files then compose those gate approximations layer by layer.  The resulting approximation degree is packaged as

```lean
circuitDegreeBound p ℓ h = ((p - 1) * ℓ) ^ h
```

where `h` is the circuit depth and `ℓ` is the approximation parameter.  The size-aware version says, informally:

> If an `AC⁰[p]` circuit of depth `h` and size `s` computes a Boolean function, then there is a polynomial over `F_p` of degree at most `((p - 1)ℓ)^h` that disagrees with the circuit on at most about `s / 2^ℓ` of the Boolean inputs.

This is the upper-bound half of Razborov--Smolensky: `AC⁰[p]` circuits are approximable by low-degree `F_p` polynomials.

## The MOD q lower-bound side

For the lower-bound half, the project works over the finite field

```lean
K = ModqField p q = GaloisField p (q - 1),
```

which contains a nontrivial `q`-th root of unity `ω`.  The root cube is

```text
{1,ω}ⁿ ⊆ Kⁿ.
```

The central algebraic object is the root product

```text
x ↦ x₁ x₂ ⋯ xₙ.
```

On Boolean inputs embedded by `0 ↦ 1` and `1 ↦ ω`, this product is

```text
ω^(Hamming weight),
```

so it encodes Hamming weight modulo `q`.  This is the bridge between the root-cube problem and Boolean `MOD q`.

The root-cube argument proves two facts.

First, every function

```text
F : {1,ω}ⁿ → K
```

has a squarefree, multilinear polynomial representative on the cube.  The basic reason is that on the two-point set `{1,ω}`, every power `x^k` agrees with an affine-linear function of `x`.

Second, a multilinear polynomial can be split at degree `n/2`:

```text
F(x) = F₁(x) + (x₁⋯xₙ) · F₂(1 + ω⁻¹ - ω⁻¹x₁, ..., 1 + ω⁻¹ - ω⁻¹xₙ),
```

where both `F₁` and `F₂` have degree at most `n/2`.

Therefore, if the root product had a good degree-`d` approximant, then every function on `{1,ω}ⁿ` would have a good degree-`n/2 + d` approximant.  Smolensky's counting argument rules this out.

## The Smolensky counting bound

Here is the counting inequality in self-contained form.

Let

```text
M = 2^n
K = F_{p^(q-1)}
D = n/2 + d.
```

The number of all functions `{1,ω}ⁿ → K` is

```text
|K|^M.
```

The number of squarefree monomials of degree at most `D` is

```text
S(n,D) = Σ_{i=0}^{D} binom(n,i).
```

So the number of degree-`≤ D` squarefree polynomial functions is at most

```text
|K|^{S(n,D)}.
```

A Hamming ball of radius `e` around a function `{1,ω}ⁿ → K` has size at most

```text
Ball(M,e,K) = Σ_{t=0}^{e} binom(M,t) · |K|^t.
```

The Smolensky counting bound used by the project is the strict inequality

```text
|K|^M > |K|^{S(n,D)} · Ball(M,e,K).
```

Equivalently, it is enough to provide a bound `B` such that

```text
Σ_{t=0}^{e} binom(2^n,t) · |K|^t ≤ B
```

and

```text
|K|^(2^n) > |K|^{Σ_{i=0}^{D} binom(n,i)} · B.
```

The Lean statement uses the exact finite type

```lean
LowDegreeSupport n D → K
```

for the coefficient space, but this is bounded by the displayed binomial sum.

Asymptotically, if `d = o(√n)` and `e = o(2^n)`, then

```text
S(n, n/2 + d) ≤ 0.51 · 2^n
```

for large enough `n`, while the Hamming-ball factor contributes only

```text
|K|^{o(2^n)}.
```

Thus the left-hand side `|K|^(2^n)` dominates the number of low-degree candidates times all small error balls:

```text
|K|^{0.51·2^n} · binom(2^n, o(2^n)) · |K|^{o(2^n)} < |K|^{2^n}.
```

This is the counting step from Smolensky's proof.

## Boolean transfer

The Boolean transfer file proves that a low-degree approximant to padded Boolean `MOD q` would yield a low-degree approximant to the root product.

The padding uses `q - 1` extra Boolean variables.  For a residue `r`, fixing a suitable number of padding variables to `1` shifts Hamming weight residue `r` to residue `0 mod q`.  Thus one approximant to the zero-residue `MOD q` predicate on `n + q - 1` variables gives approximants for every residue class on the root cube.

The residue approximants are then recombined using

```text
x₁⋯xₙ = Σ_{r=0}^{q-1} ω^r · 1_{weight(x) ≡ r mod q}.
```

The error increases by at most a factor of `q`, by a union bound over the residue classes.

## Final quantitative theorem

The final theorem is

```lean
theorem MODq_notin_AC0p_quantitative
```

in `RazborovSmolenskyModqBooleanTransfer_v21.lean`.

In human language, it says the following.

Let `p` and `q` be distinct primes.  Let `F` be a depth-`h` `AC⁰[p]` circuit computing padded Boolean `MOD q` on `n + q - 1` inputs.  Fix an approximation parameter `ℓ`, and set

```text
d = ((p - 1)ℓ)^h.
```

Assume there are error/counting parameters `e` and `B` such that

```text
q · (δ · 2^(n+q-1)) ≤ e,
```

```text
Σ_{t=0}^{e} binom(2^n,t) · |F_{p^(q-1)}|^t ≤ B,
```

and

```text
|F_{p^(q-1)}|^(2^n)
  > |F_{p^(q-1)}|^{Σ_{i=0}^{n/2+d} binom(n,i)} · B.
```

Then the circuit size satisfies

```text
F.size ≥ δ · 2^ℓ.
```

Choosing `ℓ = Θ(n^(1/(2h)))` keeps `d = O(√n)`.  With the standard Smolensky counting estimates above, this gives

```text
F.size ≥ 2^{Ω(n^(1/(2h)))}
```

for fixed depth `h`.  In particular,

```text
MOD q ∉ AC⁰[p]
```

for distinct primes `p` and `q`.

