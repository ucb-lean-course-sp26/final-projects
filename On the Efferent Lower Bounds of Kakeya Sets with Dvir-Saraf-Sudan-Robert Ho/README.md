# Formalized Lower Bounds for Finite-Field Kakeya Sets

A Lean 4 formalization of the improved lower bound for finite-field Kakeya sets proved by Shubhangi Saraf and Madhu Sudan in *Improved Lower Bound on the Size of Kakeya Sets over Finite Fields* (2018).

The main theorem shows that there exist constants \(c_0, c_1 > 0\) such that every Kakeya set
\[
K \subseteq \mathbb{F}_q^n
\]
satisfies
\[
|K| \ge c_0 (c_1 q)^n.
\]

This formalization follows the multiplicity-based polynomial method from the paper and proves the explicit bound
\[
|K| \ge \left(\frac{q}{4}\right)^n,
\]
corresponding to \(c_0 = 1\) and \(c_1 = 1/4\).

## Highlights

- Formalization of the Saraf–Sudan improvement to Dvir's finite-field Kakeya theorem.
- Uses multiplicity vanishing, dimension counting, and homogeneous polynomials.
- Fully verified in Lean 4 with Mathlib.
- Main development is contained in `KakeyaMultiplicity.lean`.

## Main Theorem

```lean
theorem kakeya_lower_bound :
  ∃ c₀ c₁ : ℝ, c₀ > 0 ∧ c₁ > 0 ∧
    ∀ (F : Type*) [Field F] [Fintype F] (n : ℕ)
      (K : Set (Fin n → F)),
      IsKakeyaSet K →
        (Nat.card K : ℝ) ≥
          c₀ * (c₁ * (Fintype.card F : ℝ)) ^ n


## Repository Layout

```text
LeanProject/LeanProject.lean  -- Main formalization
README.md                     -- Project overview
LICENSE                       -- Apache 2.0 license
lakefile.lean                 -- Lake configuration
lean-toolchain                -- Lean version
lake-manifest.json            -- Dependency lock file
```

## Build

### Requirements

- Lean 4
- Lake
- Mathlib

### Compile

```bash
lake exe cache get
lake build
```

## Proof Strategy

1. Count monomials of bounded total degree.
2. Construct a nonzero polynomial vanishing with multiplicity `m` on the Kakeya set.
3. Restrict the polynomial to lines in every direction.
4. Show the restricted polynomial must vanish identically.
5. Conclude the top homogeneous component vanishes on all of `𝔽_q^n`.
6. Apply the finite-field vanishing lemma to derive a contradiction.

## Reference

Shubhangi Saraf and Madhu Sudan, *Improved Lower Bound on the Size of Kakeya Sets over Finite Fields*, arXiv:0808.2499.

https://arxiv.org/abs/0808.2499

## Author

Robert Ho

Copyright (c) 2026 Robert Ho.  
Released under the Apache 2.0 License.

