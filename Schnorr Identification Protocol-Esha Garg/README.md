# Schnorr Identification Protocol in Lean 4

Formalization of the algebraic core of the Schnorr identification
protocol: completeness, special soundness, and honest-verifier zero
knowledge.

CS 294-268 final project, Spring 2026.

## The protocol

A three-move identification protocol over a cyclic group `G = ⟨g⟩` of
prime order `q`. The prover holds a witness `w ∈ ZMod q`; the public
key is `pk = g^w`. A run consists of:

1. **Commit.** Prover samples randomness `r ∈ ZMod q` and sends `a := g^r`.
2. **Challenge.** Verifier sends a random `c ∈ ZMod q`.
3. **Respond.** Prover sends `s := r + c·w (mod q)`.

The verifier accepts iff `g^s = a · pk^c`.

## What is proven

All three theorems live in `Schnorr.lean` under the `Schnorr` namespace.
The shared setup is `[CommGroup G]`, `[Fact q.Prime]`, `g : G`, plus a
per-theorem hypothesis `orderOf g = q`.

**`schnorr_completeness`** — an honest run always verifies. For all
`w r c : ZMod q`,
```
g ^ (r + c·w).val = g^r.val * (g^w.val)^c.val.
```

**`schnorr_soundness`** (special soundness) — two accepting transcripts
sharing the commitment but with distinct challenges recover the witness.
Given accepting transcripts `(a, c₁, s₁)` and `(a, c₂, s₂)` with
`c₁ ≠ c₂`,
```
(s₁ − s₂) / (c₁ − c₂) = w   in ZMod q.
```

**`schnorr_hvzk`** (pointwise HVZK) — the simulator's transcript
function equals the honest one after a bijective reindexing of the
randomness. For every `w c : ZMod q`,
```
(fun r => honest g w r c)
  = (fun r => simulate g (g^w.val) c (reindex w c r))
```
where `reindex w c : ZMod q ≃ ZMod q` is `r ↦ r + c·w`. The simulator
does not use the witness.

## Scope

This is the **algebraic core** — three pure equations. It is not a
complete Schnorr formalization. Out of scope:

- **Bellare–Goldreich proof of knowledge** (rewinding, expected-time
  extractor, `2^(-t)` knowledge error). Our soundness theorem is
  *special* soundness — the two-transcript extractor only.
- **Malicious-verifier full zero knowledge.** The HVZK statement
  quantifies over a fixed `c` per the honest-verifier contract; full ZK
  against an adversarial `c = f(a)` is a different theorem (and not
  satisfied by Schnorr without modification).
- **Probabilistic distributions.** No `PMF`, no measure theory. HVZK is
  stated as equality of functions on the sample space `ZMod q` after
  bijective reindexing — distribution equality on a finite uniform space
  reduced to its algebraic content.

## Building

```
lake exe cache get
lake build
```
