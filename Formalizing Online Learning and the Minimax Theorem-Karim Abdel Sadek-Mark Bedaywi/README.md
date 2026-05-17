# OnlineLearning

Authors: Karim Abdel Sadek and Mark Bedaywi

This repository is a Lean 4 formalization of several basic results in online
learning and game theory.  We start from the finite-expert Hedge
algorithm, prove regret guarantees for it, and then use those guarantees as a
tool for the minimax theorem.

The repository is intended to be checked with Lean 4.28.0 and the mathlib
revision pinned by `lake-manifest.json`.

## What Is Formalized

The formalization has five parts.

1. **Finite expert learning.**
   We define a finite sequence of loss vectors, the Hedge weights, the Hedge
   distribution, the cumulative loss of Hedge, the loss of the best expert in
   hindsight, and regret.  The main theorem is a pathwise regret bound: for
   every valid loss sequence with losses in `[0, 1]`, Hedge has regret at most
   `log N / eta + eta * T / 8`.

2. **Adaptive adversaries as generated episodes.**
   We add an explicit interaction model where a learner policy receives the
   past loss history and an adaptive adversary chooses the next loss vector
   after seeing the learner's current mixed strategy. This interaction
   generates an ordinary valid loss sequence, so the existing pathwise Hedge
   theorem applies directly.

3. **Convex prediction losses.**
   We connect the abstract expert-loss theorem to the prediction-space setting
   from the project writeup.  If the expert predictions lie in a convex subset
   of `R` and the loss is convex in the prediction variable, Jensen's inequality
   bounds the loss of the weighted-average Hedge prediction by the expected
   expert loss.

4. **Finite zero-sum games and minimax.**
   We formalize finite zero-sum games, mixed strategies, best responses, weak
   duality, empirical strategies, and the standard no-regret proof of
   approximate minimax.  The column player is implemented as a best-response to
   the row player's Hedge distribution at each round. We also formalize the notion
   of a coarse correlated equilibrium (CCE) and prove that best-response best-response
   dynamics converge to a CCE.

5. **Convex-compact minimax.**
   We formalize two routes toward the convex-compact minimax theorem:
   a Hahn-Banach/separation route and a no-regret/finite-approximation route
   based on the Cesa-Bianchi-Lugosi Theorem 7.1 proof strategy.


## An Error in Cesa-Bianchi and Lugosi (2006)

In an effort to formalize the proof of Sion's minimax theorem using the no-regret
best-response dynamics in Cesa-Bianchi and Lugosi (2006), Theorem 7.1, we found
a mistake at the final line of the proof.

Cesa-Bianchi and Lugosi build a finite ε-net of `X`, run Hedge on it against
the column's best response, and then let the net mesh shrink to recover the
full minimax equality on `X × Y`. This last step silently uses uniform
equicontinuity of `f` in `x`, but the textbook hypothesis only gives the
pointwise version:

```
∀y, ∀ε > 0, ∃ρ(ε, y) > 0, ∀x, x' ∈ X: d(x, x') < ρ(ε, y) ⇒ |f(x, y) − f(x', y)| < ε,
```

whereas the limit step actually needs

```
∀ε > 0, ∃ρ > 0, ∀y ∈ Y, ∀x, x' ∈ X: d(x, x') < ρ ⇒ |f(x, y) − f(x', y)| < ε.
```

The only difference is the position of `∀y`: the textbook lets `ρ` depend on
`y`, while the limit step needs a single `ρ` that works for all `y`
simultaneously.  Without compactness of `Y` this stronger form is not free.

This is the gap encoded by `Theorem71CompactApproximation` in
`OnlineLearning/ConvexMinimaxNoRegret.lean`.  Our no-regret route closes
only under strengthened hypotheses (compact `Y` plus joint continuity on
`X × Y`, which yield uniform equicontinuity by Heine-Cantor); see
`convex_compact_minimax_noRegret_jointCompact_normalized`.  The
unconditional `convex_compact_minimax` is proved instead through the standard
Hahn-Banach/separation route in `OnlineLearning/ConvexMinimaxSeparation.lean`,
which avoids the troubled limit step entirely (see Komiya, H. (1988),
https://projecteuclid.org/journals/kodai-mathematical-journal/volume-11/issue-1/Elementary-proof-for-Sions-minimax-theorem/10.2996/kmj/1138038812.pdf).

While No-regret best-response dynamics are powerful enough to show Von-Neumann's
minimax theorem, moving to continuous actions spaces where one of the action
spaces is compact, it is not clear whether no-regret dynamics are powerful enough
to show whether such a theorem is true. This is very interesting in its own right.


## Making the Adversary Adaptive

The Hedge proof is intentionally stated over arbitrary valid loss sequences,
not over a particular adversary object.  This makes the theorem stronger and
easier to reuse: any process that generates a valid sequence can be plugged into
the theorem.

After the presentation, we used this added layer to prove that hedge is no-regret
for adaptive adversaries as well as to the previous oblivious only proof.
A learner policy and adversary recursively generate losses round by round.  The
only property needed to apply Hedge is `episodeLossSeq_valid`, which follows
from the adversary's range condition.  The adaptive adversary may see the
learner's mixed strategy before choosing the next loss vector, but of course
does not see draw of the learner's strategy.


## Build Instructions

To build the whole project:

```bash
lake build
```

To check the root module directly:

```bash
lake env lean OnlineLearning.lean
```

To check one module, for example the adaptive-episode layer:

```bash
lake env lean OnlineLearning/Episode.lean
```


## AI Usage

The formalizations of the proofs in this repository were generated by Codex.
The theorem proofs are taken from the Cesa-Bianchi and Lugosi (2006) book
`Predictions, Learning, and Games', namely Corollary 2.2, Theorem 2.2,
and Theorem 7.1 (which has a mistake in the end). The definitions, theorem statements,
and errors in the minimax were verified by hand.







# Appendix:

Here is a description of each of the files in the repository.

## `OnlineLearning/Hedge.lean`

Defines the finite expert setting and proves the main Hedge bounds.  Important
declarations include:

- `LossSeq`: Type of length-`T` loss sequences for `N` experts (`Fin T → Fin N → ℝ`).
- `LossSeq.Valid`: Predicate that every loss entry lies in `[0, 1]`.
- `hedgeDist`: The Hedge mixed strategy at round `t`, exponential weights normalized over experts.
- `hedgeLoss`: Hedge's expected loss at one round under its current distribution.
- `hedgeCumLoss`: Sum of Hedge's per-round expected losses over the horizon.
- `bestExpertLoss`: Cumulative loss of the best expert in hindsight, `⨅ i, cumLoss ℓ T i`.
- `regret`: Difference between Hedge's cumulative loss and the best-expert loss.
- `hedge_regret_bound`: Pathwise regret bound `(ln N)/η + ηT/2` for `η ∈ (0, 1]` and any valid loss sequence.
- `hedge_regret_bound_tight`: Tight pathwise regret bound `(ln N)/η + ηT/8` via Hoeffding's lemma, valid for any `η > 0`.
- `hedge_regret_tight_optimal`: With `η = √(8 ln N / T)`, the tight bound specializes to `√((T/2) ln N)`.

## `OnlineLearning/Episode.lean`

Defines an online interaction layer on top of the pathwise Hedge theorem.
Important declarations include:

- `LossHistory`: A length-`t` history of past loss vectors observed by the learner.
- `LearnerPolicy`: A history-dependent rule producing a mixed strategy each round.
- `AdaptiveAdversary`: A function from history and the learner's current distribution to the next loss vector.
- `hedgePolicy`: Hedge as a `LearnerPolicy`.
- `episodeLossNat`: Loss vector at natural-number round `t` generated by running a policy against an adversary.
- `episodeLossSeq`: The realized `LossSeq` over `T` rounds of online interaction.
- `Episode`: Bundles a learner, adversary, and the realized loss sequence with a consistency proof.
- `episodeLossSeq_valid`: Generated episodes always produce a valid loss sequence.
- `hedge_regret_bound_tight_episode`: Tight Hedge regret bound applied to the realized sequence of an adaptive episode.
- `hedge_regret_bound_tight_of_episode`: Same tight bound for any `Episode` whose learner is `hedgePolicy`.

This file does not reprove Hedge.  Instead, it formalizes the reduction
from an adaptive adversary to a realized valid loss sequence.

## `OnlineLearning/ConvexPrediction.lean`

Connects Hedge's expert-loss theorem to convex prediction-space losses.  The key
technical lemma is the Jensen bridge:

- `hedgePrediction_loss_le_hedgeLoss`: The round-loss of Hedge's weighted-average prediction is at most Hedge's expected expert loss.

The main prediction-space regret theorems are:

- `hedgePrediction_regret_bound_tight`: Prediction-space tight regret bound, obtained by combining Jensen with `hedge_regret_bound_tight`.
- `hedgePrediction_regret_tight_optimal`: Prediction-space `√((T/2) ln N)` bound at `η = √(8 ln N / T)`.

## `OnlineLearning/Minimax.lean`

Formalizes finite zero-sum games and the no-regret construction used to obtain
approximate minimax.  Important declarations include:

- `ZeroSumGame`: A finite two-player zero-sum game with payoffs in `[0, 1]`.
- `MixedStrategy`: A probability distribution over `Fin n`.
- `bestColumn`: A pure column action minimizing payoff against a row mixed strategy.
- `bestRow`: A pure row action maximizing payoff against a column mixed strategy.
- `weak_duality`: For any `p, q`, `⨅ j, payoffVsPure(p, j) ≤ ⨆ i, pureVsPayoff(i, q)`.
- `ZeroSumGame.toLossSeq`: The valid `[0, 1]` loss sequence `1 - payoff(i, j_t)` induced by a column response sequence.
- `hedgeResponseNat`: Online column responses where, at each round, the column player best-responds to Hedge's prefix mixed row strategy.
- `regret_to_payoff`: Translates a row-player loss-regret bound into a payoff comparison against the column's actions.
- `hedge_construction`: Builds explicit `(p, q)` such that `payoffVsPure(p, j) + (ln M)/(ηT) + η/8 ≥ pureVsPayoff(i, q)` for all `i, j`.
- `approx_minimax`: For every `ε > 0`, there exist `(p, q)` with `payoffVsPure(p, j) + ε ≥ pureVsPayoff(i, q)`.

## `OnlineLearning/CCE.lean`

Defines coarse correlated equilibria for finite two-player games and empirical
joint distributions generated by play.  Important declarations include:

- `Game`: A finite two-player game with separate row/column utilities, both maximizers.
- `JointDistribution`: A probability distribution over action profiles `Fin M × Fin N`.
- `IsCoarseCorrelatedEquilibrium`: No unilateral deviation to a fixed pure action improves either player's expected utility.
- `IsApproxCoarseCorrelatedEquilibrium`: The CCE condition with slack `ε`.
- `empiricalJoint`: The time-averaged joint distribution from independent per-round mixed strategies.

## `OnlineLearning/ConvexMinimaxCore.lean`

Contains the common definitions and lemmas shared by both convex-compact
minimax routes.  This includes finite lower and upper values, convex-compact
hypotheses, sampled-game lemmas, weak minimax, and compactness/sublevel
infrastructure.

## `OnlineLearning/ConvexMinimaxSeparation.lean`

Proves the convex-compact minimax theorem through the finite-sublevel
Hahn-Banach/separation argument.  This is the current canonical route used by
`OnlineLearning/ConvexMinimax.lean`.

## `OnlineLearning/ConvexMinimaxNoRegret.lean`

Formalizes the no-regret/finite-approximation route.  It separates the argument
into:

- a finite-row no-regret ingredient,
- a compact approximation ingredient,
- an assembly theorem combining the two.

The file also proves a joint-continuity/compact-`Y` variant where uniform
continuity on the compact product `X x Y` supplies the finite-net approximation.

## `OnlineLearning/ConvexMinimax.lean`

Imports both convex-compact minimax routes and exposes the canonical theorem:

- `convex_compact_minimax`: The convex-compact minimax equality `⨅ x, ⨆ y, f x y = ⨆ y, ⨅ x, f x y` under the standard hypotheses.

## `OnlineLearning.lean`

The root module.