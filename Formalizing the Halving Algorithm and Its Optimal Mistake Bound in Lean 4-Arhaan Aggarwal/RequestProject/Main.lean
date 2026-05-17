import RequestProject.WeightedMajority
import RequestProject.Hoeffding
import RequestProject.Hedge

/-!
# Agnostic Learning: Weighted Majority and Hedge

Formalization of key results from online learning theory, covering:

1. **Weighted Majority Algorithm** (`RequestProject.WeightedMajority`)
   - Potential function argument (weight shrinkage per mistake)
   - Combined upper/lower bound: β^{M*} ≤ n · ((1+β)/2)^{M_WM}
   - Logarithmic mistake bound
   - Factor-2 lower bound for deterministic algorithms

2. **Hoeffding's Lemma** (`RequestProject.Hoeffding`)
   - Exponential convexity bound
   - Bernoulli MGF bound (the key technical lemma)
   - Weak Hoeffding bound (η²/2 constant)
   - Tight Hoeffding bound (η²/8 constant)

3. **Hedge Algorithm** (`RequestProject.Hedge`)
   - Exponential convexity bound (Hoeffding-type)
   - Hoeffding log-MGF bound
   - Potential function argument (log-weight tracking)
   - Generic regret bound: L_Hedge ≤ M* + (ln n)/η + η·T/8
   - Optimal regret with η = √(8 ln n / T): L_Hedge ≤ M* + √(2·T·ln n)
   - Average regret vanishes as T → ∞

Reference: "Agnostic Learning, Weighted Majority, and Hedge" by Arhaan Aggarwal
(COMPSCI 294-268 lecture notes)
-/
