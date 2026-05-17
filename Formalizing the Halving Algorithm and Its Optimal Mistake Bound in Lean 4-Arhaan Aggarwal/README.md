# RequestProject

A Lean 4 / mathlib formalization of core results from online learning theory, focused on finite hypothesis classes and expert-advice algorithms.

The project covers two related settings:

1. **Realizable online binary prediction**, where one hypothesis in the finite class is perfectly correct.
2. **Agnostic online learning**, where no expert is assumed perfect and the learner competes with the best expert in hindsight.

The formalized algorithms and proof tools include the **Halving Algorithm**, **Weighted Majority**, **Hoeffding-style log-MGF inequalities**, and **Hedge**.

---

## Repository layout

All Lean source files should live under the `RequestProject/` folder:

```text
.
├── lakefile.toml
├── lake-manifest.json
├── lean-toolchain
└── RequestProject/
    ├── Halving.lean
    ├── WeightedMajority.lean
    ├── Hoeffding.lean
    ├── Hedge.lean
    └── Main.lean
```

The Lake configuration names the Lean library `RequestProject` and includes modules matching the glob `RequestProject.+`.

---

## Toolchain and dependencies

This project is pinned to:

```text
leanprover/lean4:v4.28.0
```

The main dependency is:

```text
mathlib v4.28.0
```

These are specified in `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

---

## Building the project

From the repository root, run:

```bash
lake exe cache get
lake build
```

The first command downloads cached mathlib build artifacts when available. The second command checks the Lean files.

You can also build a specific module, for example:

```bash
lake build RequestProject.Halving
lake build RequestProject.Hedge
```

---

## Modules

| Module | Main contents |
| --- | --- |
| `RequestProject.Halving` | Formalization of the Halving Algorithm in the realizable setting. Defines version-space voting and updating, proves that each mistake halves the version space, and proves the mistake bound. |
| `RequestProject.WeightedMajority` | Potential-function proof skeleton for Weighted Majority. Proves weight shrinkage, the combined potential bound, the logarithmic mistake-bound form, and a simple deterministic factor-2 lower-bound witness. |
| `RequestProject.Hoeffding` | Supporting analytic inequalities, including exponential convexity, affine bounds for weighted exponentials, weak and tight Hoeffding-style log-MGF bounds. |
| `RequestProject.Hedge` | Potential-function proof for Hedge, including the one-step potential inequality, generic regret bound, optimized regret bound, and average-regret statement. |
| `RequestProject.Main` | Aggregating module for the agnostic-learning development: imports `WeightedMajority`, `Hoeffding`, and `Hedge`. |

Note: `RequestProject.Main` currently does **not** import `RequestProject.Halving`. If you want `import RequestProject.Main` to load every development in the repository, add:

```lean
import RequestProject.Halving
```

at the top of `RequestProject/Main.lean`.

---

## Key declarations

### Halving

The Halving development is namespaced under `Halving`.

Important declarations include:

```lean
Halving.voteFor
Halving.predict
Halving.update
Halving.mistake_halves
Halving.mistakes_bound
Halving.halving_bound
```

The main theorem states that, in the realizable setting, the Halving Algorithm makes at most logarithmically many mistakes:

```lean
#check Halving.halving_bound
-- Halving.mistakes eval target H xs ≤ Nat.log 2 H.card
```

### Weighted Majority

Important declarations include:

```lean
wm_weight_shrinkage
wm_weight_upper_bound
wm_combined_potential_bound
wm_mistake_bound_log
deterministic_factor2_lower_bound
```

The central logarithmic form is:

```lean
theorem wm_mistake_bound_log
    (n : ℕ) (hn : 1 < n)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (M_star M_WM : ℕ)
    (h : β ^ M_star ≤ (n : ℝ) * ((1 + β) / 2) ^ M_WM) :
    (M_WM : ℝ) * Real.log (2 / (1 + β)) ≤
      Real.log (n : ℝ) + (M_star : ℝ) * Real.log (1 / β)
```

This corresponds to the standard potential argument behind the bound

```text
M_WM ≤ 2(1 + ε) M* + O(log n / ε).
```

### Hoeffding

Important declarations include:

```lean
exp_convexity_bound'
weighted_exp_le_affine
hoeffding_log_mgf_weak
bernoulli_mgf_bound
hoeffding_log_mgf_tight
```

The tight log-MGF bound has the form:

```lean
Real.log (∑ i, p i * Real.exp (-η * ℓ i)) ≤
  -η * (∑ i, p i * ℓ i) + η ^ 2 / 8
```

for a probability distribution `p`, losses `ℓ i ∈ [0, 1]`, and learning rate `η > 0`.

### Hedge

Important declarations include:

```lean
hoeffding_log_mgf
hedge_potential_step
hedge_potential_telescope
hedge_regret_bound
hedge_optimal_regret
hedge_average_regret_vanishes
```

The generic Hedge regret theorem proves:

```lean
L_Hedge ≤ M_star + Real.log (n : ℝ) / η + η * (T : ℝ) / 8
```

The optimized regret theorem proves:

```lean
L_Hedge ≤ M_star + Real.sqrt (2 * (T : ℝ) * Real.log (n : ℝ))
```

which gives vanishing average regret after dividing by `T`.

---

## Mathematical background

The formalization follows the standard progression:

```text
Halving
  eliminate inconsistent hypotheses
  realizable setting
  mistakes ≤ log₂ |H|

Weighted Majority
  downweight mistaken experts
  agnostic deterministic setting
  M_WM ≲ 2 M* + logarithmic overhead

Hedge
  randomize using exponential weights
  agnostic randomized setting
  expected loss ≤ M* + O(√(T log n))
```

The project uses potential functions throughout:

- Halving tracks the size of the version space.
- Weighted Majority tracks total expert weight.
- Hedge tracks the logarithm of total exponential weight.

---

## Using the library

In another Lean file, import the module you need:

```lean
import RequestProject.Halving
import RequestProject.WeightedMajority
import RequestProject.Hoeffding
import RequestProject.Hedge
```

Then inspect declarations with `#check`:

```lean
#check Halving.halving_bound
#check wm_mistake_bound_log
#check hoeffding_log_mgf_tight
#check hedge_optimal_regret
```

---

## Project status and scope

This repository is primarily a theorem-proving project, not an executable machine-learning implementation.

The Halving file defines an explicit mistake-counting recursion over a finite list of examples. The Weighted Majority and Hedge files focus on the analytic and potential-function inequalities that imply the usual online-learning guarantees.

Possible extensions:

- Add an executable Weighted Majority update loop.
- Add an executable Hedge update loop over finite experts.
- Put the Weighted Majority, Hoeffding, and Hedge declarations into explicit namespaces.
- Import `RequestProject.Halving` from `RequestProject.Main` if `Main` should aggregate every module.
- Add more examples showing how the formal theorems instantiate on small finite expert classes.

---

## References

This project is based on lecture-note material about:

- The Halving Algorithm and its optimality bound.
- Agnostic learning, Weighted Majority, and Hedge.

The main mathematical guarantees formalized here are:

```text
Halving:           mistakes ≤ log₂ |H|
Weighted Majority: M_WM ≤ 2(1 + ε) M* + O(log n / ε)
Hedge:             E[M_Hedge] ≤ M* + O(√(T log n))
```

---
