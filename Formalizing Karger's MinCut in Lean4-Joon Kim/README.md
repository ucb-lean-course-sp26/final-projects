# Karger Algorithmic Trace: Human Proof Dependency Chart

This chart lists only the mathematical proof spine in
`karger_algorithmic_trace.lean`. It intentionally omits Lean plumbing lemmas
about subtypes, multiset enumeration, coercions, and finite-sum rearrangements.

## Main Theorem

The human-facing endpoint is:

```lean
adaptive_karger_trace_main
```

It packages two facts:

- A fixed positive min-cut survives the adaptive random contraction process with
  probability at least `2 / (n * (n - 1))`.
- Any adaptive graph trace of `n - 2` contractions ends with a two-vertex graph.

## Proof Spine

```mermaid
flowchart TD
  A["Imported graph facts"] --> B["survivingRun_edge_count_invariant"]
  B --> C["survivalProb_ge_factor"]
  C --> D["edgeChoiceSurvivalRatio_ge_factor"]
  D --> E["survivalEventProb_step_lower_bound"]
  E --> F["survivalEventProb_lower_bound"]
  F --> G["fixed_mincut_survival_probability_lower_bound"]

  H["contract_vertex_count"] --> I["graphAfterChoice_vertexCount_eq"]
  I --> J["kargerGraphRun_vertexCount_eq"]
  J --> K["kargerGraphTrace_full_output"]
  K --> L["adaptive_karger_trace_outputs_two_vertices"]

  G --> M["adaptive_karger_trace_main"]
  L --> M

  N["survivingStep_graphChoice"] --> O["survivingRun_graphRun"]
  O --> P["survivingTrace_toGraphTrace"]
```

## Important Dependencies

### Imported Graph Facts

These come from `karger_algorithmic`.

- `cut_size_preserved`: contracting a non-crossing edge preserves the fixed cut
  size.
- `mincut_preserved_of_non_crossing`: contracting a non-crossing edge preserves
  the min-cut property.
- `mincut_le_degree`: every vertex degree is at least the min-cut size.
- `edge_count_lower_bound`: handshaking turns the degree lower bound into
  `k * vertexCount ≤ 2 * edgeCount`.
- `contract_vertex_count`: each loopless contraction reduces the vertex count
  by one.
- `telescope_prod`: the usual product telescopes to `2 / (n * (n - 1))`.

### `survivingRun_edge_count_invariant`

Human role: preserves the key invariant after any sequence of contractions that
do not cross the fixed cut.

Depends on:

- `cut_size_preserved`
- `mincut_preserved_of_non_crossing`
- `mincut_le_degree`
- `edge_count_lower_bound`

### `survivalProb_ge_factor`

Human role: algebraic one-step estimate. If `c * n ≤ 2m`, then choosing a
non-cut edge has probability at least `(n - 2) / n`.

Depends on:

- the edge-count lower bound hypothesis
- real-number algebra

### `edgeChoiceSurvivalRatio_ge_factor`

Human role: translates the one-step estimate into the actual finite uniform
edge-occurrence sample space, including parallel edges.

Depends on:

- `survivalProb_ge_factor`
- `edge_count_lower_bound`
- `mincut_le_degree`
- the finite edge-choice ratio definitions

### `survivalEventProb_step_lower_bound`

Human role: conditional-probability multiplication step. If every surviving
branch has recursive success probability at least `B`, then the current state
has success probability at least `one_step_survival_ratio * B`.

Depends on:

- `edgeChoiceSurvivalRatio`
- the recursive definition `survivalEventProb`
- finite averaging over edge occurrences

### `survivalEventProb_lower_bound`

Human role: induction over the number of vertices. It combines the one-step
ratio lower bound with the recursive branch lower bound.

Depends on:

- `edgeChoiceSurvivalRatio_ge_factor`
- `survivalEventProb_step_lower_bound`
- `cut_size_preserved`
- `mincut_preserved_of_non_crossing`
- the arithmetic identity
  `((n - 2) / n) * (2 / ((n - 1) * (n - 2))) = 2 / (n * (n - 1))`

### `fixed_mincut_survival_probability_lower_bound`

Human role: readable wrapper for the final survival probability theorem from
the initial state.

Depends on:

- `survivalEventProb_lower_bound`

### `kargerGraphTrace_full_output`

Human role: verifies that the adaptive contraction trace has the expected
algorithmic output shape: after `n - 2` contractions, exactly two vertices
remain.

Depends on:

- `graphAfterChoice_vertexCount_eq`
- `kargerGraphRun_vertexCount_eq`

### `adaptive_karger_trace_outputs_two_vertices`

Human role: readable wrapper for graph-trace termination.

Depends on:

- `kargerGraphTrace_full_output`

### `survivingTrace_toGraphTrace`

Human role: connects the cut-surviving trace view back to the graph-only
algorithmic trace view.

Depends on:

- `survivingStep_graphChoice`
- `KargerGraphTrace`

### `adaptive_karger_trace_main`

Human role: single top-level theorem for the trace file.

Depends on:

- `fixed_mincut_survival_probability_lower_bound`
- `adaptive_karger_trace_outputs_two_vertices`

## What This Chart Omits

The full Lean dependency chart contains many useful formalization lemmas that
are not part of the mathematical proof narrative, including:

- converting `Multiset.toEnumFinset` membership into edge membership,
- proving filtered enum-cardinalities equal filtered multiset cardinalities,
- subtype casts between `edgeChoiceSpace` and `graphChoiceSpace`,
- finite-sum rewrites for `if` expressions,
- product congruence lemmas for the older trace-product formulation.

Those lemmas are necessary for Lean, but the proof above is the mathematical
story a human reader usually wants first.
