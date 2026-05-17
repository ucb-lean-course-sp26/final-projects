/-
Copyright (c) 2026 Karim Abdel Sadek and Mark Bedaywi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karim Abdel Sadek, Mark Bedaywi
-/

import OnlineLearning.ConvexMinimaxCore
import OnlineLearning.ConvexMinimaxNoRegret
import OnlineLearning.ConvexMinimaxSeparation

open Real Finset BigOperators

namespace OnlineLearning

/-!
## Convex-Compact Minimax

This file is here so the final theorem has one clear place to live.  We have
two different ways of organizing the convex-compact minimax proof, but a reader
should not have to remember which proof file contains the version we want to
use.  Instead, they can import this file and use `convex_compact_minimax`.

* `OnlineLearning.ConvexMinimaxSeparation` contains the Hahn-Banach/separation
  proof through finite sublevel intersections.
* `OnlineLearning.ConvexMinimaxNoRegret` contains the Cesa-Bianchi--Lugosi
  Theorem 7.1 route, the normalized finite no-regret ingredient, and a
  compact-`Y`/joint-continuity finite-net variant exposed as
  `convex_compact_minimax_noRegret_jointCompact_normalized`.

The theorem below uses the separation route, because that is the completed
route with the original hypotheses.  If we later improve the no-regret route,
we can change this file without changing the public theorem name.
-/

/-- Public convex-compact minimax theorem for this project.

The hypotheses are bundled in `ConvexCompactMinimaxHypotheses`: nonempty compact
convex row set, nonempty convex column set, boundedness, convexity in the row
variable, concavity in the column variable, and the relevant continuity
assumptions.  The conclusion `ConvexCompactMinimaxStatement` is the equality of
the upper and lower values.

This theorem is intentionally a thin wrapper.  It hides the proof-route choice
from downstream files and currently delegates to the completed separation proof. -/
theorem convex_compact_minimax {X Y : Set ℝ} {f : ℝ → ℝ → ℝ}
    (h : ConvexCompactMinimaxHypotheses X Y f) :
    ConvexCompactMinimaxStatement X Y f := by
  -- Keep the public theorem independent of proof-route details.  At present,
  -- the separation proof is the strongest completed route.
  exact convex_compact_minimax_by_separation h

end OnlineLearning
