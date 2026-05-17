/-
Copyright (c) 2026 Arnav Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arnav Mehta
-/

/-
  Tests.lean — Test suite for the bigO tactic.
-/

import BigOTactic.Tactic

open Asymptotics Filter

section Tests

-- set_option trace.bigO.debug true

-- ══ Reflexivity ══
example : (fun n : ℝ => n ^ 2) =O[atTop] (fun n => n ^ 2) := by bigO
example : (fun n : ℝ => n) =O[atTop] (fun n => n) := by bigO

-- ══ Pure polynomial ══
example : (fun n : ℝ => n ^ 2) =O[atTop] (fun n => n ^ 3) := by bigO
example : (fun n : ℝ => n ^ 2) =O[atTop] (fun n => n ^ 9) := by bigO
example : (fun n : ℝ => n ^ 3) =O[atTop] (fun n => n ^ 100) := by bigO

-- ══ Constant ══
example : (fun _ : ℝ => (1 : ℝ)) =O[atTop] (fun n => n) := by bigO
example : (fun _ : ℝ => (42 : ℝ)) =O[atTop] (fun n => n ^ 2) := by bigO

-- ══ Log ══
example : (fun n : ℝ => Real.log n) =O[atTop] (fun n => n) := by bigO
example : (fun n : ℝ => Real.log n) =O[atTop] (fun n => n ^ 3) := by bigO

-- ══ Sums ══
example : (fun n : ℝ => n ^ 2 + n) =O[atTop] (fun n => n ^ 2) := by bigO
example : (fun n : ℝ => n ^ 2 + 1) =O[atTop] (fun n => n ^ 2) := by bigO
example : (fun n : ℝ => n ^ 3 + n ^ 2 + n + 1) =O[atTop] (fun n => n ^ 3) := by bigO

-- ══ Mixed sums with log ══
example : (fun n : ℝ => n ^ 3 + Real.log n + n ^ 2) =O[atTop] (fun n => n ^ 3) := by bigO

-- ══ Large exponent gaps ══
example : (fun n : ℝ => n + n ^ 9) =O[atTop] (fun n => n ^ 9) := by bigO
example : (fun n : ℝ => n) =O[atTop] (fun n => n ^ 9) := by bigO
example : (fun n : ℝ => n ^ 100) =O[atTop] (fun n => n ^ 1000):= by bigO

-- ══ Log powers ══
example : (fun n : ℝ => (Real.log n) ^ 2) =O[atTop] (fun n => n) := by bigO
example : (fun n : ℝ => (Real.log n) ^ 5) =O[atTop] (fun n => n ^ 3) := by bigO

-- ══ Log vs log ══
example : (fun n : ℝ => Real.log n) =O[atTop] (fun n => (Real.log n) ^ 2) := by bigO
example : (fun n : ℝ => (Real.log n) ^ 2) =O[atTop] (fun n => (Real.log n) ^ 5) := by bigO

-- ══ Poly * log ══
example : (fun n : ℝ => n * Real.log n) =O[atTop] (fun n => n ^ 2) := by bigO
example : (fun n : ℝ => n ^ 2 * (Real.log n) ^ 3) =O[atTop] (fun n => n ^ 5) := by bigO

-- ══ Poly * log vs poly * log ══
example :
  (fun n : ℝ => n ^ 2 * Real.log n)
    =O[atTop] (fun n => n ^ 2 * (Real.log n) ^ 3) := by bigO

example :
  (fun n : ℝ => n ^ 3 * (Real.log n) ^ 2)
    =O[atTop] (fun n => n ^ 3 * (Real.log n) ^ 5) := by bigO

-- ══ Mixed dominant term selection ══
example :
  (fun n : ℝ => n^2 + n * Real.log n + (Real.log n)^5)
    =O[atTop] (fun n => n^2) := by bigO

example :
  (fun n : ℝ => n^3 + n^2 * Real.log n + n)
    =O[atTop] (fun n => n^3) := by bigO

-- ══ Constants mixed with everything ══
example :
  (fun n : ℝ => 7 + n + (Real.log n)^3)
    =O[atTop] (fun n => n) := by bigO

-- ══ Edge: constant vs log ══
example :
  (fun _ : ℝ => (5 : ℝ))
    =O[atTop] (fun n => Real.log n + n) := by bigO

-- ══ Edge: single log dominating sum RHS ══
example :
  (fun n : ℝ => Real.log n)
    =O[atTop] (fun n => n + (Real.log n)^2) := by bigO

-- ══ Larger combinations ══
example :
  (fun n : ℝ => n^5 + n^3 * (Real.log n)^2 + (Real.log n)^10 + 1)
    =O[atTop] (fun n => n^5) := by bigO

-- ══ Stress: many terms ══
example :
  (fun n : ℝ =>
    n^6 + n^5 + n^4 + n^3 + n^2 + n + 1 + (Real.log n)^7)
    =O[atTop] (fun n => n^6) := by bigO

-- ══ Normalization: power collection ══
example : (fun n : ℝ => n^8 * n^8) =O[atTop] (fun n => n^100) := by bigO
example : (fun n : ℝ => n * n) =O[atTop] (fun n => n^3) := by bigO

-- ══ Normalization: nested compound products ══
example :
  (fun n : ℝ => (n^8 * Real.log n) * n)
    =O[atTop] (fun n => n^100) := by bigO

example :
  (fun n : ℝ => n * Real.log n * n^2)
    =O[atTop] (fun n => n^5) := by bigO

-- ══ Normalization: distribution of products over sums ══
example :
  (fun n : ℝ => (n^2 + 1) * Real.log n)
    =O[atTop] (fun n => n^3) := by bigO

example :
  (fun n : ℝ => ((n^3 * n^2) * n + (n * n * n^2 * n)) *
                 (n^2 + n + 1) * n * (n^3 + n^2) * Real.log n +
                 ((Real.log n)^4 * (Real.log n)^3) +
                 (n * n) * (n * n) * (n * n) +
                 (1 + 1 + 1) * n^12)
    =O[atTop] (fun n => n^13) := by bigO

example :
  (fun n : ℝ => ((n^3 * n) + (n * n * n^2 * n)) *
                 (n^2 + n + 1) * n * (n^3 + n^2) * Real.log n +
                 ((Real.log n)^4 * (Real.log n)^3) +
                 (n * n) * (n * n) * (n * n) +
                 (1 + 1 + 1) * n^12)
    =O[atTop] (fun n => n^13) := by bigO

example :
(fun n : ℝ => ((n^3 + n^3) + (n * n * n^2 * n)) *
                 (n^2 + n + 1) * n * (n^3 + n^2) * Real.log n +
                 ((Real.log n)^4 * (Real.log n)^3) +
                 (n * n) * (n * n) * (n * n) +
                 (1 + 1 + 1) * n^12)
    =O[atTop] (fun n => n^13) := by bigO

-- ══ Expected failures (uncomment to test error messages) ══
-- example : (fun n : ℝ => n^4) =O[atTop] (fun n => n^3) := by bigO
-- example : (fun n : ℝ => n^2 + n^3) =O[atTop] (fun n => n^2) := by bigO
-- example : (fun n : ℝ => n^2 * Real.log n) =O[atTop] (fun n => n^2) := by bigO

-- example :
--   (fun n : ℝ => (Real.log n)^5)
--     =O[atTop] (fun n => (Real.log n)^2) := by bigO

end Tests
