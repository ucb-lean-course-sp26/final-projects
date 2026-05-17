import Mathlib
import RequestProject.Hoeffding

open Finset BigOperators Real

noncomputable section

/-!
# Hedge Algorithm: Regret Bound

We formalize the potential function proof of the Hedge algorithm's regret bound
from online learning theory.

## Setup
- `n` experts over `T` rounds
- Expert losses ℓ_{i,t} ∈ [0,1]
- Hedge maintains weights w_i, updated by w_i ← w_i · exp(-η · ℓ_i)
- The algorithm samples expert i with probability p_i = w_i / Σ w_j
- Expected loss per round: L_t = Σ p_i · ℓ_i

## Key Inequality (Hoeffding-type)
For losses in [0,1]:
  ln(Σ p_i · exp(-η · ℓ_i)) ≤ -η · Σ p_i · ℓ_i + η²/8

## Main Results

* `exp_convexity_bound`: For x ∈ [0,1], exp(-ηx) ≤ 1 - (1 - exp(-η))x
  (by convexity of exp)

* `hedge_potential_step`: Single-round potential decrease bound

* `hedge_regret_from_potential`: From the potential inequality,
    L_Hedge ≤ M* + (ln n)/η + η·T/8

* `hedge_optimal_regret`: With optimal η = √(8 ln n / T),
    L_Hedge ≤ M* + √(2 · T · ln n)
-/

/-
============================================================================
Exponential convexity bound
============================================================================

By convexity of the exponential function, for x ∈ [0,1] and η > 0:
    exp(-η · x) ≤ 1 - (1 - exp(-η)) · x

    Proof: exp(-η · ·) is convex, so it lies below the chord between
    (0, exp(0)) = (0, 1) and (1, exp(-η)).
    The chord at x is: 1·(1-x) + exp(-η)·x = 1 - (1 - exp(-η))·x
-/
theorem exp_convexity_bound (η x : ℝ) (hη : 0 < η) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-η * x) ≤ 1 - (1 - Real.exp (-η)) * x := by
  -- By Jensen's inequality for the convex function $f(x) = \exp(-ηx)$:
  have h_jensen : Real.exp (x * (-η) + (1 - x) * 0) ≤ x * Real.exp (-η) + (1 - x) * Real.exp (0) := by
    -- The exponential function is convex, so we can apply Jensen's inequality.
    have h_convex : ConvexOn ℝ (Set.univ : Set ℝ) Real.exp := by
      exact convexOn_exp;
    exact h_convex.2 trivial trivial ( by linarith ) ( by linarith ) ( by linarith );
  convert h_jensen using 1 <;> norm_num <;> ring

/-
============================================================================
Hoeffding-type bound for log moment generating function
============================================================================

Hoeffding's inequality for bounded random variables:
    For p a probability distribution on {1,...,n} and ℓ_i ∈ [0,1],
    ln(Σ p_i · exp(-η · ℓ_i)) ≤ -η · (Σ p_i · ℓ_i) + η²/8

    This is the key technical lemma in the Hedge analysis.
-/
theorem hoeffding_log_mgf
    {n : ℕ} (hn : 0 < n)
    (p : Fin n → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (ℓ : Fin n → ℝ) (hℓ_nonneg : ∀ i, 0 ≤ ℓ i) (hℓ_le : ∀ i, ℓ i ≤ 1)
    (η : ℝ) (hη : 0 < η) :
    Real.log (∑ i, p i * Real.exp (-η * ℓ i)) ≤
      -η * (∑ i, p i * ℓ i) + η ^ 2 / 8 := by
  exact hoeffding_log_mgf_tight hn p hp_nonneg hp_sum ℓ hℓ_nonneg hℓ_le η hη

/-
============================================================================
Hedge potential function argument
============================================================================

The Hedge potential function decreases in a controlled way each round.
    ln(W_{t+1}) - ln(W_t) = ln(Σ p_i · exp(-η · ℓ_i)) ≤ -η · L_t + η²/8
-/
theorem hedge_potential_step
    (W_t W_next : ℝ) (hW : 0 < W_t)
    (L_t : ℝ) (η : ℝ) (hη : 0 < η)
    (h : Real.log W_next - Real.log W_t ≤ -η * L_t + η ^ 2 / 8)
    (hW_next : 0 < W_next) :
    Real.log W_next ≤ Real.log W_t - η * L_t + η ^ 2 / 8 := by
  linarith

/-
Telescoping the per-round potential bound over T rounds:
    ln(W_T) ≤ ln(n) - η · L_Hedge + η² · T / 8
-/
theorem hedge_potential_telescope
    (n : ℕ) (hn : 0 < n) (T : ℕ)
    (η : ℝ) (hη : 0 < η)
    (L_Hedge : ℝ)
    -- The combined telescoped inequality
    (h_telescope : Real.log (n : ℝ) - η * L_Hedge + η ^ 2 * (T : ℝ) / 8 ≥ 0)
    -- Best expert lower bound
    (M_star : ℝ) (hM : 0 ≤ M_star)
    (h_lower : -η * M_star ≤ Real.log (n : ℝ) - η * L_Hedge + η ^ 2 * (T : ℝ) / 8) :
    η * L_Hedge ≤ η * M_star + Real.log (n : ℝ) + η ^ 2 * (T : ℝ) / 8 := by
  linarith

/-
============================================================================
Main Hedge regret bound
============================================================================

The Hedge regret bound derived from the potential function argument:
    L_Hedge ≤ M* + (ln n)/η + η·T/8

    This follows directly from the potential inequality:
    -η·M* ≤ ln(n) - η·L_Hedge + η²·T/8
    by rearranging and dividing by η.
-/
theorem hedge_regret_bound
    (η : ℝ) (hη : 0 < η)
    (n : ℕ) (hn : 0 < n)
    (T : ℕ)
    (M_star : ℝ) (hM : 0 ≤ M_star)
    (L_Hedge : ℝ)
    -- The core potential inequality (combining upper and lower bounds)
    (h_potential : -η * M_star ≤ Real.log (n : ℝ) - η * L_Hedge + η ^ 2 * (T : ℝ) / 8) :
    L_Hedge ≤ M_star + Real.log (n : ℝ) / η + η * (T : ℝ) / 8 := by
  nlinarith [ mul_div_cancel₀ ( Real.log n ) hη.ne' ]

/-
============================================================================
Optimal learning rate and final bound
============================================================================

With the optimal learning rate η = √(8 ln(n) / T), the Hedge regret bound becomes
    L_Hedge ≤ M* + √(2 · T · ln n)

    Proof: Substituting η = √(8 ln n / T) into L_Hedge ≤ M* + ln(n)/η + η·T/8:
    - ln(n)/η = ln(n) / √(8 ln n / T) = √(T · ln n / 8) · √(ln n / ln n) = √(T ln n / 8)
    - η·T/8 = √(8 ln n / T) · T/8 = √(T ln n / 8)
    - Total extra = 2 · √(T ln n / 8) = √(T ln n / 2)
-/
theorem hedge_optimal_regret
    (n : ℕ) (hn : 1 < n)
    (T : ℕ) (hT : 0 < T)
    (M_star : ℝ) (_hM : 0 ≤ M_star)
    (L_Hedge : ℝ)
    -- For all positive η, the generic bound holds
    (h_bound : ∀ η : ℝ, 0 < η →
      L_Hedge ≤ M_star + Real.log (n : ℝ) / η + η * (T : ℝ) / 8) :
    L_Hedge ≤ M_star + Real.sqrt (2 * (T : ℝ) * Real.log (n : ℝ)) := by
  refine le_trans ( h_bound ( Real.sqrt ( 2 * Real.log n / T ) ) ?_ ) ?_;
  · exact Real.sqrt_pos.mpr ( div_pos ( mul_pos zero_lt_two ( Real.log_pos ( Nat.one_lt_cast.mpr hn ) ) ) ( Nat.cast_pos.mpr hT ) );
  · rw [ add_assoc ];
    gcongr;
    rw [ div_add_div, div_le_iff₀ ] <;> ring <;> norm_num;
    · norm_num [ mul_pow, mul_assoc, mul_comm, mul_left_comm, hT.ne', Real.log_nonneg ( Nat.one_le_cast.mpr hn.le ) ];
      linarith [ Real.log_nonneg ( Nat.one_le_cast.mpr hn.le ) ];
    · exact mul_pos ( Real.sqrt_pos.mpr ( Real.log_pos ( Nat.one_lt_cast.mpr hn ) ) ) ( inv_pos.mpr ( Real.sqrt_pos.mpr ( Nat.cast_pos.mpr hT ) ) );
    · exact ⟨ ne_of_gt <| Real.sqrt_pos.mpr <| Real.log_pos <| Nat.one_lt_cast.mpr hn, hT.ne' ⟩

/-
============================================================================
Asymptotic interpretation: average regret vanishes
============================================================================

The average regret L_Hedge/T - M*/T vanishes as T → ∞.
    Specifically, L_Hedge/T ≤ M*/T + √(2 ln n / T).

    This is the key agnostic learning guarantee: Hedge's average error
    approaches the average error of the best expert in the class.
-/
theorem hedge_average_regret_vanishes
    (n : ℕ) (_hn : 1 < n)
    (T : ℕ) (hT : 0 < T)
    (M_star L_Hedge : ℝ)
    (_hM : 0 ≤ M_star)
    (h : L_Hedge ≤ M_star + Real.sqrt (2 * (T : ℝ) * Real.log (n : ℝ))) :
    L_Hedge / (T : ℝ) ≤ M_star / (T : ℝ) + Real.sqrt (2 * Real.log (n : ℝ) / (T : ℝ)) := by
  convert div_le_div_of_nonneg_right h ( Nat.cast_nonneg T ) using 1;
  rw [ add_div, show ( 2 * Real.log n / T : ℝ ) = ( 2 * T * Real.log n ) / T ^ 2 by rw [ div_eq_div_iff ] <;> ring <;> positivity, Real.sqrt_div' _ ( by positivity ), Real.sqrt_sq ( by positivity ) ]

end
