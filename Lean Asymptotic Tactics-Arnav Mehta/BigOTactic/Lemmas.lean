/-
Copyright (c) 2026 Arnav Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arnav Mehta
-/

/-
  Lemmas.lean — Helper lemmas for the bigO tactic.

  Each lemma covers one GrowthTerm comparison case and is proven once at
  compile time. The tactic references them via mkAppM at runtime.
-/

import Mathlib

open Asymptotics Filter

/-- Real.log n =O(n^k) for k ≥ 1. -/
theorem bigO_log_poly {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℝ => Real.log n) =O[atTop] (fun n => n ^ k) := by
  apply IsBigO.of_bound 1
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [one_mul, Real.norm_eq_abs]
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog_le : Real.log x ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hx0] at this; linarith
  have hlog_nn : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hlog_nn, abs_of_nonneg (by positivity)]
  calc Real.log x ≤ x := hlog_le
    _ = x ^ 1 := (pow_one x).symm
    _ ≤ x ^ k := by gcongr

/-- (Real.log n)^m =O(n^k) for k ≥ 1.

    Note: the elementary `log x ≤ x` bound fails here when `m > k` —
    it gives only `(log x)^m ≤ x^m`. Use `Real.isLittleO_pow_log_id_atTop`,
    which states `(log x)^m = o(x)`. -/
theorem bigO_logPow_poly {m k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℝ => (Real.log n) ^ m) =O[atTop] (fun n => n ^ k) := by
  have h1 : (fun x : ℝ => Real.log x ^ m) =o[atTop] (fun x : ℝ => x) :=
    Real.isLittleO_pow_log_id_atTop
  have h2 : (fun x : ℝ => x) =O[atTop] (fun n : ℝ => n ^ k) := by
    apply IsBigO.of_bound 1
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ k := by gcongr
  exact h1.isBigO.trans h2

/-- n^a * (Real.log n)^m =O(n^b) when a < b.

    Same caveat: reduce via `(log x)^m = o(x)` to `x^a * x = x^(a+1) =O x^b`. -/
theorem bigO_polyMulLog_poly {a m b : ℕ} (hab : a < b) :
    (fun n : ℝ => n ^ a * (Real.log n) ^ m) =O[atTop] (fun n => n ^ b) := by
  have h1 : 1 ≤ b - a := Nat.le_sub_of_add_le (by linarith)
  have h2 := bigO_logPow_poly (m := m) h1
  have h3 : (fun n : ℝ => n ^ a * (Real.log n) ^ m) =O[atTop] (fun n => n ^ a * n ^ (b - a)) :=
    IsBigO.mul (isBigO_refl (fun n : ℝ => n ^ a) atTop) h2
  have h4 : (fun n : ℝ => n ^ a * n ^ (b - a)) = (fun n : ℝ => n ^ b) := by
    ext n
    rw [← pow_add]
    congr 1
    exact Nat.add_sub_of_le (by linarith)
  rwa [h4] at h3

/-- (Real.log n)^a =O((Real.log n)^b) when a ≤ b. -/
theorem bigO_logPow_logPow {a b : ℕ} (hab : a ≤ b) :
    (fun n : ℝ => (Real.log n) ^ a) =O[atTop] (fun n => (Real.log n) ^ b) := by
  apply IsBigO.of_bound 1
  filter_upwards
    [Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))]
    with x hlog_ge_1
  simp only [one_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (pow_nonneg (by linarith) _),
      abs_of_nonneg (pow_nonneg (by linarith) _)]
  gcongr

/-- n =O(n^k) for k ≥ 1. -/
theorem bigO_id_poly {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℝ => n) =O[atTop] (fun n => n ^ k) := by
  apply IsBigO.of_bound 1
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [one_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
  calc x = x ^ 1 := (pow_one x).symm
    _ ≤ x ^ k := by gcongr

/-- c =O(n) for any constant c. -/
theorem bigO_const_id {c : ℝ} :
    (fun _ : ℝ => c) =O[atTop] (fun n => n) := by
  apply IsBigO.of_bound ‖c‖
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
  exact le_mul_of_one_le_right (abs_nonneg c) hx

/-- (Real.log n)^m =O(n). Specializes `bigO_logPow_poly` at k = 1. -/
theorem bigO_logPow_id {m : ℕ} :
    (fun n : ℝ => (Real.log n) ^ m) =O[atTop] (fun n => n) := by
  have h := bigO_logPow_poly (m := m) (k := 1) le_rfl
  simpa using h

/-- n^a =O(n^b) when a < b. -/
theorem bigO_poly_lt_poly {a b : ℕ} (h : a < b) :
    (fun n : ℝ => n ^ a) =O[atTop] (fun n => n ^ b) :=
  (isLittleO_pow_pow_atTop_of_lt h).isBigO

/-- c =O(n^k) for any constant c and k ≥ 1. -/
theorem bigO_const_poly {c : ℝ} {k : ℕ} (hk : 0 < k) :
    (fun _ : ℝ => c) =O[atTop] (fun n => n ^ k) := by
  calc (fun _ : ℝ => c) =O[atTop] (fun _ : ℝ => (1:ℝ)) := isBigO_const_const _ one_ne_zero _
    _ =O[atTop] (fun n : ℝ => n ^ (0:ℕ)) := by simp [isBigO_refl]
    _ =O[atTop] (fun n : ℝ => n ^ k) := bigO_poly_lt_poly hk


/-- n^k * (Real.log n)^a =O(n^k * (Real.log n)^b) when a ≤ b. -/
theorem bigO_polyMulLog_polyMulLog {k a b : ℕ} (hab : a ≤ b) :
    (fun n : ℝ => n ^ k * (Real.log n) ^ a) =O[atTop]
    (fun n => n ^ k * (Real.log n) ^ b) := by
  apply IsBigO.mul (isBigO_refl _ _)
  exact bigO_logPow_logPow hab

-- ── BARE VARIABLE HELPERS ──

/-- Real.log n =O(n). -/
theorem bigO_log_id :
    (fun n : ℝ => Real.log n) =O[atTop] (fun n => n) := by
  apply IsBigO.of_bound 1
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [one_mul, Real.norm_eq_abs]
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog_nn : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_le : Real.log x ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hx0] at this; linarith
  rw [abs_of_nonneg hlog_nn, abs_of_nonneg (by linarith)]
  exact hlog_le

/-- n^a =O(n) for a ≤ 1. -/
theorem bigO_poly_id {a : ℕ} (ha : a ≤ 1) :
    (fun n : ℝ => n ^ a) =O[atTop] (fun n => n) := by
  apply IsBigO.of_bound 1
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [one_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
  interval_cases a <;> simp_all [pow_zero, pow_one] <;> linarith

theorem bigO_log_logPow {b : ℕ} (hb : 1 ≤ b) :
  (fun n : ℝ => Real.log n)
    =O[atTop] (fun n => (Real.log n) ^ b) :=
by
  simpa using (bigO_logPow_logPow (a := 1) (b := b) hb)

theorem bigO_idMulLog_poly {b : ℕ} (hb : 1 < b) :
  (fun n : ℝ => n * Real.log n)
    =O[atTop] (fun n => n ^ b) :=
by
  simpa using (bigO_polyMulLog_poly (a := 1) (m := 1) (b := b) hb)

/-- n^k * Real.log n =O(n^k * (Real.log n)^b) when 1 ≤ b. -/
theorem bigO_polyMulBareLog_polyMulLogPow {k b : ℕ} (hb : 1 ≤ b) :
    (fun n : ℝ => n ^ k * Real.log n) =O[atTop]
    (fun n => n ^ k * (Real.log n) ^ b) := by
  apply IsBigO.mul (isBigO_refl _ _)
  exact bigO_log_logPow hb

/-- n^a * Real.log n =O(n^b) when a < b. -/
theorem bigO_polyMulBareLog_poly {a b : ℕ} (hab : a < b) :
    (fun n : ℝ => n ^ a * Real.log n) =O[atTop] (fun n => n ^ b) := by
  have h := bigO_polyMulLog_poly (m := 1) hab
  simp only [pow_one] at h
  exact h

-- ── EVENTUALLY NON-NEGATIVE HELPERS ──

theorem eventually_atTop_nonneg_id : ∀ᶠ x : ℝ in atTop, 0 ≤ x :=
  (Filter.eventually_ge_atTop 0).mono fun _ hx => hx

theorem eventually_atTop_nonneg_pow (k : ℕ) : ∀ᶠ x : ℝ in atTop, 0 ≤ x ^ k :=
  (Filter.eventually_ge_atTop 0).mono fun _ hx => pow_nonneg hx k

theorem eventually_atTop_nonneg_log : ∀ᶠ x : ℝ in atTop, 0 ≤ Real.log x :=
  (Filter.eventually_ge_atTop 1).mono fun _ hx => Real.log_nonneg hx

theorem eventually_atTop_nonneg_logPow (m : ℕ) : ∀ᶠ x : ℝ in atTop, 0 ≤ (Real.log x) ^ m :=
  (Filter.eventually_ge_atTop 1).mono fun _ hx => pow_nonneg (Real.log_nonneg hx) m

theorem eventually_atTop_nonneg_polyMulLogPow (k m : ℕ) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ x ^ k * (Real.log x) ^ m :=
  ((eventually_atTop_nonneg_pow k).and (eventually_atTop_nonneg_logPow m)).mono
    fun _ ⟨hpow, hlog⟩ => mul_nonneg hpow hlog

theorem eventually_atTop_nonneg_add {f g : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, 0 ≤ f x) (hg : ∀ᶠ x in atTop, 0 ≤ g x) :
    ∀ᶠ x in atTop, 0 ≤ (f x + g x) :=
  hf.mp (hg.mono fun _ hgx hfx => add_nonneg hfx hgx)

-- ── SUM BIG-O EMBEDDING HELPERS ──

theorem isBigO_left_add {f g : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, 0 ≤ f x) (hg : ∀ᶠ x in atTop, 0 ≤ g x) :
    f =O[atTop] (fun x => f x + g x) := by
  apply IsBigO.of_bound 1
  exact (hf.and hg).mono fun x ⟨hfx, hgx⟩ => by
    simp only [one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg hfx, abs_of_nonneg (add_nonneg hfx hgx)]
    linarith

theorem isBigO_right_add {f g : ℝ → ℝ}
    (hf : ∀ᶠ x in atTop, 0 ≤ f x) (hg : ∀ᶠ x in atTop, 0 ≤ g x) :
    g =O[atTop] (fun x => f x + g x) := by
  apply IsBigO.of_bound 1
  exact (hf.and hg).mono fun x ⟨hfx, hgx⟩ => by
    simp only [one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg hgx, abs_of_nonneg (add_nonneg hfx hgx)]
    linarith

/-- IsBigO.trans specialized to ℝ → ℝ. -/
theorem isBigO_trans_real {f g k : ℝ → ℝ}
    (hfg : f =O[atTop] g) (hgk : g =O[atTop] k) : f =O[atTop] k :=
  hfg.trans hgk
