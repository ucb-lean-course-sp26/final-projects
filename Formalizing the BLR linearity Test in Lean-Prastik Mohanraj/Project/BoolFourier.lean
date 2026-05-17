/-
Copyright (c) 2026 Prastik Mohanraj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prastik Mohanraj
-/

import Mathlib
open Finset

namespace BoolFourier

/-
# BoolFourier.lean

Fourier analysis on the Boolean hypercube {0,1}ⁿ. Establishes the characters χ_S
as an orthonormal basis and develops Fourier coefficients, Parseval's identity, and
the convolution theorem—the foundational tools for analyzing Boolean functions.

* **SECTION 1: SETS** — Symmetric difference of finite sets and its role in character products
* **SECTION 2: HYPERCUBE** — Boolean hypercube as Fin n → Bool, with XOR group structure and ±1 embedding
* **SECTION 3: BOOLEAN_FUNCTION** — Real-valued functions, expectation, L² inner product, and convolution
* **SECTION 4: CHARACTERS** — Fourier characters χ_S, their orthonormality, and key identities
* **SECTION 5: FOURIER_COEFFICIENTS** — Fourier expansion, Parseval's identity, and convolution theorem
-/

-- ============================================================================
-- SECTION 1: SETS
-- ----------------------------------------------------------------------------
-- This section develops basic identities about the symmetric difference of two
-- finite sets. The symmetric difference S ∆ T = (S \ T) ∪ (T \ S) plays a
-- central role later because the product of two Fourier characters χ_S · χ_T
-- equals the character χ_{S ∆ T}. Knowing when this set is empty (S = T) or
-- nonempty (S ≠ T) is what drives the orthogonality of characters.
-- ============================================================================
section SETS

-- Work in an arbitrary type α with decidable equality so we can compute
-- membership tests for Finsets over α.
variable {α : Type*} [DecidableEq α]

-- We develop the symmetric difference between finite sets S, T.
-- This is important for computing the inner product between character functions.

-- Definition of symmetric difference: elements that lie in exactly one of S or T.
-- Equivalently, S ∆ T = (S ∪ T) \ (S ∩ T).
def symmDiff {α} [DecidableEq α] (S T : Finset α) : Finset α :=
  (S \ T) ∪ (T \ S)

-- for S = T,
-- S ∆ T = ∅
-- If two sets are equal, no element lies in exactly one of them, so the
-- symmetric difference is empty. Proof is by substitution and `simp`.
lemma symmDiff_self {α} [DecidableEq α]
    {S T : Finset α} (h : S = T) :
    symmDiff S T = ∅ := by
  subst h; simp [symmDiff]

-- for S ≠ T,
-- S ∆ T ≠ ∅
-- The contrapositive of the previous lemma: if S and T are distinct, there must
-- be at least one element witnessing the difference.
lemma symmDiff_nonself {α} [DecidableEq α]
    {S T : Finset α} (h : S ≠ T) :
    (symmDiff S T).Nonempty := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ S ↔ x ∈ T) := by
    by_contra h'; exact h (ext fun x => by simpa using not_exists.mp h' x)
  simp only [symmDiff, Finset.Nonempty, mem_union, mem_sdiff]
  exact ⟨x, by tauto⟩

end SETS

-- ============================================================================
-- SECTION 2: HYPERCUBE
-- ----------------------------------------------------------------------------
-- The Boolean hypercube {0,1}^n is modeled as functions Fin n → Bool.
-- We provide a "0 vector" (all `false`), pointwise XOR (which is the group
-- operation on F_2^n), and the embedding {false, true} ↦ {+1, -1} ⊂ ℝ that
-- converts between additive notation in F_2 and multiplicative notation in ℝ.
-- This embedding is what makes Fourier analysis possible: linearity in F_2
-- corresponds to multiplicativity in ℝ.
-- ============================================================================
section HYPERCUBE

-- The hypercube {0,1}^n as a function space. A point x : hypercube n is
-- determined by its n bits x 0, x 1, …, x (n-1).
def hypercube (n : ℕ) := Fin n → Bool

-- The hypercube is finite (since Fin n and Bool both are), so it inherits a
-- Fintype instance — needed for sums/expectations over all 2^n points.
instance (n : ℕ) : Fintype (hypercube n) := inferInstanceAs (Fintype (Fin n → Bool))

-- Decidable equality on the hypercube — needed for `if x = y then ... else ...`
-- expressions and for use as keys in finite sums.
instance (n : ℕ) : DecidableEq (hypercube n) := inferInstanceAs (DecidableEq (Fin n → Bool))

-- The all-zeros vector (0, 0, …, 0) ∈ {0,1}^n, i.e., the constant `false` map.
-- It is the additive identity of the group F_2^n.
def zero_vec (n : ℕ) : hypercube n := fun _ => false

-- Pointwise XOR. This is the group addition on F_2^n: (x ⊕ y)_i = x_i ⊕ y_i.
-- Note this is its own inverse: x ⊕ x = 0.
def xor_vec {n : ℕ} (x y : hypercube n) : hypercube n :=
  fun i => Bool.xor (x i) (y i)

-- Hypercube has size 2 ^ n
lemma card_hypercube (n : ℕ) :
  Fintype.card (hypercube n) = 2 ^ n := by
  simp [hypercube, Fintype.card_pi]

-- Embedding Bool → ℝ used throughout Fourier analysis:
--   false ↦ +1   (0 in F_2)
--   true  ↦ -1   (1 in F_2)
-- This sends the additive group {0,1} into the multiplicative group {+1,-1}.
def BoolToPM1 : Bool → ℝ
  | true  => -1
  | false => 1

-- Partial inverse of `BoolToPM1`: maps +1 ↦ false, -1 ↦ true, anything else
-- to `none`. Marked `noncomputable` because the equality test on ℝ is not
-- algorithmic.
noncomputable def PM1ToBool? : ℝ → Option Bool
  | x =>
    if x = -1 then some true
    else if x = 1 then some false
    else none

-- average of -1 and +1 is 0
lemma avg_BoolToPM1 :
  (BoolToPM1 false + BoolToPM1 true) / 2 = 0 := by
  simp [BoolToPM1]

-- (-1)^2 = (+1)^2 = 1
lemma BoolToPM1_sq (b : Bool) : BoolToPM1 b * BoolToPM1 b = 1 := by
  cases b <;> simp [BoolToPM1]

-- -(-1) = 1 and -(1) = -1
lemma BoolToPM1_not (b : Bool) : BoolToPM1 (!b) = - BoolToPM1 b := by
  cases b <;> simp [BoolToPM1]

-- Addition in F2 <-> multiplication in {±1}
lemma BoolToPM1_xor (a b : Bool) :
  BoolToPM1 (Bool.xor a b)
    = BoolToPM1 a * BoolToPM1 b := by
  cases a <;> cases b <;> simp [BoolToPM1, Bool.xor]

end HYPERCUBE

-- ============================================================================
-- SECTION 3: BOOLEAN_FUNCTION
-- ----------------------------------------------------------------------------
-- Real-valued functions on the hypercube and the basic analytic tools we'll
-- use: expectation under the uniform measure on {0,1}^n, the L^2 inner product
-- ⟨f,g⟩ = E[fg], the squared L^2 norm ‖f‖_2^2 = ⟨f,f⟩, and convolution
-- (f*g)(x) = E_y [f(y) g(x ⊕ y)]. The whole Fourier theory is built on these.
-- ============================================================================
section BOOLEAN_FUNCTION

-- Boolean hypercube
def BoolFun (n : ℕ) := hypercube n → ℝ

-- E[f] = (∑_x f(x)) / 2 ^ n
noncomputable def expectation {n : ℕ} (f : BoolFun n) : ℝ :=
    (Finset.sum Finset.univ fun x => f x) / (2 : ℝ) ^ n

-- E[∏_i g_i (x_i)] = ∏_i E[g_i (x_i)] = ∏_i (g_i(False) + g_i(True)) / 2
lemma expectation_factorizes {n : ℕ}
    (g : Fin n → Bool → ℝ) :
  expectation (fun x : hypercube n => ∏ i, g i (x i))
  = ∏ i, ((g i false + g i true) / 2) := by
  unfold expectation;
  -- Expand both products and divisions, then identify the sum of products
  -- with a sum over choices of coordinate values.
  simp +decide [ Finset.prod_add, Finset.prod_div_distrib ];
  -- Bijection between hypercube points and subsets of Fin n: each x ↔ the
  -- set of coordinates where x_i = false.
  refine' Finset.sum_bij ( fun x _ => Finset.univ.filter fun i => x i = false ) _ _ _ _ <;> simp +decide [ Finset.ext_iff ];
  · exact fun a₁ a₂ h => funext h;                                            -- injectivity of the bijection
  · exact fun b => ⟨ fun i => if i ∈ b then false else true, fun i => by aesop ⟩; -- surjectivity
  · intro a; rw [ ← Finset.prod_sdiff <| Finset.filter_subset ( fun i => a i = false ) Finset.univ ] ; simp +decide [ Finset.prod_filter ] ;
    rw [ mul_comm ];
    -- Match factors: false-coordinates contribute g i false, true-coordinates contribute g i true.
    exact congrArg₂ _ ( Finset.prod_congr rfl fun i hi => by aesop ) ( Finset.prod_congr rfl fun i hi => by aesop )

-- ⟨ f, g ⟩ = E[ f(x) · g(x) ]
noncomputable def inner_product {n : ℕ} (f g : BoolFun n) : ℝ :=
  expectation (fun x => f x * g x)

-- ∣∣ f ∣∣_2^2 = E [f(x) ^ 2] = ⟨ f, f ⟩
noncomputable def L2_norm_sq {n : ℕ} (f : BoolFun n) : ℝ :=
  expectation (fun x => f x ^ 2)

-- (f * g) (x) = E [ f(y) g(x + y) ] = E [ f(y) g (x - y) ]
noncomputable def convolution {n : ℕ} (f g : BoolFun n) : BoolFun n :=
  fun x => expectation (fun y => f y * g (xor_vec x y))

end BOOLEAN_FUNCTION

-- ============================================================================
-- SECTION 4: CHARACTERS
-- ----------------------------------------------------------------------------
-- The Fourier characters of F_2^n are the functions
--     χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}
-- indexed by subsets S ⊆ {0, …, n-1}. There are 2^n of them, matching the
-- dimension of the function space, and they form an orthonormal basis under
-- ⟨·,·⟩. The crucial multiplicative property χ_S · χ_T = χ_{S ∆ T} reduces
-- products of characters to a single character at the symmetric difference.
-- ============================================================================
section CHARACTERS

-- The Fourier character indexed by S: χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}.
-- For S = ∅ this is the constant 1; for S = {i} it is (-1)^{x_i}.
noncomputable def char_S {n : ℕ} (S : Finset (Fin n)) : BoolFun n :=
  fun x => Finset.prod S (fun i => BoolToPM1 (x i))

-- χ_S (0, ⋯, 0) = 1
lemma char_S_of_zero (n : ℕ) (S : Finset (Fin n)) :
  char_S S (zero_vec n) = 1 := by
  simp [char_S, zero_vec, BoolToPM1]

-- χ_S (x) ^2 = 1
lemma char_S_sq (n : ℕ) (S : Finset (Fin n)) (x : hypercube n) :
  char_S S x * char_S S x = 1 := by
  simp [char_S, ← Finset.prod_mul_distrib, BoolToPM1_sq]

-- χ_∅ = 1
lemma char_S_empty (n : ℕ) :
  char_S (∅ : Finset (Fin n)) = fun _ => 1 := by
  funext x
  simp [char_S]

-- χ_S (x) · χ_T (x) = χ_{S ∆ T} (x)
lemma char_S_times_char_T {n : ℕ}
    (S T : Finset (Fin n)) (x : hypercube n) :
  char_S S x * char_S T x = char_S (symmDiff S T) x := by
  simp [char_S]
  unfold symmDiff;
  -- Split the product over S ∪ T into symmetric difference part + intersection part.
  rw [ ← Finset.prod_union_inter ];
  rw [ show S ∪ T = ( S \ T ∪ T \ S ) ∪ ( S ∩ T ) by ext; by_cases h : ‹_› ∈ S <;> by_cases h' : ‹_› ∈ T <;> aesop, Finset.prod_union ];
  · rw [ mul_assoc, ← Finset.prod_mul_distrib ];
    -- For coords in S ∩ T, the factor is (-1)^{x_i}^2 = 1, so they vanish.
    simp +decide [ BoolToPM1_sq ];
  · exact Finset.disjoint_left.mpr ( by aesop )  -- (S∆T) and (S∩T) are disjoint

-- ∑_S χ_S (0, ⋯, 0) = 2 ^ n
lemma sum_char_S_at_zero {n : ℕ} :
  ∑ S : Finset (Fin n), char_S S (zero_vec n)
    = (Fintype.card (hypercube n) : ℝ) := by
  classical
  -- Replace the function S ↦ χ_S(0) by the constant 1.
  have h : (fun S : Finset (Fin n) => char_S S (zero_vec n))
      = fun _ => (1 : ℝ) := by
    funext S
    simp [char_S_of_zero]
  -- Sum of 1 over 2^n subsets equals 2^n.
  simp [h, card_hypercube]

-- ∑_S χ_S (x) = 0 if x ≠ (0, ⋯, 0)
lemma sum_char_S_ne_zero {n : ℕ} {x : hypercube n}
    (hx : x ≠ zero_vec n) :
  ∑ S : Finset (Fin n), char_S S x = 0 := by
  -- Find a coordinate where x is `true` (equivalently, x_i = 1).
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i = true := by
    exact not_forall_not.mp fun h => hx <| funext fun i => by simpa using h i;
  -- The bijection S ↔ S ∆ {i} on subsets of Fin n flips the sign of every
  -- character (because exactly one factor of (-1) is added/removed at i).
  have h_pair : ∑ S : Finset (Fin n), char_S S x = ∑ S : Finset (Fin n), -char_S S x := by
    apply Finset.sum_bij (fun S _ => if i ∈ S then S \ {i} else S ∪ {i});
    · grind;
    · intro a₁ _ a₂ _ h; split_ifs at h <;> simp_all +decide [ Finset.ext_iff ] ;
      · grind;
      · grind +ring;
      · grind;
      · grind +splitImp;
    · grind;
    · intro S _; split_ifs <;> simp_all +decide [ char_S ] ;
      · rw [ Finset.prod_eq_prod_diff_singleton_mul ‹i ∈ S› ] ; simp +decide [ hi, BoolToPM1 ];
      · unfold BoolToPM1; aesop;
  -- If a sum equals minus itself, it must be zero.
  rw [ Finset.sum_neg_distrib ] at h_pair ; linarith

-- E [ χ_∅ ] = 1
lemma expectation_char_empty (n : ℕ) :
  expectation (char_S (∅ : Finset (Fin n))) = 1 := by
  simp [char_S_empty, expectation, card_hypercube]

-- E [ χ_S ] = 0 for S ≠ ∅
lemma expectation_char_nonempty {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) :
  expectation (char_S S) = 0 := by
  -- Apply the factorization lemma with g_i(b) = (-1)^b for i ∈ S, else 1.
  have h_exp : expectation (char_S S) = (∏ j ∈ S, ((BoolToPM1 false + BoolToPM1 true) / 2)) := by
    convert expectation_factorizes _ using 1;
    any_goals exact fun i b => if i ∈ S then BoolToPM1 b else 1;
    · exact congr_arg _ ( funext fun x => by rw [ ← Finset.prod_filter ] ; congr; ext; aesop );
    · rw [ ← Finset.prod_subset ( Finset.subset_univ S ) ] <;> aesop;
  -- Each factor is 0 (by `avg_BoolToPM1`), and S is nonempty, so the product is 0.
  simp [h_exp, avg_BoolToPM1];
  exact Finset.Nonempty.ne_empty hS

-- ⟨ χ_S, χ_S ⟩ = 1
lemma inner_product_char_self {n : ℕ} (S : Finset (Fin n)) :
  inner_product (char_S S) (char_S S) = 1 := by
  simp [inner_product, show (fun x => char_S S x * char_S S x) = fun _ => 1 from
    funext fun x => char_S_sq n S x, expectation, card_hypercube]

-- ⟨ χ_S, χ_T ⟩ = 0 for S ≠ T
lemma inner_product_char_nonself {n : ℕ} {S T : Finset (Fin n)} (hST : S ≠ T) :
  inner_product (char_S S) (char_S T) = 0 := by
  unfold inner_product
  simp only [show (fun x => char_S S x * char_S T x) = fun x => char_S (symmDiff S T) x from
    funext fun x => char_S_times_char_T S T x]
  exact expectation_char_nonempty (symmDiff_nonself hST)

end CHARACTERS

-- ============================================================================
-- SECTION 5: FOURIER_COEFFICIENTS
-- ----------------------------------------------------------------------------
-- Fourier coefficients f̂(S) = ⟨f, χ_S⟩ are the projections of f onto each
-- character. Because the characters form an orthonormal basis, every function
-- f admits the expansion f = ∑_S f̂(S) χ_S, and Parseval gives ∑_S f̂(S)^2 = ‖f‖_2^2.
-- The convolution theorem (f*g)^(S) = f̂(S) · ĝ(S) is what reduces the BLR
-- soundness analysis to a sum involving cubes of coefficients.
-- ============================================================================
section FOURIER_COEFFICIENTS

-- f-hat (S) = ⟨ f, χ_S ⟩
noncomputable def fourier_coeff {n : ℕ} (f : BoolFun n) (S : Finset (Fin n)) : ℝ :=
  inner_product f (char_S S)

-- (χ_S)-hat (S) = 1
lemma fourier_coeff_char_self {n : ℕ} (S : Finset (Fin n)) :
  fourier_coeff (char_S S) S = 1 := inner_product_char_self S

-- (χ_S)-hat (T) = 0
lemma fourier_coeff_char_of_ne {n : ℕ}
    {S T : Finset (Fin n)} (hST : S ≠ T) :
  fourier_coeff (char_S S) T = 0 := inner_product_char_nonself hST

-- f (x) = ∑_S f-hat (S) χ_S (x)
lemma fourier_expansion {n : ℕ} (f : BoolFun n) (x : hypercube n) :
  f x = ∑ S : Finset (Fin n), fourier_coeff f S * char_S S x := by
  classical
  simp [fourier_coeff, inner_product, expectation]
  -- Reproducing kernel: ∑_S χ_S(x) χ_S(y) = 2^n if x = y else 0.
  have h_char_sum : ∀ x y : hypercube n, ∑ S : Finset (Fin n), char_S S x * char_S S y = (2 : ℝ) ^ n * if x = y then 1 else 0 := by
    intro x y; split_ifs with h; simp_all +decide  ;
    · simp +decide [ char_S_sq ];                               -- x = y case: each summand is 1, total is 2^n
    · -- x ≠ y case: the sum becomes ∑_S χ_S(x ⊕ y) = 0 since x ⊕ y ≠ 0.
      have h_char_sum : ∑ S : Finset (Fin n), char_S S (xor_vec x y) = 0 := by
        apply sum_char_S_ne_zero;
        exact fun H => h <| funext fun i => by have := congr_fun H i; unfold xor_vec zero_vec at this; cases hx : x i <;> cases hy : y i <;> simp_all +decide ;
      convert h_char_sum using 2 ; simp +decide [ char_S, xor_vec ];
      · rw [ ← Finset.prod_mul_distrib ] ; congr ; ext i ; unfold BoolToPM1 ; aesop;
      · norm_num;
  -- Swap the order of summation (Fubini for finite sums).
  have h_fubini : ∑ S : Finset (Fin n), (∑ y : hypercube n, f y * char_S S y) * char_S S x = ∑ y : hypercube n, f y * (∑ S : Finset (Fin n), char_S S y * char_S S x) := by
    simpa only [ Finset.mul_sum _ _ _, mul_assoc, Finset.sum_mul ] using Finset.sum_comm;
  -- Apply the kernel identity to collapse the inner sum to a delta at y = x.
  simp_all +decide [ div_mul_eq_mul_div, ← Finset.sum_div ]

-- ∑_S f-hat (S) ^ 2 = ∣∣ f ∣∣_2^2
lemma parseval_identity {n : ℕ} (f : BoolFun n) :
  ∑ S : Finset (Fin n), (fourier_coeff f S) ^ 2 = L2_norm_sq f := by
    simp [fourier_coeff, inner_product, pow_two, expectation]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    -- Re-state the Fourier expansion as a hypothesis we can substitute later.
    have h_simp : ∀ x : hypercube n, (∑ S : Finset (Fin n), fourier_coeff f S * char_S S x) = f x := by
      exact fun x => Eq.symm (fourier_expansion f x);
    -- Manipulate the sum of squares into a form featuring the Fourier expansion.
    have h_fubini : ∑ S : Finset (Fin n), (fourier_coeff f S)^2 = (2^n : ℝ)⁻¹ * ∑ x : hypercube n, f x * (∑ S : Finset (Fin n), fourier_coeff f S * char_S S x) := by
      have h_fubini : ∑ S : Finset (Fin n), (fourier_coeff f S)^2 = (2^n : ℝ)⁻¹ * ∑ S : Finset (Fin n), ∑ x : hypercube n, f x * char_S S x * fourier_coeff f S := by
        simp +decide [ sq, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _, fourier_coeff ];
        simp +decide [ ← mul_assoc, ← Finset.sum_mul, inner_product ];
        simp +decide [ expectation, Finset.sum_mul _ _ _ ];
        simp +decide [ div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _];
      rw [ h_fubini, Finset.sum_comm ] ; congr ; ext ; rw [ Finset.mul_sum _ _ _ ] ; congr ; ext ; ring;
    -- Substitute Fourier expansion: the inner sum becomes f(x).
    have h_final : ∑ S : Finset (Fin n), (fourier_coeff f S)^2 = (2^n : ℝ)⁻¹ * ∑ x : hypercube n, f x * f x := by
      simpa only [ h_simp ] using h_fubini;
    convert h_final.symm using 1;
    · grind +locals;
    · exact h_final.symm ▸ by unfold L2_norm_sq; norm_num [ expectation ] ; ring_nf;

-- (f * g)-hat (S) = f-hat (S) · g-hat (S)
lemma fourier_coeff_convolution {n : ℕ} (f g : BoolFun n) (S : Finset (Fin n)) :
  fourier_coeff (convolution f g) S
    = fourier_coeff f S * fourier_coeff g S := by
  classical
  -- Swap order of summation to bring f(y) outside.
  have h_fubini : ∑ x : hypercube n, (∑ y : hypercube n, f y * g (xor_vec x y)) * char_S S x = ∑ y : hypercube n, f y * ∑ x : hypercube n, g (xor_vec x y) * char_S S x := by
    simpa only [ Finset.mul_sum _ _ _, mul_assoc, Finset.sum_mul ] using Finset.sum_comm;
  -- Key identity: ∑_x g(x⊕y) χ_S(x) = χ_S(y) · ∑_x g(x) χ_S(x).
  -- This follows from the substitution x ↦ x ⊕ y (a bijection on the hypercube)
  -- and the multiplicativity χ_S(x) = χ_S(x⊕y)·χ_S(y).
  have h_char : ∀ y : hypercube n, ∑ x : hypercube n, g (xor_vec x y) * char_S S x = char_S S y * ∑ x : hypercube n, g x * char_S S x := by
    intro y
    -- χ_S(x) = χ_S(x⊕y)·χ_S(y): split the character along y.
    have h_inner_step : ∀ x : hypercube n, char_S S x = char_S S (xor_vec x y) * char_S S y := by
      intro x
      simp [char_S];
      rw [ ← Finset.prod_mul_distrib ] ; congr ; ext i ; unfold xor_vec ; unfold BoolToPM1 ; cases x i <;> cases y i <;> simp +decide [ * ] ;
    rw [ Finset.mul_sum _ _ _ ];
    -- Reindex via the bijection x ↦ x ⊕ y.
    apply Finset.sum_bij (fun x _ => xor_vec x y);
    · exact fun _ _ => Finset.mem_univ _;
    · unfold xor_vec; simp +decide ;
      exact fun a₁ a₂ h => funext fun i => by have := congr_fun h i; by_cases hi : y i <;> simpa [ hi ] using this;
    · intro b hb
      use xor_vec b y;
      unfold xor_vec; simp +decide [ Bool.xor ] ;
    · exact fun x _ => by rw [ h_inner_step x ] ; ring;
  -- Combine: (f*g)^(S) factors as f̂(S) · ĝ(S).
  unfold convolution fourier_coeff inner_product expectation;
  simp_all +decide [ div_mul_eq_mul_div, ← Finset.sum_div ];
  simp +decide only [← mul_assoc, ← sum_mul] ; ring

end FOURIER_COEFFICIENTS

end BoolFourier
