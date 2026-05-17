/-
Copyright (c) 2026 [Robert Ho]. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: [Robert Ho]
-/
import Mathlib
open MvPolynomial Set Function
open scoped BigOperators
open Module (finrank)
set_option maxHeartbeats 800000
set_option grind.warning false
namespace KakeyaMultiplicity
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}
--- === 1. PRELIMINARIES: MONOMIAL COUNTING ===
def Monomial (n : ℕ) := Fin n →₀ ℕ
def totalDeg {n : ℕ} (s : Monomial n) : ℕ := s.sum (fun _ e => e)
noncomputable def N_q (n m q : ℕ) : ℕ :=
  Nat.card { s : Monomial n // totalDeg s < m * q ∧ ∀ i : Fin n, s.toFun i < q }
--- === 2. DEFINING MULTIPLICITY ===
def HasZeroAtWithMultiplicity (m : ℕ) (a : Fin n → F) (P : MvPolynomial (Fin n) F) : Prop :=
  ∀ s : Monomial n, totalDeg s < m →
    coeff s (eval₂ C (fun i => X i + C (a i)) P) = 0
def multiplicityConstraints (n m : ℕ) : ℕ :=
  if m + n = 0 then 0 else Nat.choose (m + n - 1) n
--- === 3. KAKEYA SET DEFINITION ===
def IsKakeyaSet (K : Set (Fin n → F)) : Prop :=
  ∀ b : Fin n → F, ∃ a : Fin n → F, ∀ t : F, a + t • b ∈ K
--- === 4. COEFFICIENT INDEX AND SPACE ===
def CoeffIndex (n m q : ℕ) : Type :=
  { s : Monomial n // totalDeg s < m * q ∧ ∀ i : Fin n, s.toFun i < q }
noncomputable instance coeffIndex_fintype (n m q : ℕ) : Fintype (CoeffIndex n m q) :=
  Fintype.ofInjective
    (fun (s : CoeffIndex n m q) (i : Fin n) => (⟨s.val.toFun i, s.prop.2 i⟩ : Fin q))
    (fun ⟨s, _⟩ ⟨t, _⟩ h => by
      apply Subtype.val_injective
      apply Finsupp.ext
      intro i
      exact Fin.mk.inj (congr_fun h i))
noncomputable abbrev CoeffSpace (n m q : ℕ) (F : Type*) [Field F] := CoeffIndex n m q → F
omit [Fintype F] in
lemma finrank_coeffSpace (n m q : ℕ) :
    finrank F (CoeffSpace n m q F) = N_q n m q := by
  rw [Module.finrank_pi]
  simp only [N_q, CoeffIndex]
  exact (@Nat.card_eq_fintype_card _ (coeffIndex_fintype n m q)).symm
noncomputable def toPolynomial (n m q : ℕ) (c : CoeffSpace n m q F) :
    MvPolynomial (Fin n) F :=
  ∑ s : CoeffIndex n m q, c s • monomial s.val 1
noncomputable def toPolyLinearMap (n m q : ℕ) :
    CoeffSpace n m q F →ₗ[F] MvPolynomial (Fin n) F where
  toFun     := toPolynomial n m q
  map_add'  := fun f g => by simp [toPolynomial, add_smul, Finset.sum_add_distrib]
  map_smul' := fun r f => by simp [toPolynomial, smul_smul, Finset.smul_sum]
omit [Fintype F] in
lemma coeffIndex_linearIndependent (n m q : ℕ) :
    LinearIndependent F
      (fun s : CoeffIndex n m q => (monomial s.val 1 : MvPolynomial (Fin n) F)) :=
  (MvPolynomial.basisMonomials (Fin n) F).linearIndependent.comp
    (fun s : CoeffIndex n m q => s.val)
    (fun _ _ h => Subtype.val_injective h)
omit [Fintype F] in
lemma toPolynomial_injective (n m q : ℕ) :
    Function.Injective (toPolynomial n m q (F := F)) := by
  have hli := coeffIndex_linearIndependent (F := F) n m q
  rw [linearIndependent_iff'] at hli
  intro c₁ c₂ heq
  funext s
  have h_diff : ∑ i ∈ (Finset.univ : Finset (CoeffIndex n m q)),
      (c₁ i - c₂ i) • (monomial i.val 1 : MvPolynomial (Fin n) F) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr heq
  have h_zero := hli Finset.univ (fun i => c₁ i - c₂ i) h_diff s (Finset.mem_univ s)
  exact sub_eq_zero.mp h_zero
/-
- === 5. HELPER LEMMAS ===
Each coordinate of a monomial is ≤ totalDeg
-/
omit [Field F] [Fintype F] in
lemma monomial_coord_le_totalDeg (s : Monomial n) (i : Fin n) :
    s.toFun i ≤ totalDeg s := by
  by_contra! h;
  have h_sup : s.toFun i ≤ s.sum (fun _ e => e) := by
    by_cases hi : i ∈ s.support;
    · exact Finset.single_le_sum ( fun x _ => Nat.zero_le ( s.toFun x ) ) hi;
    · exact ( show s.toFun i ≤ ∑ j ∈ s.support, s.toFun j from by rw [ show s.toFun i = 0 by simpa using hi ] ; exact Nat.zero_le _ );
  exact not_lt_of_ge h_sup h
/-
support of toPolynomial is contained in CoeffIndex monomials
-/
omit [Fintype F] in
lemma toPolynomial_support_subset (n m q : ℕ) (c : CoeffSpace n m q F) :
    (toPolynomial n m q c).support ⊆
      Finset.image (fun s : CoeffIndex n m q => s.val) Finset.univ := by
  intro s hs;
  contrapose! hs;
  unfold toPolynomial;
  simp_all +decide [ MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial ]
/-
totalDegree of toPolynomial is bounded
-/
omit [Fintype F] in
lemma toPolynomial_totalDegree_lt (n m q : ℕ) (c : CoeffSpace n m q F)
    (hc : toPolynomial n m q c ≠ 0) :
    (toPolynomial n m q c).totalDegree < m * q := by
  have h_totalDegree_le : ∀ s ∈ (toPolynomial n m q c).support, totalDeg s < m * q := by
    intro s hs;
    have := toPolynomial_support_subset n m q c hs;
    grind;
  rw [ MvPolynomial.totalDegree ];
  cases isEmpty_or_nonempty ( toPolynomial n m q c |> MvPolynomial.support );
  · simp_all +decide [ Finset.ext_iff ];
    exact False.elim ( hc ( by ext s; exact not_not.mp fun h => ‹IsEmpty { x // ¬coeff x ( toPolynomial n m q c ) = 0 } ›.elim ⟨ s, h ⟩ ) );
  · convert Finset.sup_lt_iff _ |>.2 h_totalDegree_le;
    contrapose! hc; aesop
/-
degreeOf of toPolynomial is bounded
-/
omit [Fintype F] in
lemma toPolynomial_degreeOf_lt (n m q : ℕ) (c : CoeffSpace n m q F)
    (i : Fin n) (hqpos : 0 < q) :
    MvPolynomial.degreeOf i (toPolynomial n m q c) < q := by
  by_contra h_contra;
  obtain ⟨s, hs⟩ : ∃ s ∈ (toPolynomial n m q c).support, s.toFun i ≥ q := by
    simp_all +decide [ degreeOf_eq_sup ];
    exact h_contra;
  have := toPolynomial_support_subset n m q c hs.1; simp_all +decide [ Finset.mem_image ] ;
  grind +qlia
-- Fintype instance for monomials of bounded totalDeg
noncomputable instance monomial_bounded_fintype (n m : ℕ) :
    Fintype { s : Monomial n // totalDeg s < m } :=
  @Fintype.ofInjective _ (Fin n → Fin (m + 1)) _
    (fun (x : { s : Monomial n // totalDeg s < m }) (i : Fin n) =>
      ⟨x.val.toFun i, by
        have := monomial_coord_le_totalDeg x.val i
        omega⟩)
    (fun ⟨s, _⟩ ⟨t, _⟩ h => by
      apply Subtype.val_injective; apply Finsupp.ext; intro i
      exact Fin.mk.inj (congr_fun h i))
/-
Dimension counting for kernel argument
-/
omit [Fintype F] in
lemma finrank_pi_prod_eq (S_fin : Type*) [Fintype S_fin]
    (Mon_fin : Type*) [Fintype Mon_fin] :
    finrank F (S_fin × Mon_fin → F) = Fintype.card S_fin * Fintype.card Mon_fin := by
  simp +decide [ Fintype.card_prod ]
/-
Stars-and-bars: card of monomials with bounded total degree
-/
omit [Field F] [Fintype F] in
lemma card_monomial_bounded_eq (n m : ℕ) :
    Fintype.card { s : Monomial n // totalDeg s < m } ≤ multiplicityConstraints n m := by
  rcases n with ( _ | n ) <;> rcases m with ( _ | m ) <;> simp_all +decide [ multiplicityConstraints ];
  · simp +decide [ Fintype.card_eq_zero_iff ];
    infer_instance;
  · simp_all +decide [ Fintype.card_le_one_iff, totalDeg ];
    simp_all +decide [ Monomial ];
    exact fun a ha b hb => by ext i; fin_cases i;
  · simp +decide [ Fintype.card_eq_zero_iff ];
    exact ⟨ fun x => x.2 ⟩;
  · have h_bij : {s : Fin (n + 1) →₀ ℕ | s.sum (fun _ e => e) < m + 1} ≃ {s : Fin (n + 1) → ℕ | ∑ i, s i < m + 1} := by
      refine' Equiv.ofBijective _ ⟨ fun x y hxy => _, fun x => _ ⟩;
      use fun x => ⟨ fun i => x.val.toFun i, by simpa [ Finsupp.sum_fintype ] using x.prop ⟩;
      · exact Subtype.ext <| by ext i; simpa using congr_fun ( congr_arg Subtype.val hxy ) i;
      · use ⟨ Finsupp.equivFunOnFinite.symm x.val, by simpa [ Finsupp.sum_fintype ] using x.prop ⟩ ; aesop;
    convert Nat.card_le_card_of_injective h_bij.symm h_bij.symm.injective using 1;
    · convert Nat.card_congr h_bij using 1;
      convert Fintype.card_eq_nat_card;
    · convert Nat.card_eq_finsetCard ( Finset.filter ( fun s : Fin ( n + 1 ) → ℕ => ∑ i, s i < m + 1 ) ( Finset.Iic ( fun _ => m ) ) ) using 1;
      · have h_card : ∀ k n : ℕ, Finset.card (Finset.filter (fun s : Fin n → ℕ => ∑ i, s i ≤ k) (Finset.Iic (fun _ => k))) = Nat.choose (k + n) n := by
          intros k n; induction' n with n ih generalizing k <;> simp_all +decide [ Nat.choose_succ_succ, Fin.sum_univ_succ ];
          · erw [ Finset.card_map, Finset.card_singleton ];
          · have h_split : Finset.filter (fun s : Fin (n + 1) → ℕ => s 0 + ∑ i : Fin n, s (Fin.succ i) ≤ k) (Finset.Iic (fun _ => k)) = Finset.biUnion (Finset.range (k + 1)) (fun j => Finset.image (fun s : Fin n → ℕ => Fin.cons j s) (Finset.filter (fun s : Fin n → ℕ => ∑ i, s i ≤ k - j) (Finset.Iic (fun _ => k - j)))) := by
              ext s; simp [Finset.mem_biUnion, Finset.mem_image];
              constructor;
              · intro hs;
                use s 0, hs.1 0, fun i => s (Fin.succ i);
                exact ⟨ ⟨ fun i => Nat.le_sub_of_add_le <| by linarith [ hs.1 i.succ, Finset.single_le_sum ( fun a _ => Nat.zero_le ( s ( Fin.succ a ) ) ) ( Finset.mem_univ i ) ], Nat.le_sub_of_add_le <| by linarith ⟩, by ext i; cases i using Fin.inductionOn <;> rfl ⟩;
              · rintro ⟨ a, ha, b, hb, rfl ⟩ ; exact ⟨ fun i => by cases i using Fin.inductionOn <;> [ exact ha; exact le_trans ( hb.1 _ ) ( Nat.sub_le _ _ ) ], by simpa using by linarith [ Nat.sub_add_cancel ha ] ⟩ ;
            rw [ h_split, Finset.card_biUnion ];
            · rw [ Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ <| fun x y hxy => by simpa [ Fin.ext_iff ] using hxy ] ; simp_all +decide [ Nat.choose_succ_succ, add_comm, add_left_comm, add_assoc ];
              exact Nat.recOn k ( by norm_num ) fun k ih => by simp_all +decide [ Nat.choose, add_comm, add_left_comm, add_assoc, Finset.sum_range_succ' ] ;
            · intro i hi j hj hij; simp_all +decide [ Finset.disjoint_left ] ;
              intro a x hx₁ hx₂ hx₃ y hy₁ hy₂ hy₃; contrapose! hij; aesop;
        convert h_card m ( n + 1 ) |> Eq.symm using 1;
        · lia;
        · rw [ ← Nat.card_eq_finsetCard ] ; congr ; ext ; simp +decide [ Nat.lt_succ_iff ];
      · rw [ ← Nat.card_eq_finsetCard ];
        fapply Nat.card_congr;
        refine' h_bij.trans _;
        refine' Equiv.subtypeEquivRight _;
        simp +zetaDelta at *;
        exact fun x hx => fun i => le_trans ( Finset.single_le_sum ( fun a _ => Nat.zero_le ( x a ) ) ( Finset.mem_univ i ) ) hx;
    · exact Set.Finite.to_subtype <| Set.finite_coe_iff.mp <| h_bij.finite_iff.mpr <| Set.finite_iff_bddAbove.mpr ⟨ fun _ => m, fun s hs => fun i => Nat.le_of_lt_succ <| by simpa using hs.out.trans_le' <| Finset.single_le_sum ( fun a _ => Nat.zero_le ( s a ) ) <| Finset.mem_univ i ⟩
--- === 6. MAIN THEOREM ===
lemma exists_vanishing_poly (S : Set (Fin n → F)) (m : ℕ) (q : ℕ)
    (hq : q = Fintype.card F) (hqpos : 0 < q)
    (h_dim : multiplicityConstraints n m * Nat.card S < N_q n m q) :
    ∃ P : MvPolynomial (Fin n) F,
      P ≠ 0 ∧ P.totalDegree < m * q ∧
      (∀ i : Fin n, MvPolynomial.degreeOf i P < q) ∧
      ∀ a ∈ S, HasZeroAtWithMultiplicity m a P := by
  -- S is finite since F is finite
  haveI : Finite ↥S := Set.Finite.to_subtype (Set.toFinite S)
  haveI : Fintype ↥S := Fintype.ofFinite ↥S
  -- Build the linear constraint map
  let shiftHom : (Fin n → F) → MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
    fun a => MvPolynomial.bind₁ (fun i => X i + C (a i))
  let L : CoeffSpace n m q F →ₗ[F] (↥S × { s : Monomial n // totalDeg s < m } → F) :=
    LinearMap.pi (fun sp =>
      (MvPolynomial.lcoeff F sp.2.val).comp
        ((shiftHom sp.1.val).toLinearMap.comp (toPolyLinearMap n m q)))
  -- Kernel is nontrivial by dimension argument
  have h_ker_ne_bot : L.ker ≠ ⊥ := by
    intro h_bot
    have h_inj := LinearMap.ker_eq_bot.mp h_bot
    have h_le := L.finrank_le_finrank_of_injective h_inj
    rw [finrank_coeffSpace] at h_le
    rw [finrank_pi_prod_eq] at h_le
    have h_card_S : Fintype.card ↥S = Nat.card ↥S := Nat.card_eq_fintype_card.symm
    have h_card_S2 : Nat.card ↥S = Nat.card S := by rfl
    rw [h_card_S, h_card_S2] at h_le
    have h_bound := card_monomial_bounded_eq n m
    have : Nat.card ↑S * Fintype.card { s : Monomial n // totalDeg s < m } ≤
        Nat.card ↑S * multiplicityConstraints n m :=
      Nat.mul_le_mul_left _ h_bound
    have : multiplicityConstraints n m * Nat.card ↑S =
        Nat.card ↑S * multiplicityConstraints n m := by ring
    linarith
  obtain ⟨c, hc_ker, hc_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ker_ne_bot
  refine ⟨toPolynomial n m q c, ?_, ?_, ?_, ?_⟩
  · -- P ≠ 0
    intro h
    apply hc_nz
    exact toPolynomial_injective n m q (h.trans (toPolyLinearMap n m q).map_zero.symm)
  · -- totalDegree P < m * q
    exact toPolynomial_totalDegree_lt n m q c (by
      intro h; apply hc_nz
      exact toPolynomial_injective n m q (h.trans (toPolyLinearMap n m q).map_zero.symm))
  · -- degreeOf i P < q
    exact fun i => toPolynomial_degreeOf_lt n m q c i hqpos
  · -- HasZeroAtWithMultiplicity
    intro a ha s hs
    have hLc : L c = 0 := LinearMap.mem_ker.mp hc_ker
    have := congr_fun hLc ⟨⟨a, ha⟩, ⟨s, hs⟩⟩
    simp only [Pi.zero_apply] at this
    exact this
noncomputable def lineRestriction
    (P : MvPolynomial (Fin n) F) (a b : Fin n → F) : Polynomial F :=
  MvPolynomial.aeval
    (fun i => Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) P
def HasUnivariateZeroAtWithMultiplicity
    (m : ℕ) (t₀ : F) (p : Polynomial F) : Prop :=
  ∀ s : ℕ, s < m →
    Polynomial.coeff
      (Polynomial.comp p (Polynomial.X + Polynomial.C t₀)) s = 0
lemma bounded_degree_vanishes_everywhere
    (P : MvPolynomial (Fin n) F)
    (hdeg : ∀ i : Fin n, MvPolynomial.degreeOf i P < Fintype.card F)
    (hzero : ∀ a : Fin n → F, MvPolynomial.eval a P = 0) :
    P = 0 := by
  exact?
omit [Fintype F] in
lemma top_homogeneousComponent_ne_zero
    (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) :
    P.homogeneousComponent P.totalDegree ≠ 0 := by
  simp +decide [ MvPolynomial.ext_iff, Finsupp.ext_iff ];
  obtain ⟨x, hx⟩ : ∃ x : Fin n →₀ ℕ, x ∈ P.support ∧ x.sum (fun _ e => e) = P.totalDegree := by
    obtain ⟨x, hx⟩ : ∃ x ∈ P.support, ∀ y ∈ P.support, y.sum (fun _ e => e) ≤ x.sum (fun _ e => e) := by
      exact Finset.exists_max_image _ _ ⟨ Classical.choose ( Finset.nonempty_of_ne_empty ( by simpa ) ), Classical.choose_spec ( Finset.nonempty_of_ne_empty ( by simpa ) ) ⟩;
    exact ⟨ x, hx.1, le_antisymm ( Finset.le_sup ( f := fun s => s.sum fun x e => e ) hx.1 ) ( Finset.sup_le fun y hy => hx.2 y hy ) ⟩;
  simp_all +decide [ MvPolynomial.coeff_homogeneousComponent ];
  exact ⟨ x, hx.2, hx.1 ⟩
omit [Fintype F] in
lemma homogeneousComponent_degreeOf_lt
    (P : MvPolynomial (Fin n) F) (q : ℕ)
    (hdeg : ∀ i : Fin n, MvPolynomial.degreeOf i P < q) :
    ∀ i : Fin n,
      MvPolynomial.degreeOf i (P.homogeneousComponent P.totalDegree) < q := by
  intro i
  have h_support : (homogeneousComponent P.totalDegree P).support ⊆ P.support := by
    grind +suggestions;
  simp_all +decide [ degreeOf_eq_sup ];
  exact lt_of_le_of_lt ( Finset.sup_mono h_support ) ( hdeg i )
lemma lineRestriction_natDegree_le_totalDegree
    (P : MvPolynomial (Fin n) F) (a b : Fin n → F) :
    (lineRestriction P a b).natDegree ≤ P.totalDegree := by
  refine' le_trans ( Polynomial.natDegree_sum_le _ _ ) ( Finset.sup_le _ );
  intro s hs;
  refine' le_trans _ ( Finset.le_sup hs );
  refine' le_trans ( Polynomial.natDegree_C_mul_le _ _ ) _;
  refine' le_trans ( Polynomial.natDegree_prod_le _ _ ) _;
  refine' Finset.sum_le_sum fun i _ => _;
  by_cases hi : b i = 0 <;> simp +decide [ hi, Polynomial.natDegree_add_eq_right_of_natDegree_lt ]
lemma polynomial_eq_zero_of_roots_with_multiplicity
    (p : Polynomial F) (m : ℕ) (hm : 0 < m)
    (hdeg : p.natDegree < m * Fintype.card F)
    (hroots : ∀ t₀ : F, HasUnivariateZeroAtWithMultiplicity m t₀ p) :
    p = 0 := by
  -- By definition of HasUnivariateZeroAtWithMultiplicity, for each t₀ : F, (X - C t₀)^m divides p.
  have h_div : ∀ t₀ : F, (Polynomial.X - Polynomial.C t₀) ^ m ∣ p := by
    intro t₀;
    rw [ Polynomial.X_sub_C_pow_dvd_iff ];
    rw [ Polynomial.X_pow_dvd_iff ];
    exact hroots t₀;
  -- Since there are $q$ such roots, the product $(X - C t₀)^m$ over all $t₀ : F$ divides $p$.
  have h_prod_div : (∏ t₀ : F, (Polynomial.X - Polynomial.C t₀)) ^ m ∣ p := by
    rw [ ← Finset.prod_pow ];
    convert Finset.prod_dvd_of_coprime _ _;
    · exact fun x _ y _ hxy => IsCoprime.pow ( Polynomial.irreducible_X_sub_C _ |> fun h => h.coprime_iff_not_dvd.mpr fun h' => hxy <| by simpa [ sub_eq_iff_eq_add ] using Polynomial.dvd_iff_isRoot.mp h' );
    · aesop;
  refine' Polynomial.eq_zero_of_dvd_of_natDegree_lt h_prod_div _;
  rw [ Polynomial.natDegree_pow, Polynomial.natDegree_prod _ _ fun x _ => Polynomial.X_sub_C_ne_zero x ] ; simp +decide [ Polynomial.natDegree_sub_eq_left_of_natDegree_lt ] ; linarith;
lemma multiplicity_on_line
    (P : MvPolynomial (Fin n) F) (a b : Fin n → F) (m : ℕ) (t₀ : F) :
    HasZeroAtWithMultiplicity m (a + t₀ • b) P →
      HasUnivariateZeroAtWithMultiplicity m t₀ (lineRestriction P a b) := by
  intro h;
  -- By definition of HasZeroAtWithMultiplicity, for all monomials s with totalDeg s < m, the coefficient of s in the shifted polynomial is zero.
  have h_shift : ∀ s : Monomial n, totalDeg s < m → MvPolynomial.coeff s (MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (a i + t₀ * b i)) P) = 0 := by
    exact h;
  intro s hs
  have h_coeff : Polynomial.coeff (MvPolynomial.aeval (fun i => Polynomial.C (b i) * Polynomial.X) (MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (a i + t₀ * b i)) P)) s = 0 := by
    rw [ MvPolynomial.aeval_def, MvPolynomial.eval₂_eq' ];
    rw [ Polynomial.finset_sum_coeff, Finset.sum_eq_zero ] ; intros ; simp_all +decide [ Polynomial.coeff_C, Polynomial.coeff_X_pow, mul_pow, Finset.prod_mul_distrib ];
    rw [ Polynomial.coeff_mul, Finset.sum_eq_zero ] ; simp_all +decide [ Polynomial.coeff_C, Polynomial.coeff_X_pow ];
    intro a b hab; rcases a with ( _ | a ) <;> rcases b with ( _ | b ) <;> simp_all +decide [ Polynomial.coeff_C, Polynomial.coeff_X_pow, Finset.prod_pow_eq_pow_sum ] ;
    · contrapose! h_shift;
      refine' ⟨ _, _, ‹_› ⟩;
      refine' lt_of_le_of_lt _ hs;
      simp +decide [ totalDeg, h_shift.2 ];
      simp +decide [ Finsupp.sum_fintype ];
    · contrapose! h_shift;
      use ‹Fin n →₀ ℕ›;
      simp_all +decide [ totalDeg ];
      rw [ Finsupp.sum_fintype ] ; aesop;
      exact fun _ => rfl;
    · contrapose! h_shift;
      rw [ eq_comm, Finset.sum_eq_zero_iff_of_nonneg ] at h_shift <;> aesop;
    · rw [ Polynomial.coeff_eq_zero_of_natDegree_lt ] <;> simp_all +decide [ Polynomial.natDegree_prod', Finset.prod_eq_zero_iff ];
      exact le_trans ( Polynomial.natDegree_prod_le _ _ ) ( Finset.sum_nonpos fun _ _ => Polynomial.natDegree_pow_le.trans ( by simp +decide ) ) |> le_trans <| by linarith;
  convert h_coeff using 1;
  unfold lineRestriction;
  simp +decide [ MvPolynomial.eval₂_eq', Polynomial.eval₂_finset_sum ];
  conv_lhs => rw [ MvPolynomial.as_sum P ];
  simp +decide [ Polynomial.comp_assoc, Polynomial.prod_comp, Polynomial.sum_comp, MvPolynomial.aeval_def, MvPolynomial.monomial_eq ];
  exact Finset.sum_congr rfl fun _ _ => by congr; ext; ring;
lemma restriction_top_degree_coeff
    (P : MvPolynomial (Fin n) F) (a b : Fin n → F) :
    let d := P.totalDegree
    let P₀ := P.homogeneousComponent d
    Polynomial.coeff (lineRestriction P a b) d =
      MvPolynomial.aeval b P₀ := by
  simp +decide [ lineRestriction, MvPolynomial.homogeneousComponent_apply ];
  simp +decide [ MvPolynomial.aeval_def, MvPolynomial.eval₂_eq' ];
  rw [ Finset.sum_filter, Finset.sum_congr rfl ];
  intro s hs; split_ifs with h; simp_all +decide [ Polynomial.coeff_X_pow, Polynomial.coeff_C, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, MvPolynomial.eval_monomial ] ;
  · rw [ ← h, Finsupp.degree ];
    erw [ Finset.prod_congr rfl fun i _ => by rw [ add_comm, add_pow ] ];
    rw [ Finset.prod_sum ];
    rw [ Polynomial.finset_sum_coeff, Finset.sum_eq_single ( fun i _ => s i ) ] <;> simp +decide [ Polynomial.coeff_X_pow, Polynomial.coeff_C, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum ];
    · simp +decide [ mul_pow, Finset.prod_mul_distrib, Polynomial.coeff_X_pow, Polynomial.coeff_C, Finset.prod_pow_eq_pow_sum ];
      rw [ Polynomial.coeff_mul, Finset.sum_eq_single ( 0, ∑ i ∈ s.support, s i ) ] <;> simp +decide [ Polynomial.coeff_X_pow, Polynomial.coeff_C, Finset.prod_pow_eq_pow_sum ];
      · simp +decide [ Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod ];
        exact fun h => False.elim <| h <| Finset.sum_subset ( Finset.subset_univ _ ) fun i _ hi => by aesop;
      · grind +suggestions;
    · intro b_1 hb_1 hb_1_ne
      have h_deg : ∑ i, b_1 i (Finset.mem_univ i) < ∑ i ∈ s.support, s i := by
        rw [ ← Finset.sum_subset ( Finset.subset_univ s.support ) ];
        · refine' Finset.sum_lt_sum _ _;
          · exact fun i hi => hb_1 i;
          · grind +revert;
        · exact fun i _ hi => le_antisymm ( le_trans ( hb_1 i ) ( by aesop ) ) ( Nat.zero_le _ );
      rw [ Polynomial.coeff_eq_zero_of_natDegree_lt ];
      refine' lt_of_le_of_lt _ h_deg;
      refine' le_trans ( Polynomial.natDegree_mul_le .. ) _;
      refine' le_trans ( add_le_add ( Polynomial.natDegree_mul_le .. ) le_rfl ) _;
      refine' le_trans ( add_le_add_three ( Polynomial.natDegree_prod_le _ _ ) ( Polynomial.natDegree_prod_le _ _ ) ( Polynomial.natDegree_prod_le _ _ ) ) _;
      simp +decide [ Polynomial.natDegree_mul', Polynomial.natDegree_pow ];
      exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right ( Nat.zero_le _ ) ( by by_cases hi : b i = 0 <;> simp +decide [ hi ] );
  · rw [ Polynomial.coeff_eq_zero_of_natDegree_lt ] <;> simp_all +decide [ Polynomial.natDegree_prod', Finsupp.degree ];
    refine' lt_of_le_of_lt ( Polynomial.natDegree_prod_le _ _ ) _;
    refine' lt_of_le_of_lt _ ( lt_of_le_of_ne ( Finset.le_sup ( f := fun s => Finsupp.sum s fun x e => e ) ( MvPolynomial.mem_support_iff.mpr hs ) ) h );
    refine' le_trans ( Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le ) _;
    refine' le_trans ( Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ( Polynomial.natDegree_add_le _ _ ) ( Nat.zero_le _ ) ) _ ; simp +decide [ Finsupp.sum_fintype ];
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right ( Nat.zero_le _ ) ( by by_cases hi : b i = 0 <;> simp +decide [ hi ] )
lemma lemma_7 (K : Set (Fin n → F)) (hK : IsKakeyaSet K)
    (m : ℕ) (hm : 0 < m) :
    let q := Fintype.card F
    (Nat.card K : ℚ) ≥
      (N_q n m q : ℚ) / (multiplicityConstraints n m : ℚ) := by
  let q := Fintype.card F
  set C := multiplicityConstraints n m
  by_contra! h_small
  have h_dim : C * Nat.card K < N_q n m q := by
    by_cases hC : C = 0 <;> simp_all +decide [ Nat.succ_div ];
    rw [ lt_div_iff₀ ( Nat.cast_pos.mpr ( Nat.pos_of_ne_zero hC ) ) ] at h_small ; norm_cast at * ; linarith!
  obtain ⟨P, hP_nz, hP_deg, hP_ind_deg, hP_zero⟩ :=
    exists_vanishing_poly K m q rfl (by exact Fintype.card_pos) h_dim
  let d := P.totalDegree
  let P₀ := P.homogeneousComponent d
  have hP₀_zero : ∀ b : Fin n → F, MvPolynomial.eval b P₀ = 0 := by
    intro b
    obtain ⟨a, ha_line⟩ := hK b
    let p := lineRestriction P a b
    have h_p_roots : ∀ t₀ : F, HasUnivariateZeroAtWithMultiplicity m t₀ p := by
      intro t₀
      exact multiplicity_on_line P a b m t₀ (hP_zero (a + t₀ • b) (ha_line t₀))
    have hp_zero : p = 0 := by
      apply polynomial_eq_zero_of_roots_with_multiplicity p m hm
      · exact (lineRestriction_natDegree_le_totalDegree P a b).trans_lt hP_deg
      · exact h_p_roots
    have h_coeff_d : Polynomial.coeff p d = 0 := by
      rw [hp_zero]; simp
    rw [show p = lineRestriction P a b from rfl] at h_coeff_d
    rw [restriction_top_degree_coeff P a b] at h_coeff_d
    simpa using h_coeff_d
  have hP₀_eq_zero : P₀ = 0 := by
    apply bounded_degree_vanishes_everywhere P₀
    · exact homogeneousComponent_degreeOf_lt P q hP_ind_deg
    · exact hP₀_zero
  have : P₀ ≠ 0 := top_homogeneousComponent_ne_zero P hP_nz
  contradiction
theorem kakeya_lower_bound :
    ∃ c₀ c₁ : ℝ, c₀ > 0 ∧ c₁ > 0 ∧
      ∀ (F : Type*) [Field F] [Fintype F] (n : ℕ)
        (K : Set (Fin n → F)),
        IsKakeyaSet K →
          (Nat.card K : ℝ) ≥
            c₀ * (c₁ * (Fintype.card F : ℝ)) ^ n := by
  refine' ⟨ 1, 1 / 4, _, _, _ ⟩ <;> norm_num;
  intro F _ _ n K hK
  by_cases hn : n = 0;
  · obtain ⟨ a, ha ⟩ := hK 0;
    rw [ Set.ncard_eq_toFinset_card _ ] ; norm_num [ hn ];
    exact ⟨ _, ha 0 ⟩;
  · -- By lemma_7, we have |K| ≥ N_q(n, n, q) / C(2n-1, n).
    have h_lemma_7 : (Nat.card K : ℚ) ≥ (N_q n n (Fintype.card F) : ℚ) / (Nat.choose (2 * n - 1) n : ℚ) := by
      have := @lemma_7 F _ _ n K hK n ( Nat.pos_of_ne_zero hn );
      unfold multiplicityConstraints at this; simp_all +decide [ two_mul, add_assoc ] ;
    -- We need to show that $N_q(n, n, q) \geq q^n$.
    have h_N_q_ge_q_n : (N_q n n (Fintype.card F) : ℚ) ≥ (Fintype.card F : ℚ) ^ n := by
      -- The set of monomials with total degree less than $nq$ and each coordinate less than $q$ includes all monomials with each coordinate in $\{0, \ldots, q-1\}$.
      have h_monomials : {s : Monomial n | totalDeg s < n * Fintype.card F ∧ ∀ i, s.toFun i < Fintype.card F} ⊇ Set.image (fun s : Fin n → Fin (Fintype.card F) => Finsupp.equivFunOnFinite.symm (fun i => (s i).val)) (Set.univ : Set (Fin n → Fin (Fintype.card F))) := by
        rintro _ ⟨ s, -, rfl ⟩ ; simp +decide [ totalDeg ] ;
        simp +decide [ Finsupp.sum_fintype, Finset.sum_range ];
        exact ⟨ lt_of_lt_of_le ( Finset.sum_lt_sum_of_nonempty ⟨ ⟨ 0, Nat.pos_of_ne_zero hn ⟩, Finset.mem_univ _ ⟩ fun i _ => Fin.is_lt ( s i ) ) ( by simp +decide ), fun i => Fin.is_lt ( s i ) ⟩;
      have h_card_image : Nat.card (Set.image (fun s : Fin n → Fin (Fintype.card F) => Finsupp.equivFunOnFinite.symm (fun i => (s i).val)) (Set.univ : Set (Fin n → Fin (Fintype.card F)))) = (Fintype.card F : ℕ) ^ n := by
        rw [ Nat.card_image_of_injective ] <;> norm_num [ Function.Injective ];
        simp +decide [ funext_iff, Fin.ext_iff ];
      have h_card_ge : Nat.card {s : Monomial n | totalDeg s < n * Fintype.card F ∧ ∀ i, s.toFun i < Fintype.card F} ≥ Nat.card (Set.image (fun s : Fin n → Fin (Fintype.card F) => Finsupp.equivFunOnFinite.symm (fun i => (s i).val)) (Set.univ : Set (Fin n → Fin (Fintype.card F)))) := by
        apply_rules [ Nat.card_mono ];
        have h_finite : Finite {s : Monomial n | totalDeg s < n * Fintype.card F ∧ ∀ i, s.toFun i < Fintype.card F} := by
          have h_finite : Finite {s : Fin n →₀ ℕ | ∀ i, s i < Fintype.card F} := by
            exact Set.Finite.to_subtype <| Set.Finite.subset ( Set.finite_Iic <| Finsupp.equivFunOnFinite.symm fun _ => Fintype.card F - 1 ) fun s hs => by exact fun i => Nat.le_sub_one_of_lt <| hs i;
          exact Set.Finite.to_subtype <| Set.Finite.subset ( Set.finite_coe_iff.mp h_finite ) fun x hx => hx.2;
        exact Set.finite_coe_iff.mp h_finite;
      exact_mod_cast h_card_image ▸ h_card_ge;
    -- We need to show that $C(2n-1, n) \leq 4^n$.
    have h_C_le_4_n : (Nat.choose (2 * n - 1) n : ℚ) ≤ 4 ^ n := by
      have h_C_le_4_n : (Nat.choose (2 * n - 1) n : ℚ) ≤ 2 ^ (2 * n - 1) := by
        exact_mod_cast by rw [ ← Nat.sum_range_choose ] ; exact Finset.single_le_sum ( fun x _ => Nat.zero_le _ ) ( Finset.mem_range.mpr ( by omega ) ) ;
      exact h_C_le_4_n.trans ( by rw [ show ( 4 : ℚ ) ^ n = 2 ^ ( 2 * n ) by norm_num [ pow_mul ] ] ; exact pow_le_pow_right₀ ( by norm_num ) ( Nat.sub_le _ _ ) );
    rw [ div_mul_eq_mul_div, div_pow, div_le_iff₀ ] <;> norm_num;
    rw [ ge_iff_le, div_le_iff₀ ] at h_lemma_7 <;> norm_cast at *;
    · exact h_N_q_ge_q_n.trans ( h_lemma_7.trans ( Nat.mul_le_mul_left _ h_C_le_4_n ) );
    · exact Nat.choose_pos ( Nat.le_sub_one_of_lt ( by linarith [ Nat.pos_of_ne_zero hn ] ) )
end KakeyaMultiplicity
