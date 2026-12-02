import OMAStatements.S_mo_484164

open OMA.S_mo_484164

namespace OMA.P_mo_484164

private lemma two_pow_eq_three_pow {p q : ℕ} (h : (2 : ℂ) ^ p = (3 : ℂ) ^ q) :
    p = 0 ∧ q = 0 := by
  have hN : (2 ^ p : ℕ) = (3 ^ q : ℕ) := by
    exact_mod_cast h
  have hp : p = 0 := by
    by_contra hp0
    have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 hp0
    rw [hN] at h2dvd
    have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
    norm_num at h23
  subst hp
  simp only [pow_zero] at hN
  have hq : q = 0 := by
    by_contra hq0
    have h3dvd : 3 ∣ 3 ^ q := dvd_pow_self 3 hq0
    rw [← hN] at h3dvd
    norm_num at h3dvd
  exact ⟨rfl, hq⟩

private lemma two_pow_mul_three_pow_eq_one_nat {p q : ℕ}
    (h : (2 : ℂ) ^ p * (3 : ℂ) ^ q = 1) : p = 0 ∧ q = 0 := by
  have hN : (2 ^ p * 3 ^ q : ℕ) = 1 := by
    exact_mod_cast h
  have h1 : 2 ^ p = 1 := by
    have h2 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
    have h3 : 1 ≤ 3 ^ q := Nat.one_le_pow q 3 (by norm_num)
    nlinarith
  have h2 : 3 ^ q = 1 := by
    rw [h1, one_mul] at hN
    exact hN
  have hp : p = 0 := by
    by_contra hp0
    have h2dvd : 2 ∣ 2 ^ p := dvd_pow_self 2 hp0
    rw [h1] at h2dvd
    norm_num at h2dvd
  have hq : q = 0 := by
    by_contra hq0
    have h3dvd : 3 ∣ 3 ^ q := dvd_pow_self 3 hq0
    rw [h2] at h3dvd
    norm_num at h3dvd
  exact ⟨hp, hq⟩

private lemma two_three_indep :
    ∀ m n : ℤ, (2 : ℂ) ^ m * (3 : ℂ) ^ n = 1 → m = 0 ∧ n = 0 := by
  intro m n h
  cases m with
  | ofNat p =>
    cases n with
    | ofNat q =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast] at h
      obtain ⟨hp, hq⟩ := two_pow_mul_three_pow_eq_one_nat h
      simp [hp, hq]
    | negSucc q =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc] at h
      have h3ne : ((3 : ℂ) ^ (q + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have heq : (2 : ℂ) ^ p = (3 : ℂ) ^ (q + 1) := by
        have := congrArg (· * (3 : ℂ) ^ (q + 1)) h
        simpa [mul_assoc, inv_mul_cancel₀ h3ne] using this
      obtain ⟨_, hq⟩ := two_pow_eq_three_pow heq
      omega
  | negSucc p =>
    cases n with
    | ofNat q =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc] at h
      have h2ne : ((2 : ℂ) ^ (p + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have heq : (2 : ℂ) ^ (p + 1) = (3 : ℂ) ^ q := by
        have := congrArg ((2 : ℂ) ^ (p + 1) * ·) h
        simpa [mul_assoc, mul_inv_cancel₀ h2ne] using this.symm
      obtain ⟨hp, _⟩ := two_pow_eq_three_pow heq
      omega
    | negSucc q =>
      rw [zpow_negSucc, zpow_negSucc] at h
      have h2ne : ((2 : ℂ) ^ (p + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h3ne : ((3 : ℂ) ^ (q + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have heq : (2 : ℂ) ^ (p + 1) * (3 : ℂ) ^ (q + 1) = 1 := by
        have := congrArg (· * ((2 : ℂ) ^ (p + 1) * (3 : ℂ) ^ (q + 1))) h
        have hmul : ((2 : ℂ) ^ (p + 1))⁻¹ * ((3 : ℂ) ^ (q + 1))⁻¹ *
            ((2 : ℂ) ^ (p + 1) * (3 : ℂ) ^ (q + 1)) = 1 := by
          field_simp [h2ne, h3ne]
        rw [hmul, one_mul] at this
        exact this.symm
      obtain ⟨hp, _⟩ := two_pow_mul_three_pow_eq_one_nat heq
      omega

private lemma eval_single {K : Type} [Field K] (u : Kˣ × Kˣ) (i j : ℤ) (c : K) :
    evaluate u (AddMonoidAlgebra.single (i, j) c) =
      c * ((u.1 : K) ^ i * (u.2 : K) ^ j) := by
  unfold evaluate
  rw [AddMonoidAlgebra.lift_single]
  simp [smul_eq_mul]

private lemma isMaximal_point {K : Type} [Field K] (u : Kˣ × Kˣ) :
    Ideal.IsMaximal (point u) := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h1
    have h0 : evaluate u 1 = 0 := h1
    rw [map_one] at h0
    exact one_ne_zero h0
  · intro J x hle hxnot hx
    have hne : evaluate u x ≠ 0 := by
      intro h0
      exact hxnot h0
    let y : Laurent K := AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (evaluate u x)⁻¹
    have hy : evaluate u y = (evaluate u x)⁻¹ := by
      rw [eval_single]
      simp
    have hmem1 : (1 - y * x) ∈ point u := by
      change evaluate u (1 - y * x) = 0
      rw [map_sub, map_one, map_mul, hy, inv_mul_cancel₀ hne, sub_self]
    have hmem2 : y * x ∈ J := J.mul_mem_left y hx
    have hsum : (1 - y * x) + y * x ∈ J := J.add_mem (hle hmem1) hmem2
    simpa [sub_add_cancel] using hsum

private lemma not_finiteFixedOrbits : ¬ FiniteFixedOrbits := by
  intro hfin
  let a : ℂˣ × ℂˣ := (Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (3 : ℂ) (by norm_num))
  have ha : ∀ m n : ℤ, (a.1 : ℂ) ^ m * (a.2 : ℂ) ^ n = 1 → m = 0 ∧ n = 0 := by
    intro m n h
    exact two_three_indep m n h
  let f : Laurent ℂ :=
    AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : ℂ) -
      AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : ℂ)
  have hf_card : 1 < f.coeff.support.card := by
    have h10 : ((1 : ℤ), (0 : ℤ)) ∈ f.coeff.support := by
      rw [Finsupp.mem_support_iff]
      simp [f]
    have h00 : ((0 : ℤ), (0 : ℤ)) ∈ f.coeff.support := by
      rw [Finsupp.mem_support_iff]
      simp [f]
    have hsub : ({((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) ⊆
        f.coeff.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h10
      · exact h00
    have hle := Finset.card_le_card hsub
    have hcard : ({((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)).card = 2 := by
      decide
    omega
  have hS_fin := hfin ℂ a ha f f hf_card hf_card
  let u5 : ℂˣ := Units.mk0 (5 : ℂ) (by norm_num)
  let u : ℕ → ℂˣ × ℂˣ := fun k => (1, u5 ^ k)
  let O : ℕ → Set (Ideal (Laurent ℂ)) := fun k => orbit a (u k)
  have hmem : ∀ k : ℕ, O k ∈
      {X | (∀ P ∈ X, Ideal.IsMaximal P) ∧
        ∃ w, X = orbit a w ∧ (∃ P ∈ X, f ∈ P) ∧ (∃ Q ∈ X, f ∈ Q)} := by
    intro k
    refine ⟨?_, u k, rfl, ?_, ?_⟩
    · rintro P ⟨m, rfl⟩
      exact isMaximal_point _
    · refine ⟨point (u k), ⟨0, by simp⟩, ?_⟩
      change evaluate (u k) f = 0
      simp [f, eval_single, u]
    · refine ⟨point (u k), ⟨0, by simp⟩, ?_⟩
      change evaluate (u k) f = 0
      simp [f, eval_single, u]
  have hO_inj : Function.Injective O := by
    intro k₁ k₂ heq
    have hp1 : point (u k₁) ∈ O k₂ := by
      rw [← heq]
      exact ⟨0, by simp⟩
    obtain ⟨m, hm⟩ := hp1
    have hf1 : f ∈ point (u k₁) := by
      change evaluate (u k₁) f = 0
      simp [f, eval_single, u]
    have hf2 : f ∈ point (a ^ m * u k₂) := by
      rwa [← hm] at hf1
    have hf2_eval : evaluate (a ^ m * u k₂) f = 0 := hf2
    have h2m : (2 : ℂ) ^ m = 1 := by
      simp only [f, map_sub, eval_single, zpow_one, zpow_zero, mul_one, one_mul,
        sub_eq_zero] at hf2_eval
      simpa [a, u] using hf2_eval
    have hm0 : m = 0 := (two_three_indep m 0 (by simpa using h2m)).1
    subst hm0
    simp only [zpow_zero, one_mul] at hm
    let g : Laurent ℂ :=
      AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : ℂ) -
        AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) ((5 : ℂ) ^ k₁)
    have hg1 : g ∈ point (u k₁) := by
      change evaluate (u k₁) g = 0
      simp [g, eval_single, u, u5]
    have hg2 : g ∈ point (u k₂) := by
      rwa [← hm] at hg1
    have hg2_eval : evaluate (u k₂) g = 0 := hg2
    have h5eq : (5 : ℂ) ^ k₂ = (5 : ℂ) ^ k₁ := by
      simp only [g, map_sub, eval_single, zpow_zero, zpow_one, one_mul, mul_one,
        sub_eq_zero] at hg2_eval
      simpa [u, u5] using hg2_eval
    have h5N : (5 ^ k₂ : ℕ) = (5 ^ k₁ : ℕ) := by
      exact_mod_cast h5eq
    exact (Nat.pow_right_injective (by norm_num : 1 < 5) h5N).symm
  have hsub : Set.range O ⊆
      {X | (∀ P ∈ X, Ideal.IsMaximal P) ∧
        ∃ w, X = orbit a w ∧ (∃ P ∈ X, f ∈ P) ∧ (∃ Q ∈ X, f ∈ Q)} := by
    rintro _ ⟨k, rfl⟩
    exact hmem k
  exact Set.infinite_range_of_injective hO_inj (hS_fin.subset hsub)

end OMA.P_mo_484164

open OMA.P_mo_484164 in
theorem OMA.solution : type_of% @OMA.S_mo_484164.main := by
  constructor
  · intro K _ _ u v
    ext I
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a * u * v⁻¹, ?_⟩
      simp [mul_assoc]
    · rintro ⟨a, rfl⟩
      refine ⟨a * v * u⁻¹, ?_⟩
      simp [mul_assoc]
  · exact not_finiteFixedOrbits
