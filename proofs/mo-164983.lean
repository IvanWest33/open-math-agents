import OMAStatements.S_mo_164983

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  have : Fintype G := Fintype.ofFinite G
  have hcard : Fintype.card G = 4 := by simpa [Nat.card_eq_fintype_card] using h
  constructor
  · by_cases hcyc : IsCyclic G
    · exact Or.inl hcyc
    · right
      refine ⟨h, ?_⟩
      have hpow2 : ∀ x : G, x ^ 2 = 1 := by
        intro x
        have hdvd : orderOf x ∣ 4 := by
          rw [← hcard]
          exact orderOf_dvd_card
        have hne4 : orderOf x ≠ 4 := by
          intro h4
          apply hcyc
          exact isCyclic_of_orderOf_eq_card x (by rw [h4, h])
        have hdvd2 : orderOf x ∣ 2 := by
          have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
          have hpos : 0 < orderOf x := orderOf_pos x
          rcases hdvd with ⟨k, hk⟩
          interval_cases hord : orderOf x
          · exact one_dvd 2
          · exact dvd_refl 2
          · omega
          · exact absurd rfl hne4
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
      have hexp_dvd : Monoid.exponent G ∣ 2 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one hpow2
      have hexp_ne0 : Monoid.exponent G ≠ 0 := by
        intro h0
        rw [h0] at hexp_dvd
        exact absurd (zero_dvd_iff.mp hexp_dvd) (by norm_num)
      have hexp_ne1 : Monoid.exponent G ≠ 1 := by
        intro h1
        have htriv : Subsingleton G := by
          refine ⟨fun a b => ?_⟩
          have ha : a = 1 := by simpa [h1] using Monoid.pow_exponent_eq_one a
          have hb : b = 1 := by simpa [h1] using Monoid.pow_exponent_eq_one b
          rw [ha, hb]
        have hle1 : Fintype.card G ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr htriv
        omega
      have hexp_le : Monoid.exponent G ≤ 2 := Nat.le_of_dvd (by norm_num) hexp_dvd
      omega
  · rintro ⟨⟨g, hg⟩, hkf⟩
    have hpow : g ^ 2 = 1 := by
      rw [← hkf.exponent_two]
      exact Monoid.pow_exponent_eq_one g
    have hord_le : orderOf g ≤ 2 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hpow)
    have hord_eq : orderOf g = 4 := by
      rw [← h]
      have htop : Subgroup.zpowers g = ⊤ := by
        ext x
        simp only [Subgroup.mem_top, iff_true]
        exact hg x
      rw [← Subgroup.card_top, ← htop, Nat.card_zpowers]
    omega
