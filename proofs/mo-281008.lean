import OMAStatements.S_mo_281008

open OMA.S_mo_281008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  rintro ⟨c, hc, hbound⟩
  let m : ℕ := max 2 (Nat.ceil (33 / c ^ 2) + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_big : 33 / c ^ 2 < (m : ℝ) := by
    have h1 : (Nat.ceil (33 / c ^ 2) : ℝ) < (Nat.ceil (33 / c ^ 2) + 1 : ℕ) := by
      push_cast; linarith
    have h2 : ((Nat.ceil (33 / c ^ 2) + 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (le_max_right 2 (Nat.ceil (33 / c ^ 2) + 1))
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_of_lt_of_le h1 h2)
  let x : Fin m → ℝ := fun i => if i.val = 0 then 1 else 0
  have hx_bounds : ∀ i : Fin m, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i
    simp only [x]
    split_ifs <;> norm_num
  have hsum_x : ∑ i : Fin m, x i = 1 := by
    rw [Finset.sum_eq_single (⟨0, hm_pos⟩ : Fin m)]
    · simp [x]
    · intro b _ hb
      have hb0 : b.val ≠ 0 := by
        intro h0
        apply hb
        exact Fin.ext h0
      simp [x, hb0]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hmean : sampleMean m 1 x = 1 / (m : ℝ) := by
    simp [sampleMean, hsum_x]
  let ε : ℝ := (m : ℝ) - 1
  have hε_pos : 0 < ε := by linarith
  have h1ε_mean : (1 + ε) * sampleMean m 1 x = 1 := by
    rw [hmean]
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_real_pos
    simp only [ε]
    field_simp [hm_ne]
    ring
  have htail_ge : 1 / (m : ℝ) ≤ sampleTail m 1 x ε := by
    unfold sampleTail
    rw [Nat.choose_one_right]
    have hmem : ({⟨0, hm_pos⟩} : Finset (Fin m)) ∈
        ((Finset.univ : Finset (Fin m)).powersetCard 1).filter
          (fun S => (1 + ε) * sampleMean m 1 x ≤ S.sum x) := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, Finset.card_singleton _⟩, ?_⟩
      rw [h1ε_mean, Finset.sum_singleton]
      simp
    have hcard : (1 : ℝ) ≤
        (((Finset.univ : Finset (Fin m)).powersetCard 1).filter
          (fun S => (1 + ε) * sampleMean m 1 x ≤ S.sum x)).card := by
      exact_mod_cast Finset.one_le_card.mpr ⟨_, hmem⟩
    exact div_le_div_of_nonneg_right hcard (le_of_lt hm_real_pos)
  have hle := hbound m 1 x Nat.one_pos (by omega) hx_bounds ε hε_pos
  have h1m_le_exp : 1 / (m : ℝ) ≤ Real.exp (-c * ε ^ 2 * sampleMean m 1 x) :=
    le_trans htail_ge hle
  let t : ℝ := c * ε ^ 2 * sampleMean m 1 x
  have ht_eq : t = c * ((m : ℝ) - 1) ^ 2 / (m : ℝ) := by
    simp only [t, ε, hmean]
    ring
  have ht_ge : c * (m : ℝ) / 4 ≤ t := by
    rw [ht_eq]
    have hsq : ((m : ℝ) / 2) ^ 2 ≤ ((m : ℝ) - 1) ^ 2 := by
      nlinarith
    have hmul : c * ((m : ℝ) / 2) ^ 2 ≤ c * ((m : ℝ) - 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (le_of_lt hc)
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hm_real_pos)
    have hsimp : c * ((m : ℝ) / 2) ^ 2 / (m : ℝ) = c * (m : ℝ) / 4 := by
      field_simp [ne_of_gt hm_real_pos]
      ring
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have hexp_ge : t ^ 2 / 2 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg (le_of_lt ht_pos) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hsum
    linarith
  have hneg : -c * ε ^ 2 * sampleMean m 1 x = -t := by
    simp only [t]
    ring
  rw [hneg, Real.exp_neg] at h1m_le_exp
  have hexp_le : Real.exp t ≤ (m : ℝ) := by
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hmul := mul_le_mul_of_nonneg_right h1m_le_exp (le_of_lt hexp_pos)
    rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hm_real_pos)
    have hleft : (m : ℝ) * (1 / (m : ℝ) * Real.exp t) = Real.exp t := by
      field_simp [ne_of_gt hm_real_pos]
    linarith
  have ht2_le : t ^ 2 ≤ 2 * (m : ℝ) := by linarith
  have ht2_ge : (c * (m : ℝ) / 4) ^ 2 ≤ t ^ 2 := by
    have hpos : 0 ≤ c * (m : ℝ) / 4 := by positivity
    nlinarith
  have hc2m_le : c ^ 2 * (m : ℝ) ≤ 32 := by
    have h1 : c ^ 2 * (m : ℝ) ^ 2 ≤ 32 * (m : ℝ) := by nlinarith
    nlinarith
  have hc2m_gt : 33 < c ^ 2 * (m : ℝ) := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
    have hmul := mul_lt_mul_of_pos_left hm_big hc2_pos
    have hleft : c ^ 2 * (33 / c ^ 2) = 33 := by
      field_simp [ne_of_gt hc2_pos]
    linarith
  linarith
