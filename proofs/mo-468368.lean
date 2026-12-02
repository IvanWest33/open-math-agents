import OMAStatements.S_mo_468368

open Filter
open scoped Topology NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  by_cases hH : Nontrivial H
  · have : Nontrivial H := hH
    have hnorm1 : ‖(1 : H →L[ℂ] H)‖₊ = 1 := nnnorm_one
    have hsr_le : spectralRadius ℂ A ≤ ‖A‖₊ := spectrum.spectralRadius_le_nnnorm A
    have hsr_ne_top : spectralRadius ℂ A ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top hsr_le
    constructor
    · intro hpos
      have hsr_lt_norm : (spectralRadius ℂ A).toReal < ‖A‖ := by linarith
      have hAnorm_pos : 0 < ‖A‖ :=
        lt_of_le_of_lt ENNReal.toReal_nonneg hsr_lt_norm
      have hsr_lt_enn : spectralRadius ℂ A < ENNReal.ofReal ‖A‖ := by
        rw [← ENNReal.ofReal_toReal hsr_ne_top]
        exact ENNReal.ofReal_lt_ofReal_iff hAnorm_pos |>.mpr hsr_lt_norm
      have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
      have hev1 : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) < ENNReal.ofReal ‖A‖ :=
        htend.eventually (gt_mem_nhds hsr_lt_enn)
      have hev2 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
      obtain ⟨n, hn_lt, hn_pos⟩ := (hev1.and hev2).exists
      refine ⟨n, hn_pos, ?_⟩
      have hlt_rpow : ‖A ^ n‖ ^ (1 / (n : ℝ)) < ‖A‖ :=
        (ENNReal.ofReal_lt_ofReal_iff hAnorm_pos).mp hn_lt
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hpow_lt : (‖A ^ n‖ ^ (1 / (n : ℝ))) ^ (n : ℝ) < ‖A‖ ^ (n : ℝ) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt_rpow hnR
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (ne_of_gt hnR),
        Real.rpow_one, Real.rpow_natCast] at hpow_lt
      exact hpow_lt
    · rintro ⟨n, hn_pos, hlt⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
      have hAnorm_pos : 0 < ‖A‖ := by
        by_contra h0
        have h0' : ‖A‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
        rw [h0', zero_pow (Nat.succ_ne_zero m)] at hlt
        exact not_lt_of_ge (norm_nonneg _) hlt
      have hle := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A m
      rw [hnorm1, ENNReal.coe_one, ENNReal.one_rpow, mul_one] at hle
      have htoReal : (spectralRadius ℂ A).toReal ≤ ‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
        have hne : ((‖A ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1))) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
        have h1 := ENNReal.toReal_mono hne hle
        rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal, coe_nnnorm] at h1
        simpa [Nat.cast_add, Nat.cast_one] using h1
      have hmR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hlt_rpow : ‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ)) < ‖A‖ := by
        have h2 := Real.rpow_lt_rpow (norm_nonneg _) hlt (one_div_pos.mpr hmR)
        rw [← Real.rpow_natCast ‖A‖ (m + 1), ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel (ne_of_gt hmR), Real.rpow_one] at h2
        exact h2
      linarith
  · rw [not_nontrivial_iff_subsingleton] at hH
    have : Subsingleton H := hH
    have hA0 : A = 0 := Subsingleton.elim A 0
    subst hA0
    simp only [norm_zero, zero_sub, Left.neg_pos_iff, not_lt.mpr ENNReal.toReal_nonneg, false_iff,
      not_exists, not_and, not_lt]
    intro x hx
    have h0 : (0 : ℝ) ^ x = 0 := zero_pow (Nat.ne_of_gt hx)
    rw [h0]
    exact norm_nonneg _
