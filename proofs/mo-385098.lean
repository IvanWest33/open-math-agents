import OMAStatements.S_mo_385098

theorem OMA.solution : type_of% @OMA.S_mo_385098.main := by
  constructor
  · intro z hz
    have hne : 1 + z ≠ 0 := by
      intro h0
      have : z = -1 := by linear_combination h0
      rw [this, norm_neg, norm_one] at hz
      linarith
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  · intro ε hε
    let t : ℝ := min (1 / 2) (Real.sqrt ε / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    have ht_lt : t < Real.sqrt ε := by
      have h1 : t ≤ Real.sqrt ε / 2 := min_le_right _ _
      have h2 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
      linarith
    refine ⟨((t - 1 : ℝ) : ℂ), ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    · have h1z : (1 : ℂ) + ((t - 1 : ℝ) : ℂ) = (t : ℂ) := by push_cast; ring
      rw [h1z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε)
      nlinarith
