import OMAStatements.S_mo_149397

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t ht
  by_contra h
  push_neg at h
  have hsum : ∑ i : Fin n, X i < ∑ _i : Fin n, t := by
    refine Finset.sum_lt_sum_of_nonempty ?_ fun i _ => h i
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have := (le_div_iff₀ hn').mp ht
  linarith
