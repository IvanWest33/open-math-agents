import OMAStatements.S_mo_173195

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have hsimp : (fun n : ℕ => (1 : ℝ) ^ (n * (n + 1) / 2) *
      (∏ i ∈ Finset.range n, (1 + (1 : ℝ) ^ (i + 1))) * u ^ n) =
      fun n : ℕ => (2 * u) ^ n := by
    ext n
    simp only [one_pow, one_mul, Finset.prod_const, Finset.card_range]
    norm_num
    rw [mul_pow]
  rw [hsimp]
  exact hasSum_geometric_of_norm_lt_one hu
