import OMAStatements.S_mo_201564

theorem OMA.solution : type_of% @OMA.S_mo_201564.main := by
  intro x hx M
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (x - 1) ≤ x ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 : 0 ≤ (k : ℝ) * (x - 1) ^ 2 := by positivity
      simp only [pow_succ, Nat.cast_add, Nat.cast_one]
      nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 - M) / (x - 1))
  refine ⟨k + 1, Nat.succ_ne_zero k, ?_⟩
  have hpos : 0 < x - 1 := by linarith
  have hk1 : 1 - M < (k : ℝ) * (x - 1) := (div_lt_iff₀ hpos).mp hk
  have hb := hbern (k + 1)
  simp only [pow_zero, Nat.cast_add, Nat.cast_one] at hb ⊢
  nlinarith
