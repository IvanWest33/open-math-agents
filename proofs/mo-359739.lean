import OMAStatements.S_mo_359739

theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero =>
    simp [OMA.S_mo_359739.u]
  | succ k ih =>
    have hge1 : 1 ≤ OMA.S_mo_359739.u k := by
      have hk : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
      linarith
    have hexp : 1 + OMA.S_mo_359739.u k + (OMA.S_mo_359739.u k) ^ 2 / 2 ≤
        Real.exp (OMA.S_mo_359739.u k) := by
      have h0 : 0 ≤ OMA.S_mo_359739.u k := by linarith
      have hsum := Real.sum_le_exp_of_nonneg h0 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    simp only [OMA.S_mo_359739.u, Nat.cast_add, Nat.cast_one]
    nlinarith
