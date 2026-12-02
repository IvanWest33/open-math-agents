import OMAStatements.S_mo_199245

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    have hfac : (y - 2) * (y + 1) ^ 2 = 0 := by
      linear_combination (y * h1 + h2)
    rcases mul_eq_zero.mp hfac with hy2 | hy1
    · left
      have hy : y = 2 := sub_eq_zero.mp hy2
      subst hy
      exact ⟨by linear_combination -h1, rfl⟩
    · right
      have hy : y = -1 := by
        have := sq_eq_zero_iff.mp hy1
        linear_combination this
      subst hy
      exact ⟨by linear_combination -h1, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> norm_num
