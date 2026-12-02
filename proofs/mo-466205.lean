import OMAStatements.S_mo_466205

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := by
  refine ⟨Set.range ((↑) : ℤ → ℝ), ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h => hne (by exact_mod_cast h)
    have hge : (1 : ℤ) ≤ |m - n| := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have : ((1 : ℤ) : ℝ) ≤ (|m - n| : ℤ) := by exact_mod_cast hge
    simpa [Int.cast_abs, Int.cast_sub] using this
  · intro x
    refine ⟨(round x : ℝ), ⟨round x, rfl⟩, ?_⟩
    exact abs_sub_round x
