import OMAStatements.S_mo_34968

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  constructor
  · intro E _ _ x y hxy
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ x y
      nlinarith
    have hnonneg : 0 ≤ ‖x + y‖ ^ 2 := sq_nonneg _
    have hsq : ‖x - y‖ ^ 2 ≤ 4 := by linarith
    have hnorm : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith
  · refine ⟨1, -1, ?_, ?_⟩
    · norm_num
    · norm_num
