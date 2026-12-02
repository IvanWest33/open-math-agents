import OMAStatements.S_mo_107981

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hdisc
  dsimp only
  have hqs_ne : q * s ≠ 0 := ne_of_gt hqs
  have hq : q ≠ 0 := left_ne_zero_of_mul hqs_ne
  have hs : s ≠ 0 := right_ne_zero_of_mul hqs_ne
  have hsq : Real.sqrt (1 - 4 * p * q * s ^ 2) ^ 2 = 1 - 4 * p * q * s ^ 2 :=
    Real.sq_sqrt hdisc
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hq, hs]
    nlinarith [hsq]
  · field_simp [hq, hs]
    nlinarith [hsq]
  · have hd : 0 ≤ Real.sqrt (1 - 4 * p * q * s ^ 2) := Real.sqrt_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
