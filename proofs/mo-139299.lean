import OMAStatements.S_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨Real.sqrt (1 / 2), ?_, ?_⟩
  · have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    linarith
  · intro x y hxy
    have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hle : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    nlinarith [hsq, hle, hxy]
