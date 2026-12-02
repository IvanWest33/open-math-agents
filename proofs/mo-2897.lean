import OMAStatements.S_mo_2897

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  let r : ℝ := Real.sqrt 3
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_lt2 : r < 2 := by nlinarith
  let x : ℝ := Real.sqrt ((1 + r / 3) / 2)
  let y : ℝ := Real.sqrt ((1 - r / 3) / 4)
  have hx2 : x ^ 2 = (1 + r / 3) / 2 := Real.sq_sqrt (by nlinarith)
  have hy2 : y ^ 2 = (1 - r / 3) / 4 := Real.sq_sqrt (by nlinarith)
  refine ⟨(x : ℂ), ⟨y, y⟩, ?_, ?_, ?_, ?_⟩
  · simp [Complex.normSq_apply]
    nlinarith
  · simp [Complex.normSq_apply]
    have hxy : (x * y) ^ 2 = 1 / 12 := by
      calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
        _ = (1 + r / 3) / 2 * ((1 - r / 3) / 4) := by rw [hx2, hy2]
        _ = (1 - r ^ 2 / 9) / 8 := by ring
        _ = 1 / 12 := by rw [hr2]; norm_num
    nlinarith
  · simp [Complex.normSq_apply]
    have hdiff : x ^ 2 - (y * y + y * y) = r / 3 := by nlinarith
    have : (x * x - (y * y + y * y)) ^ 2 = (r / 3) ^ 2 := by nlinarith
    nlinarith
  · simp [Complex.normSq_apply]
    have hxy : (x * y) ^ 2 = 1 / 12 := by
      calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
        _ = (1 + r / 3) / 2 * ((1 - r / 3) / 4) := by rw [hx2, hy2]
        _ = (1 - r ^ 2 / 9) / 8 := by ring
        _ = 1 / 12 := by rw [hr2]; norm_num
    nlinarith
