import OMAStatements.S_mo_208743

theorem OMA.solution : type_of% @OMA.S_mo_208743.main := by
  have h := integral_gaussian_Ioi (1 : ℝ)
  simpa using h
