import OMAStatements.S_mo_462876

open OMA.S_mo_462876 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · rw [Matrix.charpoly_fin_two]
    simp only [A, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.head_fin_const]
    norm_num
    ring
