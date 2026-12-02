import OMAStatements.S_mo_301063

theorem OMA.solution : type_of% @OMA.S_mo_301063.main := by
  intro n A
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.add_re,
    Complex.star_def, Complex.conj_re]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have him : ((1 / 2 : ℂ)).im = 0 := by norm_num
  rw [hre, him]
  ring
