import OMAStatements.S_mo_58182

theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M hc
  have hcongr : ∑ k ∈ Finset.Ico N (N + M + 1), Complex.exp ((k : ℂ) * c) =
      ∑ k ∈ Finset.Ico N (N + M + 1), (Complex.exp c) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_nat_mul]
  rw [hcongr]
  exact geom_sum_Ico hc (by omega)
