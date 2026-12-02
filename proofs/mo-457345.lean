import OMAStatements.S_mo_457345

open Set OMA.S_mo_457345
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457345.main) := by
  rintro ⟨C, hC⟩
  have hreg : RegularFlow (fun p : ℝ × ℝ => p.2) := by
    refine ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => 0, contDiff_const, fun t x => hasDerivAt_const t x⟩
  have hlip : LipschitzOnWith (0 : ℝ≥0) (fun p : ℝ × ℝ => p.2) (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := by
    intro p hp q hq
    have hp2 : p.2 = 0 := hp.2
    have hq2 : q.2 = 0 := hq.2
    simp [hp2, hq2]
  obtain ⟨G, _, hsemi, hGlip⟩ :=
    hC ℝ 1 ({0} : Set ℝ) 0 (fun p : ℝ × ℝ => p.2) zero_lt_one hreg hlip
  rw [mul_zero] at hGlip
  have h01 : G (0, 0) = G (0, 1) := by
    have hle := hGlip (x := (0, 0)) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
                      (y := (0, 1)) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
    simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] at hle
    exact hle
  have hinj := (hsemi.1 0 ⟨le_rfl, zero_le_one⟩).1
  exact zero_ne_one (hinj h01)
