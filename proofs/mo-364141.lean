import OMAStatements.S_mo_364141

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C hC
  have hinner : ∀ ρ : ℝ, (∫ r : ℝ in (0 : ℝ)..ρ, r) = ρ ^ 2 / 2 := by
    intro ρ
    simp [integral_id]
  have h1 : (∫ r : ℝ in (0 : ℝ)..(1 : ℝ), r) = 1 / 2 := by
    rw [hinner 1]; norm_num
  have h2 : (∫ ρ : ℝ in (0 : ℝ)..(1 : ℝ), (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) =
      ∫ ρ : ℝ in (0 : ℝ)..(1 : ℝ), ρ ^ 3 / 4 := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ρ hρ => ?_)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hρ
    have hρne : ρ ≠ 0 := ne_of_gt hρ.1
    rw [hinner ρ]
    field_simp [hρne]
    ring
  have h3 : (∫ ρ : ℝ in (0 : ℝ)..(1 : ℝ), ρ ^ 3 / 4) = 1 / 16 := by
    rw [intervalIntegral.integral_div, integral_pow]
    norm_num
  rw [h2, h3, h1] at hC
  linarith
