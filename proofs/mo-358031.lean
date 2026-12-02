import OMAStatements.S_mo_358031

open OMA.S_mo_358031
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358031.main) := by
  intro hmain
  let φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x => -x
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.neg
  have hinv : Function.LeftInverse φ φ := fun x => neg_neg x
  have h0 : φ 0 = 0 := neg_zero
  let x₀ : Fin 1 → ℝ := fun _ => 1
  obtain ⟨f, _, ⟨n, a, b, _, hf_eq⟩, happrox⟩ :=
    hmain 1 φ φ hφ hφ hinv hinv h0 {x₀} isCompact_singleton 0 1 zero_lt_one
  have hlt := happrox x₀ rfl 0 le_rfl
  let M : Matrix (Fin 1) (Fin 1) ℝ := ∑ i, b i x₀ • a i
  have hM_eq : M = algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (M 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Algebra.algebraMap_eq_smul_one]
  have hexp_eval : (NormedSpace.exp M) 0 0 = Real.exp (M 0 0) := by
    have hexp_eq : NormedSpace.exp M = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • M ^ k :=
      congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix (Fin 1) (Fin 1) ℝ)) M
    have hsumR : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (M 0 0) ^ k) (Real.exp (M 0 0)) := by
      rw [Real.exp_eq_exp_ℝ]
      have hR : NormedSpace.exp (M 0 0) = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (M 0 0) ^ k :=
        congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ)) (M 0 0)
      rw [hR]
      exact (NormedSpace.expSeries_summable' (M 0 0)).hasSum
    have hcont : Continuous (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ)) := by
      have heq : (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) : ℝ → Matrix (Fin 1) (Fin 1) ℝ) =
          fun r : ℝ => r • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        funext r
        exact Algebra.algebraMap_eq_smul_one r
      rw [heq]
      exact continuous_id.smul continuous_const
    have hsumM : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • M ^ k)
        (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (Real.exp (M 0 0))) := by
      have hmap := hsumR.map (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ)) hcont
      refine hmap.congr_fun fun k => ?_
      change (k.factorial : ℝ)⁻¹ • M ^ k =
        (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ)) ((k.factorial : ℝ)⁻¹ • (M 0 0) ^ k)
      rw [smul_eq_mul, map_mul, map_pow, ← hM_eq, Algebra.smul_def]
    rw [hexp_eq, hsumM.tsum_eq]
    simp [Algebra.algebraMap_eq_smul_one]
  have hfx0 : f x₀ 0 = Real.exp (M 0 0) := by
    have := congrFun (hf_eq x₀) 0
    simpa [M, Matrix.mulVec, dotProduct, x₀, hexp_eval] using this
  have hbound : ‖f x₀ - φ x₀‖ ≤ ‖iteratedFDeriv ℝ 0 f x₀ - iteratedFDeriv ℝ 0 φ x₀‖ := by
    have hle := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 0 f x₀ - iteratedFDeriv ℝ 0 φ x₀) Fin.elim0
    simpa [iteratedFDeriv_zero_apply] using hle
  have hcoord : ‖(f x₀ - φ x₀) 0‖ ≤ ‖f x₀ - φ x₀‖ := norm_le_pi_norm (f x₀ - φ x₀) 0
  have hval : ‖(f x₀ - φ x₀) 0‖ = Real.exp (M 0 0) + 1 := by
    have hsub : (f x₀ - φ x₀) 0 = Real.exp (M 0 0) + 1 := by
      simp [φ, x₀, hfx0, sub_neg_eq_add]
    rw [hsub, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hexp_pos : 0 < Real.exp (M 0 0) := Real.exp_pos _
  linarith
