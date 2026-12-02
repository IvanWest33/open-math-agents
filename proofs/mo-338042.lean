import OMAStatements.S_mo_338042

open Filter MeasureTheory OMA.S_mo_338042
open scoped Topology

namespace OMA.P_mo_338042

private lemma coeff_norm_deriv {u : ℝ → ℂ} (hper : Function.Periodic u (2 * Real.pi))
    (hu : ContDiff ℝ 1 u) {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * ‖coeff u (n : ℤ)‖ = ‖coeff (deriv u) (n : ℤ)‖ := by
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiff : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt u (deriv u x) x :=
    fun x _ => (hu.differentiable one_ne_zero x).hasDerivAt
  have hcont' : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hint : IntervalIntegrable (deriv u) volume 0 (2 * Real.pi) :=
    hcont'.intervalIntegrable _ _
  have hIBP := fourierCoeffOn_of_hasDerivAt h2π (Int.natCast_ne_zero.mpr hn) hdiff hint
  have hper0 : u (2 * Real.pi) - u 0 = 0 := by
    have := hper 0
    rw [zero_add] at this
    exact sub_eq_zero.mpr this
  rw [hper0, mul_zero, zero_sub] at hIBP
  have hcoeff : coeff u (n : ℤ) =
      1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        (-(2 * (Real.pi : ℂ)) * coeff (deriv u) (n : ℤ)) := by
    simpa [coeff] using hIBP
  have hnorm := congrArg norm hcoeff
  have hπ_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsimp :
      ‖(1 : ℂ) / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          (-(2 * (Real.pi : ℂ)) * coeff (deriv u) (n : ℤ))‖ =
        ‖coeff (deriv u) (n : ℤ)‖ / (n : ℝ) := by
    simp only [norm_mul, norm_div, norm_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hπ_pos, mul_one]
    field_simp
  rw [hsimp] at hnorm
  rw [hnorm, mul_div_cancel₀ _ (ne_of_gt hn_pos)]

private lemma coeff_norm_iteratedDeriv :
    ∀ (k : ℕ) (u : ℝ → ℂ), Function.Periodic u (2 * Real.pi) → ContDiff ℝ k u →
      ∀ n : ℕ, n ≠ 0 →
        (n : ℝ) ^ k * ‖coeff u (n : ℤ)‖ = ‖coeff (iteratedDeriv k u) (n : ℤ)‖
  | 0, u, _, _, n, _ => by
    simp [iteratedDeriv_zero]
  | k + 1, u, hper, hu, n, hn => by
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast Nat.succ_pos k)
    have hdu : ContDiff ℝ k (deriv u) := by
      have hcast : ContDiff ℝ ((k : WithTop ℕ∞) + 1) u := by simpa using hu
      exact (contDiff_succ_iff_deriv.mp hcast).2.2
    have hper' : Function.Periodic (deriv u) (2 * Real.pi) := by
      intro x
      have hshift : HasDerivAt (fun t : ℝ => t + 2 * Real.pi) 1 x := by
        simpa using (hasDerivAt_id x).add_const (2 * Real.pi)
      have h1 := (hu1.differentiable one_ne_zero (x + 2 * Real.pi)).hasDerivAt.scomp x hshift
      rw [one_smul] at h1
      have heq : (u ∘ fun t => t + 2 * Real.pi) = u := funext hper
      rw [heq] at h1
      exact h1.deriv.symm
    have ih := coeff_norm_iteratedDeriv k (deriv u) hper' hdu n hn
    rw [iteratedDeriv_succ', ← ih, ← coeff_norm_deriv hper hu1 hn, pow_succ, mul_assoc]

private lemma tendsto_coeff_zero_of_continuous {v : ℝ → ℂ} (hv : Continuous v) :
    Tendsto (fun n : ℕ => ‖coeff v (n : ℤ)‖) atTop (𝓝 0) := by
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hv.continuousOn
  have hL2 : MemLp v 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    refine MemLp.of_bound hv.aestronglyMeasurable C ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
      hC x (Set.Ioc_subset_Icc_self hx)
  have hsum : Summable (fun i : ℤ => ‖coeff v i‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn h2π hL2).summable
  have hsumN : Summable (fun n : ℕ => ‖coeff v (n : ℤ)‖ ^ 2) :=
    hsum.comp_injective Nat.cast_injective
  have hsq : Tendsto (fun n : ℕ => ‖coeff v (n : ℤ)‖ ^ 2) atTop (𝓝 0) :=
    hsumN.tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n => ?_
  simp [Real.sqrt_sq (norm_nonneg _)]

end OMA.P_mo_338042

open OMA.P_mo_338042 in
theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g _hf_per hg_per hf hg
  let u : ℝ → ℂ := fun x => (f (g x) : ℂ)
  have hu_per : Function.Periodic u (2 * Real.pi) := by
    intro x
    simp [u, hg_per x]
  have hu_cd : ContDiff ℝ k u :=
    Complex.ofRealCLM.contDiff.comp (hf.comp hg)
  have hv_cont : Continuous (iteratedDeriv k u) :=
    hu_cd.continuous_iteratedDeriv k le_rfl
  have htend := tendsto_coeff_zero_of_continuous hv_cont
  refine htend.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (coeff_norm_iteratedDeriv k u hu_per hu_cd n hn).symm
