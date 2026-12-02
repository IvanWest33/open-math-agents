import OMAStatements.S_mo_328722

open MeasureTheory Set OMA.S_mo_328722

namespace OMA.P_mo_328722

private lemma integral_exp_neg_Ioo {a b : ℝ} (hab : a < b) :
    ∫ y in Ioo a b, Real.exp (-y) = Real.exp (-a) - Real.exp (-b) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hab)]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x h1
    have h3 : HasDerivAt (fun y : ℝ => -Real.exp (-y)) (-(Real.exp (-x) * (-1))) x := h2.neg
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun y => Real.exp (-y)) volume a b :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_const_Ioo {a b c : ℝ} (hab : a < b) :
    ∫ _ in Ioo a b, c = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith)]

private lemma integrable_exp_neg_Ioo {a b : ℝ} :
    IntegrableOn (fun y => Real.exp (-y)) (Ioo a b) volume :=
  ((Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

end OMA.P_mo_328722

open OMA.P_mo_328722 in
theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab hp
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
  have hexp_pos : 0 < Real.exp (-a) - Real.exp (-b) := by
    have : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  constructor
  · rintro ⟨f, hf_lp, hfeq⟩ hlam
    have hf_int : Integrable f (volume.restrict (Ioo a b)) := hf_lp.integrable hp
    have hexp_f_int : Integrable (fun y => Real.exp (-y) * f y) (volume.restrict (Ioo a b)) := by
      refine hf_int.bdd_mul (c := Real.exp (-a))
        (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [hy.1])
    let C : ℝ := ∫ y in Ioo a b, Real.exp (-y) * f y
    have hfactor : ∀ x : ℝ,
        (∫ y in Ioo a b, Real.exp (x - y) * f y) = Real.exp x * C := by
      intro x
      have hcongr : (fun y => Real.exp (x - y) * f y) =
          (fun y => Real.exp x * (Real.exp (-y) * f y)) := by
        funext y
        rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      rw [hcongr, integral_const_mul]
    have hae_mul : (fun x => Real.exp (-x) * f x) =ᵐ[volume.restrict (Ioo a b)]
        (fun x => Real.exp (-x) + lam * C) := by
      filter_upwards [hfeq] with x hx
      rw [hfactor x] at hx
      have hfx : f x = 1 + lam * (Real.exp x * C) := by linarith
      rw [hfx, mul_add, mul_one]
      have hcancel : Real.exp (-x) * (lam * (Real.exp x * C)) = lam * C := by
        have h1 : Real.exp (-x) * Real.exp x = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc Real.exp (-x) * (lam * (Real.exp x * C))
            = lam * C * (Real.exp (-x) * Real.exp x) := by ring
          _ = lam * C * 1 := by rw [h1]
          _ = lam * C := mul_one _
      rw [hcancel]
    have hC_eq : C = (Real.exp (-a) - Real.exp (-b)) + (b - a) * (lam * C) := by
      calc C = ∫ x in Ioo a b, Real.exp (-x) * f x := rfl
        _ = ∫ x in Ioo a b, (Real.exp (-x) + lam * C) := integral_congr_ae hae_mul
        _ = (∫ x in Ioo a b, Real.exp (-x)) + ∫ _ in Ioo a b, lam * C :=
          integral_add integrable_exp_neg_Ioo (integrable_const _)
        _ = (Real.exp (-a) - Real.exp (-b)) + (b - a) * (lam * C) := by
          rw [integral_exp_neg_Ioo hab, integral_const_Ioo hab]
    rw [hlam] at hC_eq
    have hcancel_ba : (b - a) * (1 / (b - a) * C) = C := by
      field_simp [hba_ne]
    rw [hcancel_ba] at hC_eq
    linarith
  · intro hlam
    have hdenom : 1 - lam * (b - a) ≠ 0 := by
      intro h0
      apply hlam
      field_simp [hba_ne]
      linarith
    let C : ℝ := (Real.exp (-a) - Real.exp (-b)) / (1 - lam * (b - a))
    let f : ℝ → ℝ := fun x => 1 + lam * C * Real.exp x
    have hf_cont : Continuous f :=
      continuous_const.add (continuous_const.mul Real.continuous_exp)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
    have hf_lp : MemLp f p (volume.restrict (Ioo a b)) := by
      refine MemLp.of_bound hf_cont.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hM x (Ioo_subset_Icc_self hx)
    refine ⟨f, hf_lp, Filter.Eventually.of_forall fun x => ?_⟩
    have hcongr : (fun y => Real.exp (x - y) * f y) =
        (fun y => Real.exp x * (Real.exp (-y) + lam * C)) := by
      funext y
      simp only [f]
      have h1 : Real.exp (-y) * Real.exp y = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [sub_eq_add_neg, Real.exp_add]
      calc Real.exp x * Real.exp (-y) * (1 + lam * C * Real.exp y)
          = Real.exp x * (Real.exp (-y) + lam * C * (Real.exp (-y) * Real.exp y)) := by ring
        _ = Real.exp x * (Real.exp (-y) + lam * C) := by rw [h1, mul_one]
    have hint_eq : (∫ y in Ioo a b, Real.exp (x - y) * f y) = Real.exp x * C := by
      rw [hcongr, integral_const_mul,
        integral_add integrable_exp_neg_Ioo (integrable_const _),
        integral_exp_neg_Ioo hab, integral_const_Ioo hab]
      congr 1
      have hmul : C * (1 - lam * (b - a)) = Real.exp (-a) - Real.exp (-b) :=
        div_mul_cancel₀ _ hdenom
      linarith
    rw [hint_eq]
    simp only [f]
    ring
