import OMAStatements.S_mo_314348

open MeasureTheory OMA.S_mo_314348
open scoped ENNReal

namespace OMA.P_mo_314348

private abbrev E : Type := ℝ × ℝ

private def D : Set E := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private def p00 : E := (0, 0)
private def p11 : E := (1, 1)
private def p10 : E := (1, 0)
private def p01 : E := (0, 1)

private noncomputable abbrev m1 : Measure E := Measure.dirac p00 + Measure.dirac p11
private noncomputable abbrev m2 : Measure E := Measure.dirac p10 + Measure.dirac p01

private lemma isCompact_D : IsCompact D := isCompact_Icc.prod isCompact_Icc

private lemma convex_D : Convex ℝ D := (convex_Icc 0 1).prod (convex_Icc 0 1)

private lemma p00_mem_D : p00 ∈ D := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
private lemma p11_mem_D : p11 ∈ D := ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
private lemma p10_mem_D : p10 ∈ D := ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
private lemma p01_mem_D : p01 ∈ D := ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩

private lemma integral_two_dirac (a b : E) (f : E → ℝ) :
    ∫ x, f x ∂(Measure.dirac a + Measure.dirac b) = f a + f b := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]

private lemma integral_weighted_two_dirac (ca cb : ℝ≥0∞) (hca : ca ≠ ⊤) (hcb : cb ≠ ⊤)
    (a b : E) (f : E → ℝ) :
    ∫ x, f x ∂(ca • Measure.dirac a + cb • Measure.dirac b) =
      ca.toReal * f a + cb.toReal * f b := by
  have ha : Integrable f (ca • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure hca
  have hb : Integrable f (cb • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure hcb
  rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

private lemma measure_eq_two_dirac {lam : Measure E} {a b : E} (hab : a ≠ b)
    (hsupp : lam ({a, b}ᶜ) = 0) :
    lam = lam {a} • Measure.dirac a + lam {b} • Measure.dirac b := by
  ext s hs
  have ha_m : MeasurableSet ({a} : Set E) := measurableSet_singleton a
  have hb_m : MeasurableSet ({b} : Set E) := measurableSet_singleton b
  have hab_m : MeasurableSet ({a, b} : Set E) := ha_m.union hb_m
  have h1 : lam s = lam (s ∩ {a, b}) + lam (s ∩ {a, b}ᶜ) := by
    rw [← measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right)
      (hs.inter hab_m.compl), ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
  have hzero : lam (s ∩ {a, b}ᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right hsupp
  rw [h1, hzero, add_zero]
  have hsplit : s ∩ {a, b} = (s ∩ {a}) ∪ (s ∩ {b}) := by
    ext x
    simp [and_or_left]
  have hdisj : Disjoint (s ∩ {a}) (s ∩ {b}) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, rfl⟩ ⟨_, hxb⟩
    exact hab hxb
  rw [hsplit, measure_union hdisj (hs.inter hb_m)]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hterm : ∀ c : E, lam (s ∩ {c}) = lam {c} * Set.indicator s 1 c := by
    intro c
    by_cases hc : c ∈ s
    · have : s ∩ {c} = {c} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_right_iff_imp]
        rintro rfl
        exact hc
      rw [this, Set.indicator_of_mem hc, Pi.one_apply, mul_one]
    · have : s ∩ {c} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro hx rfl
        exact hc hx
      rw [this, measure_empty, Set.indicator_of_notMem hc, mul_zero]
  rw [hterm a, hterm b]

private lemma maximal_two_points {a b : E} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (ha1 : a.1 ≠ b.1) (g : E → ℝ) (hg_cont : Continuous g) (hg_conv : ConvexOn ℝ D g)
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x ∈ D, g x ≤ 1)
    (hg_eq1 : ∀ x ∈ D, g x = 1 → x = a ∨ x = b)
    (hga : g a = 1) (hgb : g b = 1) :
    Maximal D (Measure.dirac a + Measure.dirac b) := by
  let m : Measure E := Measure.dirac a + Measure.dirac b
  refine ⟨?_, ?_⟩
  · rw [ae_add_measure_iff]
    exact ⟨(ae_dirac_iff isCompact_D.isClosed.measurableSet).mpr ha,
      (ae_dirac_iff isCompact_D.isClosed.measurableSet).mpr hb⟩
  · intro lam _ hD hle
    have h1_le : (2 : ℝ) ≤ lam.real Set.univ := by
      have h := hle (fun _ => (1 : ℝ)) continuousOn_const (convexOn_const 1 convex_D)
      rw [integral_two_dirac, integral_const, smul_eq_mul, mul_one] at h
      linarith
    have h1_ge : lam.real Set.univ ≤ (2 : ℝ) := by
      have h := hle (fun _ => (-1 : ℝ)) continuousOn_const (convexOn_const (-1) convex_D)
      rw [integral_two_dirac, integral_const, smul_eq_mul] at h
      linarith
    have huniv_real : lam.real Set.univ = 2 := le_antisymm h1_ge h1_le
    have hg_int : Integrable g lam := by
      refine Integrable.of_bound hg_cont.aestronglyMeasurable 1 ?_
      filter_upwards [hD] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]
      exact hg_le x hx
    have hsub_int : Integrable (fun x => 1 - g x) lam :=
      (integrable_const (1 : ℝ)).sub hg_int
    have hsub_nonneg : 0 ≤ᵐ[lam] (fun x => 1 - g x) := by
      filter_upwards [hD] with x hx
      change (0 : ℝ) ≤ 1 - g x
      linarith [hg_le x hx]
    have hg_ge2 : (2 : ℝ) ≤ ∫ x, g x ∂lam := by
      have h := hle g hg_cont.continuousOn hg_conv
      rw [integral_two_dirac, hga, hgb] at h
      linarith
    have hsub_zero : ∫ x, (1 - g x) ∂lam = 0 := by
      have hge0 : 0 ≤ ∫ x, (1 - g x) ∂lam := integral_nonneg_of_ae hsub_nonneg
      have hcalc : ∫ x, (1 - g x) ∂lam = lam.real Set.univ - ∫ x, g x ∂lam := by
        rw [integral_sub (integrable_const (1 : ℝ)) hg_int, integral_const, smul_eq_mul, mul_one]
      linarith
    have hsub_ae : (fun x => 1 - g x) =ᵐ[lam] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hsub_nonneg hsub_int).mp hsub_zero
    have hae_ab : ∀ᵐ x ∂lam, x ∈ ({a, b} : Set E) := by
      filter_upwards [hD, hsub_ae] with x hxD hx0
      have hgx : g x = 1 := by
        have : 1 - g x = 0 := hx0
        linarith
      exact hg_eq1 x hxD hgx
    have hsupp : lam ({a, b}ᶜ) = 0 := by
      have hset : ({a, b}ᶜ : Set E) = {x | ¬ (x = a ∨ x = b)} := by
        ext x
        simp
      rw [hset]
      simpa [ae_iff] using hae_ab
    have hlam_eq : lam = lam {a} • Measure.dirac a + lam {b} • Measure.dirac b :=
      measure_eq_two_dirac hab hsupp
    have hca_ne : lam {a} ≠ ⊤ := measure_ne_top lam {a}
    have hcb_ne : lam {b} ≠ ⊤ := measure_ne_top lam {b}
    have hsum_mass : (lam {a}).toReal + (lam {b}).toReal = 2 := by
      have huniv_eq : lam Set.univ = lam {a} + lam {b} := by
        conv_lhs => rw [hlam_eq]
        simp
      have hreal : lam.real Set.univ = (lam {a}).toReal + (lam {b}).toReal := by
        simp only [Measure.real, huniv_eq, ENNReal.toReal_add hca_ne hcb_ne]
      linarith
    have hconv_fst : ConvexOn ℝ D (fun x : E => x.1) := by
      refine ⟨convex_D, ?_⟩
      intro x _ y _ s t _ _ _
      simp [smul_eq_mul]
    have hconv_neg_fst : ConvexOn ℝ D (fun x : E => -x.1) := by
      refine ⟨convex_D, ?_⟩
      intro x _ y _ s t _ _ _
      simp [smul_eq_mul]
    have hfst_le : a.1 + b.1 ≤ (lam {a}).toReal * a.1 + (lam {b}).toReal * b.1 := by
      have h := hle (fun x : E => x.1) continuous_fst.continuousOn hconv_fst
      rw [integral_two_dirac] at h
      conv_rhs at h => rw [hlam_eq]
      rw [integral_weighted_two_dirac _ _ hca_ne hcb_ne] at h
      exact h
    have hfst_ge : (lam {a}).toReal * a.1 + (lam {b}).toReal * b.1 ≤ a.1 + b.1 := by
      have h := hle (fun x : E => -x.1) continuous_fst.neg.continuousOn hconv_neg_fst
      rw [integral_two_dirac] at h
      conv_rhs at h => rw [hlam_eq]
      rw [integral_weighted_two_dirac _ _ hca_ne hcb_ne] at h
      linarith
    have hfst_eq : (lam {a}).toReal * a.1 + (lam {b}).toReal * b.1 = a.1 + b.1 :=
      le_antisymm hfst_ge hfst_le
    have hca_real : (lam {a}).toReal = 1 := by
      have hprod : ((lam {a}).toReal - 1) * (a.1 - b.1) = 0 := by
        have hcb_sub : (lam {b}).toReal = 2 - (lam {a}).toReal := by linarith
        rw [hcb_sub] at hfst_eq
        linarith
      rcases mul_eq_zero.mp hprod with h0 | h0
      · linarith
      · exact False.elim (ha1 (sub_eq_zero.mp h0))
    have hcb_real : (lam {b}).toReal = 1 := by linarith
    have hca_one : lam {a} = 1 := by
      rw [← ENNReal.ofReal_toReal hca_ne, hca_real, ENNReal.ofReal_one]
    have hcb_one : lam {b} = 1 := by
      rw [← ENNReal.ofReal_toReal hcb_ne, hcb_real, ENNReal.ofReal_one]
    rw [hlam_eq, hca_one, hcb_one, one_smul, one_smul]

private lemma maximal_m1 : Maximal D m1 := by
  refine maximal_two_points p00_mem_D p11_mem_D
    (by simp [p00, p11]) (by norm_num [p00, p11])
    (fun x : E => |x.1 + x.2 - 1|)
    ((continuous_fst.add continuous_snd).sub continuous_const).abs
    ?_ (fun x => abs_nonneg _) ?_ ?_ (by norm_num [p00]) (by norm_num [p11])
  · refine ⟨convex_D, ?_⟩
    intro x _ y _ s t hs ht hst
    dsimp only
    have hlin : (s • x + t • y).1 + (s • x + t • y).2 - 1 =
        s * (x.1 + x.2 - 1) + t * (y.1 + y.2 - 1) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith
    rw [hlin]
    calc |s * (x.1 + x.2 - 1) + t * (y.1 + y.2 - 1)|
        ≤ |s * (x.1 + x.2 - 1)| + |t * (y.1 + y.2 - 1)| := abs_add_le _ _
      _ = s * |x.1 + x.2 - 1| + t * |y.1 + y.2 - 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ = s • |x.1 + x.2 - 1| + t • |y.1 + y.2 - 1| := rfl
  · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rw [abs_le]
    constructor <;> linarith
  · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ h1
    rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
    · right
      have hx : x = 1 := by linarith
      have hy : y = 1 := by linarith
      simp [p11, hx, hy]
    · left
      have hx : x = 0 := by linarith
      have hy : y = 0 := by linarith
      simp [p00, hx, hy]

private lemma maximal_m2 : Maximal D m2 := by
  refine maximal_two_points p10_mem_D p01_mem_D
    (by simp [p10, p01]) (by norm_num [p10, p01])
    (fun x : E => |x.1 - x.2|)
    (continuous_fst.sub continuous_snd).abs
    ?_ (fun x => abs_nonneg _) ?_ ?_ (by norm_num [p10]) (by norm_num [p01])
  · refine ⟨convex_D, ?_⟩
    intro x _ y _ s t hs ht _
    dsimp only
    have hlin : (s • x + t • y).1 - (s • x + t • y).2 =
        s * (x.1 - x.2) + t * (y.1 - y.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hlin]
    calc |s * (x.1 - x.2) + t * (y.1 - y.2)|
        ≤ |s * (x.1 - x.2)| + |t * (y.1 - y.2)| := abs_add_le _ _
      _ = s * |x.1 - x.2| + t * |y.1 - y.2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ = s • |x.1 - x.2| + t • |y.1 - y.2| := rfl
  · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rw [abs_le]
    constructor <;> linarith
  · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ h1
    rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
    · left
      have hx : x = 1 := by linarith
      have hy : y = 0 := by linarith
      simp [p10, hx, hy]
    · right
      have hx : x = 0 := by linarith
      have hy : y = 1 := by linarith
      simp [p01, hx, hy]

end OMA.P_mo_314348

open OMA.P_mo_314348 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314348.main) := by
  intro hmain
  let j1 : JordanDecomposition E :=
    { posPart := m1
      negPart := 0
      posPart_finite := inferInstance
      negPart_finite := inferInstance
      mutuallySingular := Measure.MutuallySingular.zero_right }
  let j2 : JordanDecomposition E :=
    { posPart := m2
      negPart := 0
      posPart_finite := inferInstance
      negPart_finite := inferInstance
      mutuallySingular := Measure.MutuallySingular.zero_right }
  let μ : SignedMeasure E := j1.toSignedMeasure
  let ν : SignedMeasure E := j2.toSignedMeasure
  have hj1 : μ.toJordanDecomposition = j1 := j1.toJordanDecomposition_toSignedMeasure
  have hj2 : ν.toJordanDecomposition = j2 := j2.toJordanDecomposition_toSignedMeasure
  have hB1 : Boundary D μ := by
    unfold Boundary
    rw [hj1]
    simpa [j1] using maximal_m1
  have hB2 : Boundary D ν := by
    unfold Boundary
    rw [hj2]
    simpa [j2] using maximal_m2
  have hAff : ∀ f : E → ℝ, ContinuousOn f D → AffineOn D f →
      Evaluation μ f = Evaluation ν f := by
    intro f _ hf
    unfold Evaluation
    rw [hj1, hj2]
    simp only [j1, j2, integral_zero_measure, sub_zero, m1, m2, integral_two_dirac]
    have hmid1 := hf p00 p00_mem_D p11 p11_mem_D (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    have hmid2 := hf p10 p10_mem_D p01 p01_mem_D (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    have hpt : (1 / 2 : ℝ) • p00 + (1 / 2 : ℝ) • p11 =
        (1 / 2 : ℝ) • p10 + (1 / 2 : ℝ) • p01 := by
      ext <;> norm_num [p00, p11, p10, p01]
    rw [hpt] at hmid1
    linarith
  have heq : μ = ν := hmain E D isCompact_D convex_D μ ν hB1 hB2 hAff
  have hm_eq : m1 = m2 := by
    have hjeq : j1 = j2 := by
      rw [← hj1, ← hj2, heq]
    exact congrArg JordanDecomposition.posPart hjeq
  have hval := congrArg (fun m : Measure E => m {p00}) hm_eq
  simp only [m1, m2, Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton p00)] at hval
  have h1 : Set.indicator {p00} (1 : E → ℝ≥0∞) p00 = 1 := by simp
  have h2 : Set.indicator {p00} (1 : E → ℝ≥0∞) p11 = 0 := by
    apply Set.indicator_of_notMem
    simp [p00, p11]
  have h3 : Set.indicator {p00} (1 : E → ℝ≥0∞) p10 = 0 := by
    apply Set.indicator_of_notMem
    simp [p00, p10]
  have h4 : Set.indicator {p00} (1 : E → ℝ≥0∞) p01 = 0 := by
    apply Set.indicator_of_notMem
    simp [p00, p01]
  rw [h1, h2, h3, h4, add_zero, add_zero] at hval
  exact one_ne_zero hval
