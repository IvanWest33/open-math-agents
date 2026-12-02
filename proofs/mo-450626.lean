import OMAStatements.S_mo_450626
import Mathlib

/-!
# Proof of OMA.S_mo_450626

We prove that for i.i.d. `Exp(1)` random variables `X : ℕ → Ω → ℝ` and any `s ≥ 0`,
`score X s n ω n` converges almost surely to `y(1) = log(1 + e * (e^s - 1)) - s`,
where `y(t) = log(1 + e^t * (e^s - 1)) - s` is the unique solution of the ODE
`y'(t) = 1 - exp(-(s + y(t)))`, `y(0) = 0`.

Strategy:
1. For each rational `q ≥ 0`, apply Mathlib's `ProbabilityTheory.strong_law_ae_real` to the
   i.i.d. indicator variables `1_{X_k ≤ q}` to get a single full-measure event on which
   `(∑ i ∈ range m, 1_{X_i ≤ q}) / m → 1 - exp(-q)` simultaneously for all `q : ℚ`, `q ≥ 0`.
2. On this full-measure event, fix any `M ≥ 1` and divide `[0, n)` into `M` blocks
   `[j * n / M, (j + 1) * n / M)`. By monotonicity of `score` and the block empirical-CDF
   convergence, we sandwich `score X s n ω (j * n / M)` (eventually in `n`) between two
   deterministic Euler sequences `l_j ≤ score ≤ u_j`.
3. By induction on `j = 0, ..., M` and the 1-Lipschitzness of `x ↦ 1 - exp(-(s + x))` on `[0, ∞)`,
   both `u_j - y(j/M)` and `y(j/M) - l_j` are bounded by `(5 / M) * ((1 + 1/M)^j - 1)`.
   At `j = M`, `(1 + 1/M)^M ≤ exp(1)`, giving `|score X s n ω n - y(1)| ≤ 5 * exp(1) / M`
   eventually for every `M ≥ 1`, hence `score X s n ω n → y(1)`.
-/

namespace OMA.P_mo_450626

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology

private noncomputable def ind (X : ℕ → Ω → ℝ) (q : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if X k ω ≤ q then 1 else 0

private lemma measurable_ind {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hMeas : ∀ k, Measurable (X k)) (q : ℝ) (k : ℕ) :
    Measurable (ind X q k) := by
  unfold ind
  exact Measurable.ite (measurableSet_le (hMeas k) measurable_const)
    measurable_const measurable_const

private lemma integral_ind {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hMeas : ∀ k, Measurable (X k))
    (hTail : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → (μ {ω | x < X k ω}).toReal = Real.exp (-x))
    (q : ℝ) (hq : 0 ≤ q) :
    ∫ ω, ind X q 0 ω ∂μ = 1 - Real.exp (-q) := by
  have hs : MeasurableSet {ω | X 0 ω ≤ q} := measurableSet_le (hMeas 0) measurable_const
  have hind_eq : ind X q 0 = Set.indicator {ω | X 0 ω ≤ q} (fun _ => (1 : ℝ)) := by
    ext ω; simp [ind, Set.indicator]
  rw [hind_eq, integral_indicator_const _ hs, smul_eq_mul, mul_one]
  change (μ {ω | X 0 ω ≤ q}).toReal = 1 - Real.exp (-q)
  have hcompl : {ω | X 0 ω ≤ q} = {ω | q < X 0 ω}ᶜ := by
    ext ω; simp [not_lt]
  have hgt : MeasurableSet {ω | q < X 0 ω} := measurableSet_lt measurable_const (hMeas 0)
  rw [hcompl, prob_compl_eq_one_sub hgt, ENNReal.toReal_sub_of_le (prob_le_one) (by simp),
      ENNReal.toReal_one, hTail 0 q hq]

private lemma slln_all_rat {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ k, Measurable (X k))
    (hIndep : iIndepFun X μ)
    (hIdent : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hTail : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → (μ {ω | x < X k ω}).toReal = Real.exp (-x)) :
    ∀ᵐ ω ∂μ, ∀ q : ℚ, (0 : ℚ) ≤ q →
      Tendsto (fun m : ℕ => (∑ i ∈ Finset.range m, ind X (q : ℝ) i ω) / (m : ℝ))
        atTop (𝓝 (1 - Real.exp (-(q : ℝ)))) := by
  rw [ae_all_iff]
  intro q
  by_cases hq : (0 : ℚ) ≤ q
  · have hqR : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq
    let f : ℝ → ℝ := fun x => if x ≤ (q : ℝ) then 1 else 0
    have hf : Measurable f :=
      Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const
    have hY_eq : ∀ k, ind X (q : ℝ) k = f ∘ X k := fun _ => rfl
    have hint : Integrable (ind X (q : ℝ) 0) μ := by
      refine Integrable.of_bound (measurable_ind hMeas (q : ℝ) 0).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      dsimp [ind]
      split_ifs <;> norm_num
    have hpair : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) (ind X (q : ℝ))) := by
      intro i j hij
      rw [Function.onFun, hY_eq i, hY_eq j]
      exact (hIndep.indepFun hij).comp hf hf
    have hidentY : ∀ i, IdentDistrib (ind X (q : ℝ) i) (ind X (q : ℝ) 0) μ μ := by
      intro i
      rw [hY_eq i, hY_eq 0]
      exact (hIdent i).comp hf
    have hlaw := strong_law_ae_real (ind X (q : ℝ)) hint hpair hidentY
    rw [integral_ind μ hMeas hTail (q : ℝ) hqR] at hlaw
    filter_upwards [hlaw] with ω hω _
    exact hω
  · filter_upwards with _ hq'
    exact (hq hq').elim

/-! ### Deterministic analysis on the full-measure SLLN event -/

private lemma block_tendsto {a : ℕ → ℝ} {p : ℝ}
    (ha : Tendsto (fun m : ℕ => (∑ i ∈ Finset.range m, a i) / (m : ℝ)) atTop (𝓝 p))
    (M : ℕ) (hM : 0 < M) (j : ℕ) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.Ico (j * n / M) ((j + 1) * n / M), a i) / (n : ℝ))
      atTop (𝓝 (p / (M : ℝ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Helper: for any c : ℕ, (∑ i < c * n / M, a i) / n → p * (c / M)
  have hpref : ∀ c : ℕ,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (c * n / M), a i) / (n : ℝ))
        atTop (𝓝 (p * ((c : ℝ) / (M : ℝ)))) := by
    intro c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp only [zero_mul, Nat.zero_div, Finset.range_zero, Finset.sum_empty, zero_div,
        Nat.cast_zero, mul_zero]
      exact tendsto_const_nhds
    · have hdiv_top : Tendsto (fun n : ℕ => c * n / M) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨b * M, fun n hn => ?_⟩
        rw [Nat.le_div_iff_mul_le hM]
        calc b * M ≤ n := hn
          _ = 1 * n := (one_mul n).symm
          _ ≤ c * n := Nat.mul_le_mul_right n hc
      have hratio : Tendsto (fun n : ℕ => ((c * n / M : ℕ) : ℝ) / (n : ℝ))
          atTop (𝓝 ((c : ℝ) / (M : ℝ))) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun n : ℕ => (c : ℝ) / (M : ℝ) - 1 / (n : ℝ))
          (h := fun n : ℕ => (c : ℝ) / (M : ℝ)) ?_ tendsto_const_nhds ?_ ?_
        · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        · filter_upwards [eventually_gt_atTop 0] with n hn
          have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have h1 : (c * n : ℕ) < (c * n / M + 1) * M := by
            have := Nat.div_add_mod (c * n) M
            have hmod := Nat.mod_lt (c * n) hM
            nlinarith
          have h1R : (c : ℝ) * (n : ℝ) < (((c * n / M : ℕ) : ℝ) + 1) * (M : ℝ) := by
            exact_mod_cast h1
          have h2 : (c : ℝ) / (M : ℝ) * (n : ℝ) - 1 ≤ ((c * n / M : ℕ) : ℝ) := by
            have : (c : ℝ) * (n : ℝ) / (M : ℝ) < ((c * n / M : ℕ) : ℝ) + 1 :=
              (div_lt_iff₀ hMpos).mpr h1R
            linarith [show (c : ℝ) / (M : ℝ) * (n : ℝ) = (c : ℝ) * (n : ℝ) / (M : ℝ) by ring]
          rw [le_div_iff₀ hnR]
          linarith [show ((c : ℝ) / (M : ℝ) - 1 / (n : ℝ)) * (n : ℝ) =
            (c : ℝ) / (M : ℝ) * (n : ℝ) - 1 by field_simp]
        · filter_upwards [eventually_gt_atTop 0] with n hn
          have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hle : (c * n / M) * M ≤ c * n := Nat.div_mul_le_self (c * n) M
          have hleR : ((c * n / M : ℕ) : ℝ) * (M : ℝ) ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast hle
          rw [div_le_iff₀ hnR]
          calc ((c * n / M : ℕ) : ℝ) ≤ (c : ℝ) * (n : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr hleR
            _ = (c : ℝ) / (M : ℝ) * (n : ℝ) := by ring
      have hprod := (ha.comp hdiv_top).mul hratio
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hdiv_top.eventually (eventually_gt_atTop 0)] with n hn hcn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
      have hcn0 : ((c * n / M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hcn)
      dsimp only [Function.comp_apply]
      field_simp
  have hdiff := (hpref (j + 1)).sub (hpref j)
  have hlim : p * (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - p * ((j : ℝ) / (M : ℝ)) = p / (M : ℝ) := by
    push_cast; ring
  rw [hlim] at hdiff
  refine hdiff.congr' ?_
  filter_upwards with n
  have hle : j * n / M ≤ (j + 1) * n / M :=
    Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))
  have hsum : ∑ i ∈ Finset.range (j * n / M), a i +
      ∑ i ∈ Finset.Ico (j * n / M) ((j + 1) * n / M), a i =
      ∑ i ∈ Finset.range ((j + 1) * n / M), a i :=
    Finset.sum_range_add_sum_Ico a hle
  rw [← sub_div, show ∑ i ∈ Finset.range ((j + 1) * n / M), a i -
    ∑ i ∈ Finset.range (j * n / M), a i =
    ∑ i ∈ Finset.Ico (j * n / M) ((j + 1) * n / M), a i by linarith]

private lemma score_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) (k : ℕ) :
    OMA.S_mo_450626.score X s n ω (k + 1) =
      OMA.S_mo_450626.score X s n ω k +
        if X k ω ≤ s + OMA.S_mo_450626.score X s n ω k then (1 : ℝ) / (n : ℝ) else 0 := rfl

private lemma score_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) (k : ℕ) :
    0 ≤ OMA.S_mo_450626.score X s n ω k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [score_succ]
    split_ifs
    · linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
    · linarith

private lemma score_mono {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    OMA.S_mo_450626.score X s n ω k₁ ≤ OMA.S_mo_450626.score X s n ω k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [score_succ]
    split_ifs
    · linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
    · linarith

private lemma score_step_le {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    OMA.S_mo_450626.score X s n ω k₂ - OMA.S_mo_450626.score X s n ω k₁ ≤
      ((k₂ - k₁ : ℕ) : ℝ) / (n : ℝ) := by
  induction h with
  | refl => simp
  | @step m hm ih =>
    rw [score_succ]
    have hstep : (if X m ω ≤ s + OMA.S_mo_450626.score X s n ω m then (1 : ℝ) / (n : ℝ) else 0) ≤
        1 / (n : ℝ) := by
      split_ifs
      · exact le_rfl
      · positivity
    have hcast : (((m + 1 - k₁ : ℕ) : ℝ)) = ((m - k₁ : ℕ) : ℝ) + 1 := by
      have : m + 1 - k₁ = (m - k₁) + 1 := Nat.succ_sub hm
      rw [this]; push_cast; ring
    rw [hcast, add_div]
    linarith

private lemma score_diff_le_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {q : ℝ}
    (hq : ∀ i, k₁ ≤ i → i < k₂ → s + OMA.S_mo_450626.score X s n ω i ≤ q) :
    OMA.S_mo_450626.score X s n ω k₂ - OMA.S_mo_450626.score X s n ω k₁ ≤
      (∑ i ∈ Finset.Ico k₁ k₂, ind X q i ω) / (n : ℝ) := by
  induction h with
  | refl => simp
  | @step m hm ih =>
    have ih' := ih (fun i h1 h2 => hq i h1 (Nat.lt_succ_of_lt h2))
    rw [Finset.sum_Ico_succ_top hm, add_div, score_succ]
    have hm_le : s + OMA.S_mo_450626.score X s n ω m ≤ q := hq m hm (Nat.lt_succ_self m)
    have hstep : (if X m ω ≤ s + OMA.S_mo_450626.score X s n ω m then (1 : ℝ) / (n : ℝ) else 0) ≤
        ind X q m ω / (n : ℝ) := by
      dsimp [ind]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (h2 (h1.trans hm_le)).elim
      · positivity
      · simp
    linarith

private lemma sum_le_score_diff {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {q : ℝ}
    (hq : ∀ i, k₁ ≤ i → i < k₂ → q ≤ s + OMA.S_mo_450626.score X s n ω i) :
    (∑ i ∈ Finset.Ico k₁ k₂, ind X q i ω) / (n : ℝ) ≤
      OMA.S_mo_450626.score X s n ω k₂ - OMA.S_mo_450626.score X s n ω k₁ := by
  induction h with
  | refl => simp
  | @step m hm ih =>
    have ih' := ih (fun i h1 h2 => hq i h1 (Nat.lt_succ_of_lt h2))
    rw [Finset.sum_Ico_succ_top hm, add_div, score_succ]
    have hm_le : q ≤ s + OMA.S_mo_450626.score X s n ω m := hq m hm (Nat.lt_succ_self m)
    have hstep : ind X q m ω / (n : ℝ) ≤
        if X m ω ≤ s + OMA.S_mo_450626.score X s n ω m then (1 : ℝ) / (n : ℝ) else 0 := by
      dsimp [ind]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (h2 (h1.trans hm_le)).elim
      · simp
      · simp
    linarith

private noncomputable def f (s x : ℝ) : ℝ := 1 - Real.exp (-(s + x))

private lemma f_lip {s x z : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    |f s x - f s z| ≤ |x - z| := by
  unfold f
  have hsimp : (1 - Real.exp (-(s + x))) - (1 - Real.exp (-(s + z))) =
      Real.exp (-(s + z)) - Real.exp (-(s + x)) := by ring
  rw [hsimp]
  have haux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
      have := Real.add_one_le_exp (-(b - a))
      linarith
    have h2 : Real.exp (-a) * (1 - (b - a)) ≤ Real.exp (-a) * Real.exp (-(b - a)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    have h3 : Real.exp (-a) * Real.exp (-(b - a)) = Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  rcases le_total x z with hxz | hzx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
        abs_of_nonpos (sub_nonpos.mpr hxz)]
    have := haux (s + x) (s + z) (by linarith) (by linarith)
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hzx)]
    have := haux (s + z) (s + x) (by linarith) (by linarith)
    linarith

private noncomputable def y (s t : ℝ) : ℝ :=
  Real.log (1 + Real.exp t * (Real.exp s - 1)) - s

private lemma y_zero (s : ℝ) : y s 0 = 0 := by
  simp [y]

private lemma y_arg_pos {s t : ℝ} (hs : 0 ≤ s) : 0 < 1 + Real.exp t * (Real.exp s - 1) := by
  have h1 : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs)
  have h2 : 0 ≤ Real.exp t * (Real.exp s - 1) := mul_nonneg (le_of_lt (Real.exp_pos t)) h1
  linarith

private lemma y_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ y s t := by
  unfold y
  have h1 : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs)
  have h2 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h3 : Real.exp s ≤ 1 + Real.exp t * (Real.exp s - 1) := by nlinarith
  have h4 : s ≤ Real.log (1 + Real.exp t * (Real.exp s - 1)) :=
    calc s = Real.log (Real.exp s) := (Real.log_exp s).symm
      _ ≤ Real.log (1 + Real.exp t * (Real.exp s - 1)) := Real.log_le_log (Real.exp_pos s) h3
  linarith

private lemma hasDerivAt_y {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    HasDerivAt (y s) (f s (y s t)) t := by
  have hpos := y_arg_pos (t := t) hs
  have hg : HasDerivAt (fun u => 1 + Real.exp u * (Real.exp s - 1))
      (Real.exp t * (Real.exp s - 1)) t := by
    simpa using ((Real.hasDerivAt_exp t).mul_const (Real.exp s - 1)).const_add 1
  have hlog : HasDerivAt (fun u => Real.log (1 + Real.exp u * (Real.exp s - 1)) - s)
      ((Real.exp t * (Real.exp s - 1)) / (1 + Real.exp t * (Real.exp s - 1))) t := by
    simpa using (hg.log (ne_of_gt hpos)).sub_const s
  change HasDerivAt (fun u => Real.log (1 + Real.exp u * (Real.exp s - 1)) - s) (f s (y s t)) t
  convert hlog using 1
  unfold f y
  have hexp : Real.exp (-(s + (Real.log (1 + Real.exp t * (Real.exp s - 1)) - s))) =
      (1 + Real.exp t * (Real.exp s - 1))⁻¹ := by
    rw [show -(s + (Real.log (1 + Real.exp t * (Real.exp s - 1)) - s)) =
      -Real.log (1 + Real.exp t * (Real.exp s - 1)) by ring,
      Real.exp_neg, Real.exp_log hpos]
  rw [hexp]
  have hne : 1 + Real.exp t * (Real.exp s - 1) ≠ 0 := ne_of_gt hpos
  field_simp
  ring

private lemma y_step_err {s : ℝ} (hs : 0 ≤ s) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    |y s (t + h) - (y s t + f s (y s t) * h)| ≤ h ^ 2 := by
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · simp
  have hcont : ContinuousOn (y s) (Set.Icc t (t + h)) :=
    fun u _ => (hasDerivAt_y hs u).continuousAt.continuousWithinAt
  have hdiff : ∀ u ∈ Set.Ioo t (t + h), HasDerivAt (y s) (f s (y s u)) u :=
    fun u _ => hasDerivAt_y hs u
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (y s) (fun u => f s (y s u))
    (by linarith) hcont hdiff
  have hy_diff : y s (t + h) - y s t = f s (y s ξ) * h := by
    have hne : (t + h) - t ≠ 0 := by linarith
    have := (eq_div_iff hne).mp hmvt
    linarith
  have hy_lip : |y s ξ - y s t| ≤ h := by
    rcases eq_or_lt_of_le (le_of_lt hξ.1) with hEq | hlt
    · rw [← hEq]; simp; exact hh
    have hcont2 : ContinuousOn (y s) (Set.Icc t ξ) :=
      fun u _ => (hasDerivAt_y hs u).continuousAt.continuousWithinAt
    have hdiff2 : ∀ u ∈ Set.Ioo t ξ, HasDerivAt (y s) (f s (y s u)) u :=
      fun u _ => hasDerivAt_y hs u
    obtain ⟨η, hη, hmvt2⟩ := exists_hasDerivAt_eq_slope (y s) (fun u => f s (y s u))
      hlt hcont2 hdiff2
    have hEq2 : y s ξ - y s t = f s (y s η) * (ξ - t) := by
      have hne : ξ - t ≠ 0 := by linarith
      exact ((eq_div_iff hne).mp hmvt2).symm
    rw [hEq2, abs_mul, abs_of_pos (by linarith : 0 < ξ - t)]
    have hf0 : 0 ≤ f s (y s η) := by
      unfold f
      have hnn : 0 ≤ s + y s η := by linarith [y_nonneg hs (show 0 ≤ η by linarith [hη.1])]
      linarith [Real.exp_le_one_iff.mpr (show -(s + y s η) ≤ 0 by linarith)]
    have hf1 : f s (y s η) ≤ 1 := by
      unfold f; linarith [Real.exp_pos (-(s + y s η))]
    rw [abs_of_nonneg hf0]
    nlinarith [hξ.2]
  have hgoal : y s (t + h) - (y s t + f s (y s t) * h) = (f s (y s ξ) - f s (y s t)) * h := by
    linarith
  rw [hgoal, abs_mul, abs_of_pos hhpos]
  have hfl := f_lip hs (y_nonneg hs (show 0 ≤ ξ by linarith [hξ.1])) (y_nonneg hs ht)
  nlinarith

private noncomputable def uSeq (s : ℝ) (M : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => uSeq s M j + f s (uSeq s M j) / (M : ℝ) + 4 / ((M : ℝ) ^ 2)

private noncomputable def lSeq (s : ℝ) (M : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => max 0 (lSeq s M j + f s (lSeq s M j) / (M : ℝ) - 2 / ((M : ℝ) ^ 2))

private lemma uSeq_nonneg {s : ℝ} (hs : 0 ≤ s) (M : ℕ) (j : ℕ) : 0 ≤ uSeq s M j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    dsimp [uSeq]
    have hf0 : 0 ≤ f s (uSeq s M j) := by
      unfold f
      linarith [Real.exp_le_one_iff.mpr (show -(s + uSeq s M j) ≤ 0 by linarith)]
    have h1 : 0 ≤ f s (uSeq s M j) / (M : ℝ) := div_nonneg hf0 (Nat.cast_nonneg M)
    have h2 : 0 ≤ 4 / ((M : ℝ) ^ 2) := by positivity
    linarith

private lemma lSeq_nonneg (s : ℝ) (M : ℕ) (j : ℕ) : 0 ≤ lSeq s M j := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_left _ _

private lemma score_eventually_le_uSeq {Ω : Type*} {X : ℕ → Ω → ℝ} {s : ℝ} (hs : 0 ≤ s)
    {ω : Ω}
    (hω : ∀ q : ℚ, (0 : ℚ) ≤ q →
      Tendsto (fun m : ℕ => (∑ i ∈ Finset.range m, ind X (q : ℝ) i ω) / (m : ℝ))
        atTop (𝓝 (1 - Real.exp (-(q : ℝ)))))
    (M : ℕ) (hM : 0 < M) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, OMA.S_mo_450626.score X s n ω (j * n / M) ≤ uSeq s M j := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  induction j with
  | zero =>
    filter_upwards with n
    simp [uSeq, OMA.S_mo_450626.score]
  | succ j ih =>
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
      (show s + uSeq s M j + 2 / (M : ℝ) < s + uSeq s M j + 3 / (M : ℝ) by
        have : (2 : ℝ) / (M : ℝ) < 3 / (M : ℝ) := div_lt_div_of_pos_right (by norm_num) hMpos
        linarith)
    have hq0 : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := by linarith [uSeq_nonneg hs M j, show (0 : ℝ) < 2 / (M : ℝ) by positivity]
      exact_mod_cast this
    have hblk := block_tendsto (hω q hq0) M hM j
    have hev_blk : ∀ᶠ n : ℕ in atTop,
        (∑ i ∈ Finset.Ico (j * n / M) ((j + 1) * n / M), ind X (q : ℝ) i ω) / (n : ℝ) ≤
          (1 - Real.exp (-(q : ℝ))) / (M : ℝ) + 1 / ((M : ℝ) ^ 2) := by
      have hlt : (1 - Real.exp (-(q : ℝ))) / (M : ℝ) <
          (1 - Real.exp (-(q : ℝ))) / (M : ℝ) + 1 / ((M : ℝ) ^ 2) := by
        have : (0 : ℝ) < 1 / ((M : ℝ) ^ 2) := by positivity
        linarith
      filter_upwards [hblk.eventually (gt_mem_nhds hlt)] with n hn
      exact le_of_lt hn
    filter_upwards [ih, hev_blk, eventually_ge_atTop M] with n hjn hbn hnM
    have hle : j * n / M ≤ (j + 1) * n / M :=
      Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))
    have hstep_len : (((j + 1) * n / M - j * n / M : ℕ) : ℝ) / (n : ℝ) ≤ 2 / (M : ℝ) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM hnM)
      have hnat : (j + 1) * n / M - j * n / M ≤ n / M + 1 := by
        have h1 : (j + 1) * n = j * n + n := by ring
        rw [h1]
        have h4 : j * n < (j * n / M + 1) * M := by
          have := Nat.div_add_mod (j * n) M; have := Nat.mod_lt (j * n) hM; nlinarith
        have h5 : n < (n / M + 1) * M := by
          have := Nat.div_add_mod n M; have := Nat.mod_lt n hM; nlinarith
        have h6 : (j * n + n) / M < j * n / M + n / M + 2 :=
          Nat.div_lt_of_lt_mul (by nlinarith)
        exact Nat.sub_le_of_le_add (by have := Nat.le_of_lt_succ h6; linarith)
      have hnatR : (((j + 1) * n / M - j * n / M : ℕ) : ℝ) ≤ ((n / M : ℕ) : ℝ) + 1 := by
        exact_mod_cast hnat
      have hdivR : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos]
        exact_mod_cast Nat.div_mul_le_self n M
      rw [div_le_iff₀ hnpos]
      have h1n' : (1 : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos, one_mul]; exact_mod_cast hnM
      linarith [show 2 / (M : ℝ) * (n : ℝ) = (n : ℝ) / (M : ℝ) + (n : ℝ) / (M : ℝ) by ring]
    have hdiff := score_diff_le_sum X s n ω hle (q := (q : ℝ)) (fun i hi1 hi2 => by
      have hinc := score_step_le X s n ω hi1
      have hsub : ((i - j * n / M : ℕ) : ℝ) / (n : ℝ) ≤
          (((j + 1) * n / M - j * n / M : ℕ) : ℝ) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        exact_mod_cast Nat.sub_le_sub_right (le_of_lt hi2) (j * n / M)
      linarith)
    have hlip : (1 - Real.exp (-(q : ℝ))) - f s (uSeq s M j) ≤ 3 / (M : ℝ) := by
      have hq_nonneg : 0 ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
      have hfl := f_lip (s := 0) (x := (q : ℝ)) (z := s + uSeq s M j) le_rfl hq_nonneg
        (by linarith [uSeq_nonneg hs M j])
      simp only [f, zero_add] at hfl
      have hle_abs := le_abs_self ((1 - Real.exp (-(q : ℝ))) - (1 - Real.exp (-(s + uSeq s M j))))
      have hsub_pos : 0 ≤ (q : ℝ) - (s + uSeq s M j) := by
        linarith [show (0 : ℝ) < 2 / (M : ℝ) by positivity]
      rw [abs_of_nonneg hsub_pos] at hfl
      unfold f
      linarith
    dsimp [uSeq]
    have hdiv_lip : (1 - Real.exp (-(q : ℝ))) / (M : ℝ) ≤
        f s (uSeq s M j) / (M : ℝ) + 3 / ((M : ℝ) ^ 2) := by
      have := div_le_div_of_nonneg_right hlip (le_of_lt hMpos)
      rw [sub_div] at this
      have h3 : (3 / (M : ℝ)) / (M : ℝ) = 3 / ((M : ℝ) ^ 2) := by field_simp
      linarith
    have h4 : 4 / ((M : ℝ) ^ 2) = 3 / ((M : ℝ) ^ 2) + 1 / ((M : ℝ) ^ 2) := by ring
    linarith

private lemma lSeq_eventually_le_score {Ω : Type*} {X : ℕ → Ω → ℝ} {s : ℝ} (hs : 0 ≤ s)
    {ω : Ω}
    (hω : ∀ q : ℚ, (0 : ℚ) ≤ q →
      Tendsto (fun m : ℕ => (∑ i ∈ Finset.range m, ind X (q : ℝ) i ω) / (m : ℝ))
        atTop (𝓝 (1 - Real.exp (-(q : ℝ)))))
    (M : ℕ) (hM : 0 < M) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, lSeq s M j ≤ OMA.S_mo_450626.score X s n ω (j * n / M) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  induction j with
  | zero =>
    filter_upwards with n
    simp [lSeq, OMA.S_mo_450626.score]
  | succ j ih =>
    by_cases hsmall : s + lSeq s M j ≤ 1 / (M : ℝ)
    · filter_upwards [ih] with n hjn
      have hle : j * n / M ≤ (j + 1) * n / M :=
        Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))
      have hmono := score_mono X s n ω hle
      dsimp [lSeq]
      refine max_le (score_nonneg X s n ω _) ?_
      have hf_small : f s (lSeq s M j) ≤ 1 / (M : ℝ) := by
        unfold f
        have h1 : 1 - (s + lSeq s M j) ≤ Real.exp (-(s + lSeq s M j)) := by
          have := Real.add_one_le_exp (-(s + lSeq s M j)); linarith
        linarith
      have hdiv_small : f s (lSeq s M j) / (M : ℝ) ≤ 1 / ((M : ℝ) ^ 2) := by
        have := div_le_div_of_nonneg_right hf_small (le_of_lt hMpos)
        rwa [show (1 / (M : ℝ)) / (M : ℝ) = 1 / ((M : ℝ) ^ 2) by field_simp] at this
      have hpos2 : (0 : ℝ) < 1 / ((M : ℝ) ^ 2) := by positivity
      have h2 : 2 / ((M : ℝ) ^ 2) = 1 / ((M : ℝ) ^ 2) + 1 / ((M : ℝ) ^ 2) := by ring
      linarith
    · push Not at hsmall
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
        (show s + lSeq s M j - 1 / (M : ℝ) < s + lSeq s M j by
          have : (0 : ℝ) < 1 / (M : ℝ) := by positivity
          linarith)
      have hq0 : (0 : ℚ) ≤ q := by
        have : (0 : ℝ) ≤ (q : ℝ) := by linarith
        exact_mod_cast this
      have hblk := block_tendsto (hω q hq0) M hM j
      have hev_blk : ∀ᶠ n : ℕ in atTop,
          (1 - Real.exp (-(q : ℝ))) / (M : ℝ) - 1 / ((M : ℝ) ^ 2) ≤
            (∑ i ∈ Finset.Ico (j * n / M) ((j + 1) * n / M), ind X (q : ℝ) i ω) / (n : ℝ) := by
        have hlt : (1 - Real.exp (-(q : ℝ))) / (M : ℝ) - 1 / ((M : ℝ) ^ 2) <
            (1 - Real.exp (-(q : ℝ))) / (M : ℝ) := by
          have : (0 : ℝ) < 1 / ((M : ℝ) ^ 2) := by positivity
          linarith
        filter_upwards [hblk.eventually (lt_mem_nhds hlt)] with n hn
        exact le_of_lt hn
      filter_upwards [ih, hev_blk] with n hjn hbn
      have hle : j * n / M ≤ (j + 1) * n / M :=
        Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))
      have hdiff := sum_le_score_diff X s n ω hle (q := (q : ℝ)) (fun i hi1 _ => by
        have hmono := score_mono X s n ω hi1
        linarith)
      have hlip : f s (lSeq s M j) - (1 - Real.exp (-(q : ℝ))) ≤ 1 / (M : ℝ) := by
        have hfl := f_lip (s := 0) (x := s + lSeq s M j) (z := (q : ℝ)) le_rfl
          (by linarith [lSeq_nonneg s M j]) (Rat.cast_nonneg.mpr hq0)
        simp only [f, zero_add] at hfl
        have hle_abs := le_abs_self ((1 - Real.exp (-(s + lSeq s M j))) - (1 - Real.exp (-(q : ℝ))))
        have hsub_nn : 0 ≤ s + lSeq s M j - (q : ℝ) := by linarith
        rw [abs_of_nonneg hsub_nn] at hfl
        unfold f
        linarith
      have hdiv_lip : f s (lSeq s M j) / (M : ℝ) - 1 / ((M : ℝ) ^ 2) ≤
          (1 - Real.exp (-(q : ℝ))) / (M : ℝ) := by
        have := div_le_div_of_nonneg_right hlip (le_of_lt hMpos)
        rw [sub_div] at this
        have h1 : (1 / (M : ℝ)) / (M : ℝ) = 1 / ((M : ℝ) ^ 2) := by field_simp
        linarith
      dsimp [lSeq]
      refine max_le (score_nonneg X s n ω _) ?_
      have h2 : 2 / ((M : ℝ) ^ 2) = 1 / ((M : ℝ) ^ 2) + 1 / ((M : ℝ) ^ 2) := by ring
      linarith

private lemma uSeq_sub_y_le {s : ℝ} (hs : 0 ≤ s) (M : ℕ) (hM : 0 < M) (j : ℕ) :
    uSeq s M j - y s ((j : ℝ) / (M : ℝ)) ≤
      (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  induction j with
  | zero => simp [uSeq, y_zero]
  | succ j ih =>
    have hstep := y_step_err hs (t := (j : ℝ) / (M : ℝ)) (h := 1 / (M : ℝ))
      (by positivity) (by positivity)
    have hnext : ((j + 1 : ℕ) : ℝ) / (M : ℝ) = (j : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
      push_cast; ring
    rw [hnext]
    have hy_lo : y s ((j : ℝ) / (M : ℝ)) + f s (y s ((j : ℝ) / (M : ℝ))) / (M : ℝ) -
        1 / ((M : ℝ) ^ 2) ≤ y s ((j : ℝ) / (M : ℝ) + 1 / (M : ℝ)) := by
      have h1 := neg_le_of_abs_le hstep
      have h2 : (1 / (M : ℝ)) ^ 2 = 1 / ((M : ℝ) ^ 2) := by ring
      have h3 : f s (y s ((j : ℝ) / (M : ℝ))) * (1 / (M : ℝ)) =
          f s (y s ((j : ℝ) / (M : ℝ))) / (M : ℝ) := by ring
      linarith
    have hfl := f_lip hs (uSeq_nonneg hs M j) (y_nonneg hs (t := (j : ℝ) / (M : ℝ)) (by positivity))
    have hbound_nonneg : 0 ≤ (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1) := by
      have h1 : (1 : ℝ) ≤ (1 + 1 / (M : ℝ)) ^ j :=
        one_le_pow₀ (by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity])
      have h5 : (0 : ℝ) ≤ 5 / (M : ℝ) := by positivity
      exact mul_nonneg h5 (sub_nonneg.mpr h1)
    have hf_diff : f s (uSeq s M j) - f s (y s ((j : ℝ) / (M : ℝ))) ≤
        (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1) := by
      rcases le_total (uSeq s M j) (y s ((j : ℝ) / (M : ℝ))) with hle | hge
      · have hfm : f s (uSeq s M j) ≤ f s (y s ((j : ℝ) / (M : ℝ))) := by
          unfold f; linarith [Real.exp_le_exp.mpr (show -(s + y s ((j : ℝ) / (M : ℝ))) ≤ -(s + uSeq s M j) by linarith)]
        linarith
      · have := le_abs_self (f s (uSeq s M j) - f s (y s ((j : ℝ) / (M : ℝ))))
        rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hfl
        linarith
    have hf_div : (f s (uSeq s M j) - f s (y s ((j : ℝ) / (M : ℝ)))) / (M : ℝ) ≤
        ((5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1)) / (M : ℝ) :=
      div_le_div_of_nonneg_right hf_diff (le_of_lt hMpos)
    dsimp [uSeq]
    have halg : (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1) +
        ((5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1)) / (M : ℝ) + 5 / ((M : ℝ) ^ 2) =
        (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ (j + 1) - 1) := by
      rw [pow_succ]; ring
    have h5 : 5 / ((M : ℝ) ^ 2) = 4 / ((M : ℝ) ^ 2) + 1 / ((M : ℝ) ^ 2) := by ring
    linarith [sub_div (f s (uSeq s M j)) (f s (y s ((j : ℝ) / (M : ℝ)))) (M : ℝ)]

private lemma y_sub_lSeq_le {s : ℝ} (hs : 0 ≤ s) (M : ℕ) (hM : 0 < M) (j : ℕ) :
    y s ((j : ℝ) / (M : ℝ)) - lSeq s M j ≤
      (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  induction j with
  | zero => simp [lSeq, y_zero]
  | succ j ih =>
    have hstep := y_step_err hs (t := (j : ℝ) / (M : ℝ)) (h := 1 / (M : ℝ))
      (by positivity) (by positivity)
    have hnext : ((j + 1 : ℕ) : ℝ) / (M : ℝ) = (j : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
      push_cast; ring
    rw [hnext]
    have hy_hi : y s ((j : ℝ) / (M : ℝ) + 1 / (M : ℝ)) ≤
        y s ((j : ℝ) / (M : ℝ)) + f s (y s ((j : ℝ) / (M : ℝ))) / (M : ℝ) +
          1 / ((M : ℝ) ^ 2) := by
      have h1 := le_of_abs_le hstep
      have h2 : (1 / (M : ℝ)) ^ 2 = 1 / ((M : ℝ) ^ 2) := by ring
      have h3 : f s (y s ((j : ℝ) / (M : ℝ))) * (1 / (M : ℝ)) =
          f s (y s ((j : ℝ) / (M : ℝ))) / (M : ℝ) := by ring
      linarith
    have hfl := f_lip hs (y_nonneg hs (t := (j : ℝ) / (M : ℝ)) (by positivity)) (lSeq_nonneg s M j)
    have hbound_nonneg : 0 ≤ (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1) := by
      have h1 : (1 : ℝ) ≤ (1 + 1 / (M : ℝ)) ^ j :=
        one_le_pow₀ (by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity])
      have h5 : (0 : ℝ) ≤ 5 / (M : ℝ) := by positivity
      exact mul_nonneg h5 (sub_nonneg.mpr h1)
    have hf_diff : f s (y s ((j : ℝ) / (M : ℝ))) - f s (lSeq s M j) ≤
        (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1) := by
      rcases le_total (y s ((j : ℝ) / (M : ℝ))) (lSeq s M j) with hle | hge
      · have hfm : f s (y s ((j : ℝ) / (M : ℝ))) ≤ f s (lSeq s M j) := by
          unfold f; linarith [Real.exp_le_exp.mpr (show -(s + lSeq s M j) ≤ -(s + y s ((j : ℝ) / (M : ℝ))) by linarith)]
        linarith
      · have := le_abs_self (f s (y s ((j : ℝ) / (M : ℝ))) - f s (lSeq s M j))
        rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hfl
        linarith
    have hf_div : (f s (y s ((j : ℝ) / (M : ℝ))) - f s (lSeq s M j)) / (M : ℝ) ≤
        ((5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1)) / (M : ℝ) :=
      div_le_div_of_nonneg_right hf_diff (le_of_lt hMpos)
    have hl_ge : lSeq s M j + f s (lSeq s M j) / (M : ℝ) - 2 / ((M : ℝ) ^ 2) ≤ lSeq s M (j + 1) :=
      le_max_right _ _
    have halg : (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1) +
        ((5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ j - 1)) / (M : ℝ) + 5 / ((M : ℝ) ^ 2) =
        (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ (j + 1) - 1) := by
      rw [pow_succ]; ring
    have hpos2 : (0 : ℝ) < 2 / ((M : ℝ) ^ 2) := by positivity
    have h5 : 5 / ((M : ℝ) ^ 2) = 1 / ((M : ℝ) ^ 2) + 2 / ((M : ℝ) ^ 2) + 2 / ((M : ℝ) ^ 2) := by ring
    linarith [sub_div (f s (y s ((j : ℝ) / (M : ℝ)))) (f s (lSeq s M j)) (M : ℝ)]

end OMA.P_mo_450626

open OMA.P_mo_450626 Filter MeasureTheory ProbabilityTheory in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_450626.main := by
  intro Ω _ μ _ X hMeas hIndep hIdent hTail s hs
  filter_upwards [slln_all_rat μ X hMeas hIndep hIdent hTail] with ω hω
  refine ⟨y s 1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick M ≥ 1 such that 5 * exp 1 / M < ε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (5 * Real.exp 1 / ε)
  let M : ℕ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMgt : 5 * Real.exp 1 / ε < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 1)
  have herr_lt : 5 * Real.exp 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hMpos]
    have := (div_lt_iff₀ hε).mp hMgt
    linarith
  have hpow : (1 + 1 / (M : ℝ)) ^ M ≤ Real.exp 1 := by
    calc (1 + 1 / (M : ℝ)) ^ M
        ≤ (Real.exp (1 / (M : ℝ))) ^ M :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (M : ℝ))]) M
      _ = Real.exp ((M : ℝ) * (1 / (M : ℝ))) := (Real.exp_nat_mul _ M).symm
      _ = Real.exp 1 := by congr 1; field_simp
  have hu := uSeq_sub_y_le hs M hM M
  have hl := y_sub_lSeq_le hs M hM M
  rw [div_self (ne_of_gt hMpos)] at hu hl
  have hbound : (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ M - 1) ≤ 5 * Real.exp 1 / (M : ℝ) := by
    have h1 : (1 + 1 / (M : ℝ)) ^ M - 1 ≤ Real.exp 1 := by linarith
    have h2 : (5 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ M - 1) ≤ (5 / (M : ℝ)) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (5 / (M : ℝ)) * Real.exp 1 = 5 * Real.exp 1 / (M : ℝ) by ring]
  have hev_u := score_eventually_le_uSeq hs hω M hM M
  have hev_l := lSeq_eventually_le_score hs hω M hM M
  have hev : ∀ᶠ n : ℕ in atTop, dist (OMA.S_mo_450626.score X s n ω n) (y s 1) < ε := by
    filter_upwards [hev_u, hev_l] with n hnu hnl
    have hMn : M * n / M = n := Nat.mul_div_right n hM
    rw [hMn] at hnu hnl
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact eventually_atTop.mp hev
