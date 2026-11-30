import Mathlib

namespace TwiceSummedCriterion

open MeasureTheory Set Filter Topology BigOperators

noncomputable def W (m : ℕ) (x : ℝ) : ℝ :=
  ∫ u : Fin m → ℝ,
    Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))

noncomputable def Δ2W (m : ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  W m ((n : ℝ) * x) - 2 * W m (((n + 1 : ℕ) : ℝ) * x) + W m (((n + 2 : ℕ) : ℝ) * x)

def S1 (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, a k

def S2 (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, S1 a k

private lemma S1_zero (a : ℕ → ℂ) : S1 a 0 = 0 := by
  simp [S1]

private lemma S2_zero (a : ℕ → ℂ) : S2 a 0 = 0 := by
  simp [S2]

private lemma S1_succ (a : ℕ → ℂ) (n : ℕ) : S1 a (n + 1) = S1 a n + a (n + 1) := by
  unfold S1
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

private lemma S2_succ (a : ℕ → ℂ) (n : ℕ) : S2 a (n + 1) = S2 a n + S1 a (n + 1) := by
  unfold S2
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

private lemma a_eq_sub_S1 (a : ℕ → ℂ) (n : ℕ) : a (n + 1) = S1 a (n + 1) - S1 a n := by
  rw [S1_succ]; ring

private lemma S1_eq_sub_S2 (a : ℕ → ℂ) (n : ℕ) : S1 a (n + 1) = S2 a (n + 1) - S2 a n := by
  rw [S2_succ]; ring

lemma twice_summation_by_parts_finset (a : ℕ → ℂ) (f : ℕ → ℂ) :
    ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, a n * f n =
        S1 a N * f N + S2 a (N - 1) * (f (N - 1) - f N) +
          ∑ n ∈ Finset.Icc 1 (N - 2), S2 a n * (f n - 2 * f (n + 1) + f (n + 2)) := by
  intro N hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction k with
  | zero =>
    have h1 : Finset.Icc 1 2 = {1, 2} := by decide
    have h0 : Finset.Icc 1 0 = ∅ := by decide
    simp only [h1, h0, Finset.sum_empty, add_zero]
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hs1 : S1 a 1 = a 1 := by simp [S1]
    have hs2 : S1 a 2 = a 1 + a 2 := by rw [S1_succ, hs1]
    have ht1 : S2 a 1 = a 1 := by simp [S2, hs1]
    rw [hs2, ht1]
    ring
  | succ k ih =>
    have hsplit1 : Finset.Icc 1 (2 + (k + 1)) = insert (2 + (k + 1)) (Finset.Icc 1 (2 + k)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 1 (2 + (k + 1) - 2) = insert (k + 1) (Finset.Icc 1 (2 + k - 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp), ih, hsplit2, Finset.sum_insert (by simp)]
    have ha : a (2 + (k + 1)) = S1 a (2 + (k + 1)) - S1 a (2 + k) := by
      simpa [Nat.add_assoc] using a_eq_sub_S1 a (2 + k)
    have hs : S1 a (2 + k) = S2 a (2 + k) - S2 a (1 + k) := by
      have := S1_eq_sub_S2 a (1 + k)
      simpa [show 1 + k + 1 = 2 + k by omega] using this
    have hsub1 : 2 + (k + 1) - 1 = 2 + k := by omega
    have hsub2 : 2 + k - 1 = 1 + k := by omega
    have hkp1 : k + 1 = 1 + k := by omega
    have hkp2 : k + 1 + 1 = 2 + k := by omega
    have hkp3 : k + 1 + 2 = 2 + (k + 1) := by omega
    rw [hsub1, hsub2, ha, hs]
    rw [hkp1] at *
    simp only [hkp2, hkp3]
    ring

private lemma exp_neg_le_factorial_div_pow (p : ℕ) {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ (p.factorial : ℝ) / y ^ p := by
  rw [le_div_iff₀ (pow_pos hy p), Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos y)]
  have h := Real.pow_div_factorial_le_exp y hy.le p
  have hfac : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have h' := mul_le_mul_of_nonneg_right h hfac.le
  rw [div_mul_cancel₀ _ hfac.ne'] at h'
  linarith

private lemma log_gamma_env_one_dim {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℝ ↦ Real.exp (s * t - Real.exp t)) ∧
      ∫ t : ℝ, Real.exp (s * t - Real.exp t) = Real.Gamma s := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x) * x ^ (s - 1)
  have hInt := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn f
  rw [image_univ, Real.range_exp, integrableOn_univ] at hInt
  have hEq : ∀ t : ℝ, |Real.exp t| • f (Real.exp t) = Real.exp (s * t - Real.exp t) := by
    intro t
    simp only [f, abs_of_pos (Real.exp_pos t), smul_eq_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hIntegrable : Integrable (fun t : ℝ ↦ Real.exp (s * t - Real.exp t)) :=
    (hInt.mp (Real.GammaIntegral_convergent hs)).congr (ae_of_all _ hEq)
  have hVal := integral_image_eq_integral_abs_deriv_smul (f := Real.exp)
    (f' := Real.exp) MeasurableSet.univ (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn f
  rw [image_univ, Real.range_exp, setIntegral_univ] at hVal
  have hG : Real.Gamma s = ∫ x in Ioi (0 : ℝ), f x := Real.Gamma_eq_integral hs
  refine ⟨hIntegrable, ?_⟩
  rw [hG, hVal]
  exact integral_congr_ae (ae_of_all _ fun t ↦ (hEq t).symm)

private lemma log_gamma_env (m : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun u : Fin m → ℝ ↦ Real.exp (s * (∑ i, u i) - ∑ i, Real.exp (u i))) ∧
      ∫ u : Fin m → ℝ, Real.exp (s * (∑ i, u i) - ∑ i, Real.exp (u i)) = (Real.Gamma s) ^ m := by
  have h1 := log_gamma_env_one_dim hs
  have he : (fun u : Fin m → ℝ ↦ ∏ i, Real.exp (s * u i - Real.exp (u i))) =
      (fun u : Fin m → ℝ ↦ Real.exp (s * (∑ i, u i) - ∑ i, Real.exp (u i))) := by
    funext u
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← he]
  refine ⟨?_, ?_⟩
  · rw [volume_pi]
    exact Integrable.fintype_prod (fun _ : Fin m ↦ h1.1)
  · rw [volume_pi,
        integral_fintype_prod_eq_prod (f := fun (_ : Fin m) (t : ℝ) ↦ Real.exp (s * t - Real.exp t))]
    simp [h1.2]

private lemma inner_integrable (m : ℕ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun u : Fin m → ℝ ↦
      Real.exp (-(y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) := by
  have h1 := (log_gamma_env m zero_lt_one).1.const_mul (1 / y)
  refine h1.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hA : 0 < Real.exp (-(∑ i, u i)) := Real.exp_pos _
  have hbd := exp_neg_le_factorial_div_pow 1 (mul_pos hy hA)
  simp only [Nat.factorial_one, Nat.cast_one, pow_one] at hbd
  calc
    Real.exp (-(y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
      = Real.exp (-(y * Real.exp (-(∑ i, u i)))) * Real.exp (-(∑ i, Real.exp (u i))) := by
        rw [neg_add, Real.exp_add]
    _ ≤ (1 / (y * Real.exp (-(∑ i, u i)))) * Real.exp (-(∑ i, Real.exp (u i))) :=
        mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
    _ = (1 / y) * Real.exp (1 * (∑ i, u i) - ∑ i, Real.exp (u i)) := by
        rw [one_mul, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
        field_simp [hy.ne', (Real.exp_pos (∑ i, u i)).ne']

lemma W_nonneg (m : ℕ) (x : ℝ) : 0 ≤ W m x :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

lemma W_antitoneOn (m : ℕ) : AntitoneOn (W m) (Ioi 0) := by
  intro x hx y hy hxy
  refine integral_mono (inner_integrable m hy) (inner_integrable m hx) fun u ↦ ?_
  apply Real.exp_le_exp.mpr
  have hA : 0 ≤ Real.exp (-(∑ i, u i)) := (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_right hxy hA
  linarith

lemma W_le_pow (m : ℕ) (p : ℕ) (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    W m x ≤ ((p.factorial : ℝ) * (Real.Gamma p) ^ m) / x ^ p := by
  have hgp : (0 : ℝ) < p := by exact_mod_cast hp
  have henv := log_gamma_env m hgp
  have hle : ∀ u : Fin m → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) ≤
        ((p.factorial : ℝ) / x ^ p) * Real.exp ((p : ℝ) * (∑ i, u i) - ∑ i, Real.exp (u i)) := by
    intro u
    have hA : 0 < Real.exp (-(∑ i, u i)) := Real.exp_pos _
    have hbd := exp_neg_le_factorial_div_pow p (mul_pos hx hA)
    calc
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
        = Real.exp (-(x * Real.exp (-(∑ i, u i)))) * Real.exp (-(∑ i, Real.exp (u i))) := by
          rw [neg_add, Real.exp_add]
      _ ≤ ((p.factorial : ℝ) / (x * Real.exp (-(∑ i, u i))) ^ p) *
            Real.exp (-(∑ i, Real.exp (u i))) :=
          mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
      _ = ((p.factorial : ℝ) / x ^ p) *
            Real.exp ((p : ℝ) * (∑ i, u i) - ∑ i, Real.exp (u i)) := by
          rw [mul_pow, ← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add, mul_neg, Real.exp_neg]
          field_simp [(pow_pos hx p).ne', (Real.exp_pos ((p : ℝ) * ∑ i, u i)).ne']
  calc
    W m x ≤ ∫ u : Fin m → ℝ,
        ((p.factorial : ℝ) / x ^ p) * Real.exp ((p : ℝ) * (∑ i, u i) - ∑ i, Real.exp (u i)) :=
      integral_mono (inner_integrable m hx) (henv.1.const_mul _) hle
    _ = ((p.factorial : ℝ) / x ^ p) * (Real.Gamma p) ^ m := by
      rw [integral_const_mul, henv.2]
    _ = ((p.factorial : ℝ) * (Real.Gamma p) ^ m) / x ^ p := by ring

lemma W_continuousOn (m : ℕ) : ContinuousOn (W m) (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  let δ := x / 2
  have hδ : 0 < δ := half_pos hx'
  have hlt : δ < x := by dsimp [δ]; linarith
  have hcont : ContinuousOn (W m) (Ici δ) := by
    refine continuousOn_of_dominated (bound := fun u : Fin m → ℝ ↦
        (1 / δ) * Real.exp (1 * (∑ i, u i) - ∑ i, Real.exp (u i))) ?_ ?_
        ((log_gamma_env m zero_lt_one).1.const_mul (1 / δ)) ?_
    · intro y _
      exact (by fun_prop : Continuous fun u : Fin m → ℝ ↦
        Real.exp (-(y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))).aestronglyMeasurable
    · intro y hy
      filter_upwards with u
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hy0 : 0 < y := hδ.trans_le hy
      have hA : 0 < Real.exp (-(∑ i, u i)) := Real.exp_pos _
      have hbd := exp_neg_le_factorial_div_pow 1 (mul_pos hy0 hA)
      simp only [Nat.factorial_one, Nat.cast_one, pow_one] at hbd
      calc
        Real.exp (-(y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
          = Real.exp (-(y * Real.exp (-(∑ i, u i)))) * Real.exp (-(∑ i, Real.exp (u i))) := by
            rw [neg_add, Real.exp_add]
        _ ≤ (1 / (y * Real.exp (-(∑ i, u i)))) * Real.exp (-(∑ i, Real.exp (u i))) :=
            mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
        _ = (1 / y) * Real.exp (1 * (∑ i, u i) - ∑ i, Real.exp (u i)) := by
            rw [one_mul, sub_eq_add_neg, Real.exp_add, Real.exp_neg]
            field_simp [hy0.ne', (Real.exp_pos (∑ i, u i)).ne']
        _ ≤ (1 / δ) * Real.exp (1 * (∑ i, u i) - ∑ i, Real.exp (u i)) := by
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one hδ hy)
              (Real.exp_pos _).le
    · filter_upwards with u
      exact (by fun_prop : Continuous fun y : ℝ ↦
        Real.exp (-(y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))).continuousOn
  exact ((hcont x hlt.le).continuousAt (Ici_mem_nhds hlt)).continuousWithinAt

private lemma exp_second_diff_eq (n : ℕ) (y : ℝ) :
    Real.exp (-((n : ℝ) * y)) - 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) * y)) +
      Real.exp (-(((n + 2 : ℕ) : ℝ) * y)) =
      Real.exp (-((n : ℝ) * y)) * (1 - Real.exp (-y)) ^ 2 := by
  have h1 : -(((n + 1 : ℕ) : ℝ) * y) = -((n : ℝ) * y) + (-y) := by push_cast; ring
  have h2 : -(((n + 2 : ℕ) : ℝ) * y) = -((n : ℝ) * y) + (-y) + (-y) := by push_cast; ring
  rw [h1, h2, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

lemma Δ2W_eq_integral (m n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Δ2W m n x =
      ∫ u : Fin m → ℝ,
        Real.exp (-((n : ℝ) * (x * Real.exp (-(∑ i, u i))))) *
          (1 - Real.exp (-(x * Real.exp (-(∑ i, u i))))) ^ 2 *
          Real.exp (-(∑ i, Real.exp (u i))) := by
  have hnx : 0 < (n : ℝ) * x := mul_pos (by exact_mod_cast hn) hx
  have hn1x : 0 < ((n + 1 : ℕ) : ℝ) * x := mul_pos (by positivity) hx
  have hn2x : 0 < ((n + 2 : ℕ) : ℝ) * x := mul_pos (by positivity) hx
  have hi0 := inner_integrable m hnx
  have hi1 := inner_integrable m hn1x
  have hi2 := inner_integrable m hn2x
  have hi01 : Integrable (fun u : Fin m → ℝ ↦
      Real.exp (-(((n : ℝ) * x) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) -
        2 * Real.exp (-((((n + 1 : ℕ) : ℝ) * x) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) :=
    hi0.sub (hi1.const_mul 2)
  unfold Δ2W W
  rw [← integral_const_mul 2, ← integral_sub hi0 (hi1.const_mul 2), ← integral_add hi01 hi2]
  congr 1
  funext u
  have hA := exp_second_diff_eq n (x * Real.exp (-(∑ i, u i)))
  have hmul : ∀ k : ℕ,
      Real.exp (-(((k : ℝ) * x) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) =
        Real.exp (-((k : ℝ) * (x * Real.exp (-(∑ i, u i))))) *
          Real.exp (-(∑ i, Real.exp (u i))) := by
    intro k
    rw [neg_add, Real.exp_add, mul_assoc]
  rw [hmul n, hmul (n + 1), hmul (n + 2)]
  calc
    Real.exp (-((n : ℝ) * (x * Real.exp (-(∑ i, u i))))) * Real.exp (-(∑ i, Real.exp (u i))) -
      2 * (Real.exp (-(((n + 1 : ℕ) : ℝ) * (x * Real.exp (-(∑ i, u i))))) *
        Real.exp (-(∑ i, Real.exp (u i)))) +
      Real.exp (-(((n + 2 : ℕ) : ℝ) * (x * Real.exp (-(∑ i, u i))))) *
        Real.exp (-(∑ i, Real.exp (u i)))
      = (Real.exp (-((n : ℝ) * (x * Real.exp (-(∑ i, u i))))) -
          2 * Real.exp (-(((n + 1 : ℕ) : ℝ) * (x * Real.exp (-(∑ i, u i))))) +
          Real.exp (-(((n + 2 : ℕ) : ℝ) * (x * Real.exp (-(∑ i, u i)))))) *
          Real.exp (-(∑ i, Real.exp (u i))) := by ring
    _ = _ := by rw [hA]

lemma Δ2W_nonneg (m n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) : 0 ≤ Δ2W m n x := by
  rw [Δ2W_eq_integral m n hn hx]
  exact integral_nonneg fun u ↦ by positivity

lemma Δ2W_le_W (m n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    Δ2W m n x ≤ W m ((n : ℝ) * x) := by
  unfold Δ2W
  have h1 : 0 < ((n + 1 : ℕ) : ℝ) * x := mul_pos (by positivity) hx
  have h2 : 0 < ((n + 2 : ℕ) : ℝ) * x := mul_pos (by positivity) hx
  have hle : ((n + 1 : ℕ) : ℝ) * x ≤ ((n + 2 : ℕ) : ℝ) * x := by
    gcongr; norm_cast
  have hant : W m (((n + 2 : ℕ) : ℝ) * x) ≤ W m (((n + 1 : ℕ) : ℝ) * x) :=
    W_antitoneOn m h1 h2 hle
  have hnn : 0 ≤ W m (((n + 1 : ℕ) : ℝ) * x) := W_nonneg m _
  linarith

private lemma integrableOn_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(c * x))) (Ioi 0) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Ioi 0) := by
    simpa only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one] using
      Real.GammaIntegral_convergent zero_lt_one
  exact (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ ↦ Real.exp (-y)) 0 hc).mpr
    (by simpa only [mul_zero] using h1)

private lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(c * x)) = c⁻¹ := by
  have h1 : ∫ y in Ioi (0 : ℝ), Real.exp (-y) = 1 := by
    have hG := Real.Gamma_eq_integral zero_lt_one
    rw [Real.Gamma_one] at hG
    simpa only [show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one] using hG.symm
  have hscale := integral_comp_mul_left_Ioi (fun y : ℝ ↦ Real.exp (-y)) 0 hc
  simpa only [mul_zero, smul_eq_mul, h1, mul_one] using hscale

lemma Δ2W_lintegral (m n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Δ2W m n x) =
      ENNReal.ofReal (2 / ((n : ℝ) * (n + 1) * (n + 2))) := by
  let g (x : ℝ) (u : Fin m → ℝ) : ℝ :=
    Real.exp (-((n : ℝ) * (x * Real.exp (-(∑ i, u i))))) *
      (1 - Real.exp (-(x * Real.exp (-(∑ i, u i))))) ^ 2 *
      Real.exp (-(∑ i, Real.exp (u i)))
  have hg_nonneg (x : ℝ) (u : Fin m → ℝ) : 0 ≤ g x u := by
    dsimp [g]; positivity
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable (fun p : ℝ × (Fin m → ℝ) ↦ g p.1 p.2)
    dsimp [g]
    fun_prop
  have hstep1 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Δ2W m n x) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u : Fin m → ℝ, ENNReal.ofReal (g x u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Δ2W_eq_integral m n hn hx]
    have hnx : 0 < (n : ℝ) * x := mul_pos (by exact_mod_cast hn) hx
    have hi : Integrable (g x) := by
      refine (inner_integrable m hnx).mono' (by dsimp [g]; fun_prop) (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (hg_nonneg x u)]
      have he1 : Real.exp (-(x * Real.exp (-(∑ i, u i)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := Real.exp_pos (-(∑ i, u i)); nlinarith)
      have he0 : 0 ≤ Real.exp (-(x * Real.exp (-(∑ i, u i)))) := (Real.exp_pos _).le
      have hsq : (1 - Real.exp (-(x * Real.exp (-(∑ i, u i))))) ^ 2 ≤ 1 := by nlinarith
      calc
        g x u ≤ Real.exp (-((n : ℝ) * (x * Real.exp (-(∑ i, u i))))) * 1 *
            Real.exp (-(∑ i, Real.exp (u i))) := by
          dsimp [g]; gcongr
        _ = Real.exp (-(((n : ℝ) * x) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) := by
          rw [mul_one, ← Real.exp_add, neg_add, mul_assoc]
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u ↦ hg_nonneg x u)]
  rw [hstep1]
  rw [lintegral_lintegral_swap (hg_meas.ennreal_ofReal.aemeasurable)]
  have hinner : ∀ u : Fin m → ℝ,
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x u) =
        ENNReal.ofReal (2 / ((n : ℝ) * (n + 1) * (n + 2))) *
          ENNReal.ofReal (Real.exp (1 * (∑ i, u i) - ∑ i, Real.exp (u i))) := by
    intro u
    let A := Real.exp (-(∑ i, u i))
    let B := Real.exp (-(∑ i, Real.exp (u i)))
    have hA : 0 < A := Real.exp_pos _
    have hc0 : 0 < (n : ℝ) * A := mul_pos (by exact_mod_cast hn) hA
    have hc1 : 0 < ((n + 1 : ℕ) : ℝ) * A := mul_pos (by positivity) hA
    have hc2 : 0 < ((n + 2 : ℕ) : ℝ) * A := mul_pos (by positivity) hA
    have hi0 := integrableOn_Ioi_exp_neg_mul hc0
    have hi1 := integrableOn_Ioi_exp_neg_mul hc1
    have hi2 := integrableOn_Ioi_exp_neg_mul hc2
    have hi01 : IntegrableOn (fun x : ℝ ↦
        Real.exp (-((n : ℝ) * A * x)) - 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) * A * x))) (Ioi 0) :=
      hi0.sub (hi1.const_mul 2)
    have hge : ∀ x : ℝ, g x u =
        B * (Real.exp (-((n : ℝ) * A * x)) - 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) * A * x)) +
          Real.exp (-(((n + 2 : ℕ) : ℝ) * A * x))) := by
      intro x
      have h1 := exp_second_diff_eq n (x * A)
      dsimp only [g, A, B]
      rw [show (n : ℝ) * A * x = (n : ℝ) * (x * A) by ring,
          show ((n + 1 : ℕ) : ℝ) * A * x = ((n + 1 : ℕ) : ℝ) * (x * A) by ring,
          show ((n + 2 : ℕ) : ℝ) * A * x = ((n + 2 : ℕ) : ℝ) * (x * A) by ring]
      rw [h1]; ring
    have hg_int : IntegrableOn (fun x : ℝ ↦ g x u) (Ioi 0) := by
      simp_rw [hge]
      exact (hi01.add hi2).const_mul B
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun x ↦ hg_nonneg x u)]
    have hval : ∫ x in Ioi (0 : ℝ), g x u =
        (2 / ((n : ℝ) * (n + 1) * (n + 2))) *
          Real.exp (1 * (∑ i, u i) - ∑ i, Real.exp (u i)) := by
      simp_rw [hge]
      rw [integral_const_mul,
          integral_add hi01 hi2,
          integral_sub hi0 (hi1.const_mul 2),
          integral_const_mul 2,
          integral_Ioi_exp_neg_mul hc0,
          integral_Ioi_exp_neg_mul hc1,
          integral_Ioi_exp_neg_mul hc2]
      have hBA : B * A⁻¹ = Real.exp (1 * (∑ i, u i) - ∑ i, Real.exp (u i)) := by
        dsimp only [A, B]
        rw [one_mul, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg, inv_inv, mul_comm]
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      calc
        B * (((n : ℝ) * A)⁻¹ - 2 * (((n + 1 : ℕ) : ℝ) * A)⁻¹ + (((n + 2 : ℕ) : ℝ) * A)⁻¹)
          = (B * A⁻¹) * ((n : ℝ)⁻¹ - 2 * ((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 2)⁻¹) := by
            push_cast; field_simp [hA.ne', hn0, hn1, hn2]
        _ = (2 / ((n : ℝ) * (n + 1) * (n + 2))) * (B * A⁻¹) := by
            field_simp [hn0, hn1, hn2]; ring
        _ = _ := by rw [hBA]
    rw [hval, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hinner]
  rw [lintegral_const_mul _ (by fun_prop)]
  have henv := log_gamma_env m zero_lt_one
  rw [← ofReal_integral_eq_lintegral_ofReal henv.1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      henv.2, Real.Gamma_one, one_pow, ENNReal.ofReal_one, mul_one]

theorem twice_summed_integrableOn (m : ℕ) {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS2 : Summable (fun n : ℕ ↦ ‖S2 a n‖ / ((n : ℝ) * (n + 1) * (n + 2)))) :
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (W m ((n : ℝ) * x) : ℂ)) (Ioi 0) := by
  have hS2_tendsto : Tendsto (fun n : ℕ ↦ ‖S2 a n‖ / ((n : ℝ) * (n + 1) * (n + 2)))
      atTop (𝓝 0) := hS2.tendsto_atTop_zero
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → ‖S2 a n‖ ≤ M * (n : ℝ) ^ 3 := by
    have hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖S2 a n‖ / ((n : ℝ) * (n + 1) * (n + 2)) ≤ C := by
      have hb := hS2_tendsto.bddAbove_range
      obtain ⟨C, hC⟩ := hb
      exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨max C 0 * 6, by positivity, fun n hn ↦ ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hden : (0 : ℝ) < (n : ℝ) * (n + 1) * (n + 2) := by positivity
    have h1 : ‖S2 a n‖ ≤ max C 0 * ((n : ℝ) * (n + 1) * (n + 2)) := by
      have := (div_le_iff₀ hden).mp ((hC n).trans (le_max_left C 0))
      linarith
    have hpoly : (n : ℝ) * (n + 1) * (n + 2) ≤ 6 * (n : ℝ) ^ 3 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hp1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
      have hp2 : (n : ℝ) + 2 ≤ 3 * n := by linarith
      calc
        (n : ℝ) * (n + 1) * (n + 2) ≤ (n : ℝ) * (2 * n) * (3 * n) := by gcongr
        _ = 6 * (n : ℝ) ^ 3 := by ring
    calc
      ‖S2 a n‖ ≤ max C 0 * ((n : ℝ) * (n + 1) * (n + 2)) := h1
      _ ≤ max C 0 * (6 * (n : ℝ) ^ 3) := by gcongr
      _ = max C 0 * 6 * (n : ℝ) ^ 3 := by ring
  have hM_all : ∀ n : ℕ, ‖S2 a n‖ ≤ M * (n : ℝ) ^ 3 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [S2_zero]
    · exact hM n hn
  have hS1_bound : ∀ n : ℕ, ‖S1 a n‖ ≤ 2 * M * (n : ℝ) ^ 3 := by
    intro n
    cases n with
    | zero => simp [S1_zero]
    | succ k =>
      rw [S1_eq_sub_S2 a k]
      calc
        ‖S2 a (k + 1) - S2 a k‖ ≤ ‖S2 a (k + 1)‖ + ‖S2 a k‖ := norm_sub_le _ _
        _ ≤ M * ((k + 1 : ℕ) : ℝ) ^ 3 + M * (k : ℝ) ^ 3 := add_le_add (hM_all _) (hM_all _)
        _ ≤ M * ((k + 1 : ℕ) : ℝ) ^ 3 + M * ((k + 1 : ℕ) : ℝ) ^ 3 := by
          gcongr; omega
        _ = 2 * M * ((k + 1 : ℕ) : ℝ) ^ 3 := by ring
  have ha_bound : ∀ n : ℕ, ‖a n‖ ≤ 4 * M * (n : ℝ) ^ 3 := by
    intro n
    cases n with
    | zero => simp [ha0]
    | succ k =>
      rw [a_eq_sub_S1 a k]
      calc
        ‖S1 a (k + 1) - S1 a k‖ ≤ ‖S1 a (k + 1)‖ + ‖S1 a k‖ := norm_sub_le _ _
        _ ≤ 2 * M * ((k + 1 : ℕ) : ℝ) ^ 3 + 2 * M * (k : ℝ) ^ 3 :=
          add_le_add (hS1_bound _) (hS1_bound _)
        _ ≤ 2 * M * ((k + 1 : ℕ) : ℝ) ^ 3 + 2 * M * ((k + 1 : ℕ) : ℝ) ^ 3 := by
          gcongr; omega
        _ = 4 * M * ((k + 1 : ℕ) : ℝ) ^ 3 := by ring
  let C5 : ℝ := (Nat.factorial 5 : ℝ) * (Real.Gamma 5) ^ m
  have hC5_nonneg : 0 ≤ C5 := by
    dsimp [C5]
    have : 0 < Real.Gamma 5 := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hW5 : ∀ {y : ℝ}, 0 < y → W m y ≤ C5 / y ^ 5 := fun hy ↦
    W_le_pow m 5 (by norm_num) hy
  have hinv_sq : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
    simp [one_div]
  have hsum_S2_pt : ∀ x ∈ Ioi (0 : ℝ), Summable (fun n : ℕ ↦ S2 a n * (Δ2W m n x : ℂ)) := by
    intro x hx
    have hx' : 0 < x := hx
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (M * C5 / x ^ 5) * (1 / (n : ℝ) ^ 2))
      (hinv_sq.mul_left _) fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [S2_zero]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Δ2W_nonneg m n hn hx')]
      calc
        ‖S2 a n‖ * Δ2W m n x
          ≤ (M * (n : ℝ) ^ 3) * (C5 / ((n : ℝ) * x) ^ 5) :=
            mul_le_mul (hM_all n) ((Δ2W_le_W m n hn hx').trans (hW5 (mul_pos hn' hx')))
              (Δ2W_nonneg m n hn hx') (by positivity)
        _ = (M * C5 / x ^ 5) * (1 / (n : ℝ) ^ 2) := by
            field_simp [hn'.ne', hx'.ne']
  have hptwise : ∀ x ∈ Ioi (0 : ℝ),
      (∑' n : ℕ, a n * (W m ((n : ℝ) * x) : ℂ)) =
        ∑' n : ℕ, S2 a n * (Δ2W m n x : ℂ) := by
    intro x hx
    have hx' : 0 < x := hx
    have hsum_a : Summable (fun n : ℕ ↦ a n * (W m ((n : ℝ) * x) : ℂ)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (4 * M * C5 / x ^ 5) * (1 / (n : ℝ) ^ 2))
        (hinv_sq.mul_left _) fun n ↦ ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ha0]
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W_nonneg m _)]
        calc
          ‖a n‖ * W m ((n : ℝ) * x)
            ≤ (4 * M * (n : ℝ) ^ 3) * (C5 / ((n : ℝ) * x) ^ 5) :=
              mul_le_mul (ha_bound n) (hW5 (mul_pos hn' hx')) (W_nonneg m _) (by positivity)
          _ = (4 * M * C5 / x ^ 5) * (1 / (n : ℝ) ^ 2) := by
              field_simp [hn'.ne', hx'.ne']
    have hsum_S2 : Summable (fun n : ℕ ↦ S2 a n * (Δ2W m n x : ℂ)) := hsum_S2_pt x hx
    have hL : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n * (W m ((n : ℝ) * x) : ℂ))
        atTop (𝓝 (∑' n : ℕ, a n * (W m ((n : ℝ) * x) : ℂ))) := by
      have h0 := hsum_a.hasSum.tendsto_sum_nat
      have heq : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, a n * (W m ((n : ℝ) * x) : ℂ) =
          ∑ n ∈ Finset.range (N + 1), a n * (W m ((n : ℝ) * x) : ℂ) := by
        intro N
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]
        have hI : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := rfl
        simp [ha0, hI]
      simp_rw [heq]
      exact h0.comp (tendsto_add_atTop_nat 1)
    have hR_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 (N - 2), S2 a n * (Δ2W m n x : ℂ))
        atTop (𝓝 (∑' n : ℕ, S2 a n * (Δ2W m n x : ℂ))) := by
      have h0 := hsum_S2.hasSum.tendsto_sum_nat
      have heq : ∀ K : ℕ, ∑ n ∈ Finset.Icc 1 K, S2 a n * (Δ2W m n x : ℂ) =
          ∑ n ∈ Finset.range (K + 1), S2 a n * (Δ2W m n x : ℂ) := by
        intro K
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K)]
        have hI : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := rfl
        simp [S2_zero, hI]
      simp_rw [heq]
      exact h0.comp ((tendsto_add_atTop_nat 1).comp (tendsto_sub_atTop_nat 2))
    have hB1 : Tendsto (fun N : ℕ ↦ S1 a N * (W m ((N : ℝ) * x) : ℂ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ ↦ (2 * M * C5 / x ^ 5) * (1 / (N : ℝ) ^ 2)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W_nonneg m _)]
        calc
          ‖S1 a N‖ * W m ((N : ℝ) * x)
            ≤ (2 * M * (N : ℝ) ^ 3) * (C5 / ((N : ℝ) * x) ^ 5) :=
              mul_le_mul (hS1_bound N) (hW5 (mul_pos hN' hx')) (W_nonneg m _) (by positivity)
          _ = (2 * M * C5 / x ^ 5) * (1 / (N : ℝ) ^ 2) := by
              field_simp [hN'.ne', hx'.ne']
      · simpa using hinv_sq.tendsto_atTop_zero.const_mul (2 * M * C5 / x ^ 5)
    have hB2 : Tendsto (fun N : ℕ ↦
        S2 a (N - 1) * ((W m (((N - 1 : ℕ) : ℝ) * x) : ℂ) - (W m ((N : ℝ) * x) : ℂ)))
        atTop (𝓝 0) := by
      have hinv1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
        exact h.comp (tendsto_sub_atTop_nat 1)
      refine squeeze_zero_norm'
        (a := fun N : ℕ ↦ (M * C5 / x ^ 5) * (1 / ((N - 1 : ℕ) : ℝ))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with N hN
        have hN1 : 1 ≤ N - 1 := by omega
        have hN1' : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast hN1
        have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hdiff_nn : 0 ≤ W m (((N - 1 : ℕ) : ℝ) * x) - W m ((N : ℝ) * x) := by
          have hle : ((N - 1 : ℕ) : ℝ) * x ≤ (N : ℝ) * x := by
            gcongr; omega
          linarith [W_antitoneOn m (mul_pos hN1' hx') (mul_pos hN' hx') hle]
        rw [← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
        have hdiff_le : W m (((N - 1 : ℕ) : ℝ) * x) - W m ((N : ℝ) * x) ≤
            W m (((N - 1 : ℕ) : ℝ) * x) := by
          linarith [W_nonneg m ((N : ℝ) * x)]
        calc
          ‖S2 a (N - 1)‖ * (W m (((N - 1 : ℕ) : ℝ) * x) - W m ((N : ℝ) * x))
            ≤ (M * ((N - 1 : ℕ) : ℝ) ^ 3) * (C5 / (((N - 1 : ℕ) : ℝ) * x) ^ 5) :=
              mul_le_mul (hM_all (N - 1)) (hdiff_le.trans (hW5 (mul_pos hN1' hx')))
                hdiff_nn (by positivity)
          _ = (M * C5 / x ^ 5) * (1 / ((N - 1 : ℕ) : ℝ) ^ 2) := by
              field_simp [hN1'.ne', hx'.ne']
          _ ≤ (M * C5 / x ^ 5) * (1 / ((N - 1 : ℕ) : ℝ)) := by
              have hge1 : (1 : ℝ) ≤ (N - 1 : ℕ) := by exact_mod_cast hN1
              gcongr
              nlinarith
      · simpa using hinv1.const_mul (M * C5 / x ^ 5)
    have hR : Tendsto (fun N : ℕ ↦
        S1 a N * (W m ((N : ℝ) * x) : ℂ) +
          S2 a (N - 1) * ((W m (((N - 1 : ℕ) : ℝ) * x) : ℂ) - (W m ((N : ℝ) * x) : ℂ)) +
          ∑ n ∈ Finset.Icc 1 (N - 2), S2 a n * (Δ2W m n x : ℂ))
        atTop (𝓝 (∑' n : ℕ, S2 a n * (Δ2W m n x : ℂ))) := by
      simpa using (hB1.add hB2).add hR_sum
    have hev : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n * (W m ((n : ℝ) * x) : ℂ)) =ᶠ[atTop]
        (fun N : ℕ ↦
          S1 a N * (W m ((N : ℝ) * x) : ℂ) +
            S2 a (N - 1) * ((W m (((N - 1 : ℕ) : ℝ) * x) : ℂ) - (W m ((N : ℝ) * x) : ℂ)) +
            ∑ n ∈ Finset.Icc 1 (N - 2), S2 a n * (Δ2W m n x : ℂ)) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hsbp := twice_summation_by_parts_finset a (fun n ↦ (W m ((n : ℝ) * x) : ℂ)) N hN
      refine hsbp.trans ?_
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      unfold Δ2W
      push_cast
      ring
    exact tendsto_nhds_unique (hL.congr' hev) hR
  have hcTerm : ∀ n : ℕ,
      AEStronglyMeasurable (fun x : ℝ ↦ S2 a n * (Δ2W m n x : ℂ)) (volume.restrict (Ioi 0)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [S2_zero, aestronglyMeasurable_const]
    · have hcW : ∀ k : ℕ, 1 ≤ k → ContinuousOn (fun x : ℝ ↦ W m ((k : ℝ) * x)) (Ioi 0) := by
        intro k hk
        exact (W_continuousOn m).comp (by fun_prop) fun x hx ↦
          mul_pos (Nat.cast_pos.mpr (show 0 < k by omega)) (show 0 < x from hx)
      have hcΔ : ContinuousOn (fun x : ℝ ↦ Δ2W m n x) (Ioi 0) := by
        unfold Δ2W
        exact ((hcW n hn).sub ((hcW (n + 1) (by omega)).const_mul 2)).add
          (hcW (n + 2) (by omega))
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcΔ)).aestronglyMeasurable
        measurableSet_Ioi
  have hInt_tsum : IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, S2 a n * (Δ2W m n x : ℂ)) (Ioi 0) := by
    refine ⟨?_, ?_⟩
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N (x : ℝ) ↦ ∑ n ∈ Finset.range N, S2 a n * (Δ2W m n x : ℂ))
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hcTerm n) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hsum_S2_pt x hx).hasSum.tendsto_sum_nat
    · unfold HasFiniteIntegral
      have hle_lint : ∫⁻ x in Ioi (0 : ℝ), ‖∑' n : ℕ, S2 a n * (Δ2W m n x : ℂ)‖ₑ ≤
          ∑' n : ℕ, ∫⁻ x in Ioi (0 : ℝ), ‖S2 a n * (Δ2W m n x : ℂ)‖ₑ := by
        calc
          ∫⁻ x in Ioi (0 : ℝ), ‖∑' n : ℕ, S2 a n * (Δ2W m n x : ℂ)‖ₑ
            ≤ ∫⁻ x in Ioi (0 : ℝ), ∑' n : ℕ, ‖S2 a n * (Δ2W m n x : ℂ)‖ₑ :=
              lintegral_mono fun x ↦ enorm_tsum_le_tsum_enorm
          _ = ∑' n : ℕ, ∫⁻ x in Ioi (0 : ℝ), ‖S2 a n * (Δ2W m n x : ℂ)‖ₑ :=
              lintegral_tsum fun n ↦ (hcTerm n).enorm
      have hterm : ∀ n : ℕ,
          ∫⁻ x in Ioi (0 : ℝ), ‖S2 a n * (Δ2W m n x : ℂ)‖ₑ =
            ENNReal.ofReal (2 * (‖S2 a n‖ / ((n : ℝ) * (n + 1) * (n + 2)))) := by
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [S2_zero]
        · have hcW : ∀ k : ℕ, 1 ≤ k → ContinuousOn (fun x : ℝ ↦ W m ((k : ℝ) * x)) (Ioi 0) := by
            intro k hk
            exact (W_continuousOn m).comp (by fun_prop) fun x hx ↦
              mul_pos (Nat.cast_pos.mpr (show 0 < k by omega)) (show 0 < x from hx)
          have hcΔ : ContinuousOn (fun x : ℝ ↦ Δ2W m n x) (Ioi 0) := by
            unfold Δ2W
            exact ((hcW n hn).sub ((hcW (n + 1) (by omega)).const_mul 2)).add
              (hcW (n + 2) (by omega))
          have hcongr : ∫⁻ x in Ioi (0 : ℝ), ‖S2 a n * (Δ2W m n x : ℂ)‖ₑ =
              ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ‖S2 a n‖ * ENNReal.ofReal (Δ2W m n x) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
            rw [← ofReal_norm, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Δ2W_nonneg m n hn hx), ENNReal.ofReal_mul (norm_nonneg _)]
          rw [hcongr, lintegral_const_mul'' _ ((hcΔ.aemeasurable measurableSet_Ioi).ennreal_ofReal),
              Δ2W_lintegral m n hn, ← ENNReal.ofReal_mul (norm_nonneg _)]
          congr 1; ring
      refine lt_of_le_of_lt hle_lint ?_
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hS2.mul_left 2)]
      exact ENNReal.ofReal_lt_top
  refine hInt_tsum.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (hptwise x hx).symm

theorem twice_summed_integrableOn_Ioc (m : ℕ) {a : ℕ → ℂ} (ha0 : a 0 = 0)
    (hS2 : Summable (fun n : ℕ ↦ ‖S2 a n‖ / ((n : ℝ) * (n + 1) * (n + 2)))) :
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (W m ((n : ℝ) * x) : ℂ)) (Ioc 0 1) :=
  (twice_summed_integrableOn m ha0 hS2).mono_set Ioc_subset_Ioi_self

end TwiceSummedCriterion

#print axioms TwiceSummedCriterion.twice_summed_integrableOn_Ioc
