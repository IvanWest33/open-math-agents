import OMAStatements.S_mo_235621

open Polynomial OMA.S_mo_235621

namespace OMA.P_mo_235621

private abbrev V : Type := ∀ n : ℕ, Fin (2 * n + 1) → ℚ

private def T : V →ₗ[ℚ] V where
  toFun v n i :=
    if h : 0 < (i : ℕ) then v n ⟨(i : ℕ) - 1, by omega⟩ else 0
  map_add' v w := by
    funext n i
    by_cases h : 0 < (i : ℕ)
    · simp only [Pi.add_apply, dif_pos h]
    · simp only [Pi.add_apply, dif_neg h, add_zero]
  map_smul' r v := by
    funext n i
    by_cases h : 0 < (i : ℕ)
    · simp only [Pi.smul_apply, RingHom.id_apply, dif_pos h]
    · simp only [Pi.smul_apply, RingHom.id_apply, dif_neg h, smul_zero]

private lemma T_pow_apply : ∀ (k : ℕ) (v : V) (n : ℕ) (i : Fin (2 * n + 1)),
    ((T ^ k) v) n i = if h : k ≤ (i : ℕ) then v n ⟨(i : ℕ) - k, by omega⟩ else 0
  | 0, v, n, i => by
    simp
  | k + 1, v, n, i => by
    rw [pow_succ', Module.End.mul_apply]
    change (if h : 0 < (i : ℕ) then ((T ^ k) v) n ⟨(i : ℕ) - 1, by omega⟩ else 0) = _
    by_cases h1 : 0 < (i : ℕ)
    · rw [dif_pos h1, T_pow_apply k v n ⟨(i : ℕ) - 1, by omega⟩]
      by_cases h2 : k + 1 ≤ (i : ℕ)
      · have h2' : k ≤ (i : ℕ) - 1 := by omega
        rw [dif_pos h2', dif_pos h2]
        congr 1
        ext
        simp only
        omega
      · have h2' : ¬ (k ≤ (i : ℕ) - 1) := by omega
        rw [dif_neg h2', dif_neg h2]
    · have h2 : ¬ (k + 1 ≤ (i : ℕ)) := by omega
      rw [dif_neg h1, dif_neg h2]

private lemma T_pow_eq_zero_of_ge {k n : ℕ} (hk : 2 * n + 1 ≤ k) (v : V) :
    ((T ^ k) v) n = 0 := by
  funext i
  rw [T_pow_apply]
  have hi : ¬ (k ≤ (i : ℕ)) := by omega
  rw [dif_neg hi]
  rfl

private def u : V := fun n i => if (i : ℕ) = n then 1 else 0

private def w (m : ℕ) : V := fun n i => if m ≤ n ∧ (i : ℕ) = n - m then 1 else 0

private lemma u_not_mem_torsion :
    Module.AEval'.of T u ∉ Submodule.torsion ℚ[X] (Module.AEval' T) := by
  intro htors
  rw [Submodule.mem_torsion_iff] at htors
  obtain ⟨⟨p, hp_nzd⟩, hp_eq⟩ := htors
  have hp_ne : p ≠ 0 := nonZeroDivisors.ne_zero hp_nzd
  have hzero : aeval T p u = 0 := by
    have h1 := congrArg (Module.AEval'.of T).symm hp_eq
    simp only [map_zero] at h1
    exact h1
  let r : ℕ := p.natDegree
  have heval : (aeval T p u) r ⟨2 * r, by omega⟩ = p.coeff r := by
    rw [Polynomial.aeval_eq_sum_range]
    have hsum_apply :
        ((∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • T ^ k) u) r ⟨2 * r, by omega⟩ =
          ∑ k ∈ Finset.range (p.natDegree + 1),
            p.coeff k * ((T ^ k) u r ⟨2 * r, by omega⟩) := by
      simp [LinearMap.sum_apply, Finset.sum_apply]
    rw [hsum_apply]
    have hterm : ∀ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * ((T ^ k) u r ⟨2 * r, by omega⟩) = if k = r then p.coeff k else 0 := by
      intro k _
      rw [T_pow_apply]
      by_cases hkr : k = r
      · subst hkr
        have hle : r ≤ 2 * r := by omega
        rw [dif_pos hle]
        simp only [u]
        have hsub : 2 * r - r = r := by omega
        simp [hsub]
      · rw [if_neg hkr]
        by_cases hle : k ≤ 2 * r
        · rw [dif_pos hle]
          simp only [u]
          have hne : 2 * r - k ≠ r := by omega
          simp [hne]
        · rw [dif_neg hle, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [r]
  rw [hzero] at heval
  have hlc : p.coeff r ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  exact hlc heval.symm

private lemma u_sub_X_pow_w_mem_torsion (m : ℕ) :
    Module.AEval'.of T u - (X ^ m : ℚ[X]) • Module.AEval'.of T (w m) ∈
      Submodule.torsion ℚ[X] (Module.AEval' T) := by
  rw [Submodule.mem_torsion_iff]
  have hne : (X ^ (2 * m) : ℚ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  refine ⟨⟨X ^ (2 * m), mem_nonZeroDivisors_of_ne_zero hne⟩, ?_⟩
  change (X ^ (2 * m) : ℚ[X]) •
      (Module.AEval'.of T u - (X ^ m : ℚ[X]) • Module.AEval'.of T (w m)) = 0
  rw [Module.AEval'.X_pow_smul_of, ← map_sub, Module.AEval'.X_pow_smul_of]
  have hdiff : ((T ^ (2 * m)) (u - (T ^ m) (w m))) = 0 := by
    funext n i
    by_cases hnm : m ≤ n
    · rw [T_pow_apply]
      by_cases hle : 2 * m ≤ (i : ℕ)
      · rw [dif_pos hle]
        change u n ⟨(i : ℕ) - 2 * m, by omega⟩ -
            ((T ^ m) (w m)) n ⟨(i : ℕ) - 2 * m, by omega⟩ = 0
        rw [T_pow_apply]
        simp only [u, w]
        by_cases h1 : (i : ℕ) - 2 * m = n
        · have hmle : m ≤ (i : ℕ) - 2 * m := by omega
          rw [if_pos h1, dif_pos hmle]
          have h2 : m ≤ n ∧ (i : ℕ) - 2 * m - m = n - m := ⟨hnm, by omega⟩
          rw [if_pos h2, sub_self]
        · rw [if_neg h1]
          by_cases hmle : m ≤ (i : ℕ) - 2 * m
          · rw [dif_pos hmle]
            have h2 : ¬ (m ≤ n ∧ (i : ℕ) - 2 * m - m = n - m) := by omega
            rw [if_neg h2, sub_self]
          · rw [dif_neg hmle, sub_self]
      · rw [dif_neg hle]
        rfl
    · have hge : 2 * n + 1 ≤ 2 * m := by omega
      have hz := T_pow_eq_zero_of_ge hge (u - (T ^ m) (w m))
      exact congrFun hz i
  change Module.AEval'.of T ((T ^ (2 * m)) (u - (T ^ m) (w m))) = 0
  rw [hdiff, map_zero]

private lemma not_torsionIsDirectFactor_T : ¬ TorsionIsDirectFactor T := by
  rintro ⟨C, hcompl⟩
  let TSub : Submodule ℚ[X] (Module.AEval' T) := Submodule.torsion ℚ[X] (Module.AEval' T)
  have htop : TSub ⊔ C = ⊤ := hcompl.sup_eq_top
  have hbot : TSub ⊓ C = ⊥ := hcompl.inf_eq_bot
  have hu_mem : Module.AEval'.of T u ∈ TSub ⊔ C := by rw [htop]; trivial
  rw [Submodule.mem_sup] at hu_mem
  obtain ⟨t, ht, c, hc, htc⟩ := hu_mem
  have hc_ne : c ≠ 0 := by
    intro hc0
    subst hc0
    rw [add_zero] at htc
    rw [htc] at ht
    exact u_not_mem_torsion ht
  have hdiv : ∀ m : ℕ, ∃ c' ∈ C, c = (X ^ m : ℚ[X]) • c' := by
    intro m
    have hw_mem : Module.AEval'.of T (w m) ∈ TSub ⊔ C := by rw [htop]; trivial
    rw [Submodule.mem_sup] at hw_mem
    obtain ⟨tm, htm, cm, hcm, hwm⟩ := hw_mem
    have h1 : Module.AEval'.of T u - (X ^ m : ℚ[X]) • Module.AEval'.of T (w m) ∈ TSub :=
      u_sub_X_pow_w_mem_torsion m
    have h2 : t - (X ^ m : ℚ[X]) • tm ∈ TSub :=
      TSub.sub_mem ht (TSub.smul_mem _ htm)
    have hdiff_eq : c - (X ^ m : ℚ[X]) • cm =
        (Module.AEval'.of T u - (X ^ m : ℚ[X]) • Module.AEval'.of T (w m)) -
          (t - (X ^ m : ℚ[X]) • tm) := by
      rw [← htc, ← hwm, smul_add]
      abel
    have hmemT : c - (X ^ m : ℚ[X]) • cm ∈ TSub := by
      rw [hdiff_eq]
      exact TSub.sub_mem h1 h2
    have hmemC : c - (X ^ m : ℚ[X]) • cm ∈ C :=
      C.sub_mem hc (C.smul_mem _ hcm)
    have hmemBot : c - (X ^ m : ℚ[X]) • cm ∈ (⊥ : Submodule ℚ[X] (Module.AEval' T)) := by
      rw [← hbot]
      exact ⟨hmemT, hmemC⟩
    rw [Submodule.mem_bot] at hmemBot
    exact ⟨cm, hcm, sub_eq_zero.mp hmemBot⟩
  let v₀ : V := (Module.AEval'.of T).symm c
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    apply hc_ne
    have := congrArg (Module.AEval'.of T) h0
    simpa [v₀] using this
  have hex : ∃ n₀ : ℕ, v₀ n₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv₀_ne (funext h)
  obtain ⟨n₀, hn₀⟩ := hex
  obtain ⟨c', _, hc'⟩ := hdiv (2 * n₀ + 1)
  have hv₀_eq : v₀ = (T ^ (2 * n₀ + 1)) ((Module.AEval'.of T).symm c') := by
    have h1 := congrArg (Module.AEval'.of T).symm hc'
    have h2 : (Module.AEval'.of T).symm ((X ^ (2 * n₀ + 1) : ℚ[X]) • c') =
        (T ^ (2 * n₀ + 1)) ((Module.AEval'.of T).symm c') := by
      rw [Module.AEval.of_symm_smul, map_pow, aeval_X]
      rfl
    exact h1.trans h2
  have hz : v₀ n₀ = 0 := by
    rw [hv₀_eq]
    exact T_pow_eq_zero_of_ge le_rfl _
  exact hn₀ hz

private lemma torsionIsDirectFactor_of_free {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V)
    (hfree : Module.Free F[X] (Module.AEval' T ⧸ Submodule.torsion F[X] (Module.AEval' T))) :
    TorsionIsDirectFactor T := by
  let TSub : Submodule F[X] (Module.AEval' T) := Submodule.torsion F[X] (Module.AEval' T)
  have : Module.Projective F[X] (Module.AEval' T ⧸ TSub) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property TSub.mkQ LinearMap.id TSub.mkQ_surjective
  refine ⟨LinearMap.range s, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hxT ⟨q, rfl⟩
    have hq0 : TSub.mkQ (s q) = 0 := (Submodule.Quotient.mk_eq_zero TSub).mpr hxT
    have hsec : TSub.mkQ (s q) = q := LinearMap.congr_fun hs q
    rw [hsec] at hq0
    subst hq0
    exact map_zero s
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨x - s (TSub.mkQ x), ?_, s (TSub.mkQ x), ⟨TSub.mkQ x, rfl⟩, sub_add_cancel _ _⟩
    rw [← Submodule.Quotient.mk_eq_zero TSub]
    change TSub.mkQ (x - s (TSub.mkQ x)) = 0
    rw [map_sub]
    have hsec : TSub.mkQ (s (TSub.mkQ x)) = TSub.mkQ x := LinearMap.congr_fun hs (TSub.mkQ x)
    rw [hsec, sub_self]

end OMA.P_mo_235621

open OMA.P_mo_235621 in
theorem OMA.solution : type_of% @OMA.S_mo_235621.main :=
  ⟨⟨ℚ, V, inferInstance, inferInstance, inferInstance, inferInstance, T,
      not_torsionIsDirectFactor_T⟩,
    fun _ _ _ _ _ T hfree => torsionIsDirectFactor_of_free T hfree⟩
