import OMAStatements.S_mo_314403

open OMA.S_mo_314403

namespace OMA.P_mo_314403

private lemma cpow_half_sq (r : ℝ) : (((r : ℂ) ^ (1 / 2 : ℂ)) ^ 2) = (r : ℂ) := by
  by_cases hr : r = 0
  · subst hr
    simp
  · rw [sq, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr)]
    norm_num

private lemma Q_eq_of_I_eq {n : ℕ} {c : ℝ} {u v x y : Fin (n + 1) → ℝ}
    (h : I n c u v = I n c x y) : Q n c (u - v) = Q n c (x - y) := by
  have hsq := congrArg (fun z : ℂ => z ^ 2) h
  simp only [I] at hsq
  rw [cpow_half_sq, cpow_half_sq] at hsq
  exact Complex.ofReal_injective hsq

private def B (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) -
    c ^ 2 * (u (Fin.last n) * v (Fin.last n))

private lemma B_add_left (n : ℕ) (c : ℝ) (u v w : Fin (n + 1) → ℝ) :
    B n c (u + v) w = B n c u w + B n c v w := by
  simp only [B, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma B_smul_left (n : ℕ) (c : ℝ) (r : ℝ) (u v : Fin (n + 1) → ℝ) :
    B n c (r • u) v = r * B n c u v := by
  simp only [B, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

private lemma B_sum_left {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℝ)
    (f : ι → Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) :
    B n c (∑ i ∈ s, f i) v = ∑ i ∈ s, B n c (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, B_add_left, ih, Finset.sum_insert ha]

private lemma B_add_right (n : ℕ) (c : ℝ) (u v w : Fin (n + 1) → ℝ) :
    B n c u (v + w) = B n c u v + B n c u w := by
  simp only [B, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma B_smul_right (n : ℕ) (c : ℝ) (r : ℝ) (u v : Fin (n + 1) → ℝ) :
    B n c u (r • v) = r * B n c u v := by
  simp only [B, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, u (Fin.castSucc i) * (r * v (Fin.castSucc i)) =
      r * ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  ring

private lemma B_sum_right {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℝ)
    (u : Fin (n + 1) → ℝ) (f : ι → Fin (n + 1) → ℝ) :
    B n c u (∑ i ∈ s, f i) = ∑ i ∈ s, B n c u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, B_add_right, ih, Finset.sum_insert ha]

private lemma Q_sub (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    Q n c (u - v) = Q n c u - 2 * B n c u v + Q n c v := by
  simp only [Q, B, Pi.sub_apply]
  have hsum : ∑ i : Fin n, (u (Fin.castSucc i) - v (Fin.castSucc i)) ^ 2 =
      (∑ i : Fin n, u (Fin.castSucc i) ^ 2) -
        2 * (∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i)) +
        ∑ i : Fin n, v (Fin.castSucc i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  ring

private def e (n : ℕ) (k : Fin (n + 1)) : Fin (n + 1) → ℝ := Pi.single k (1 : ℝ)

private def wt (n : ℕ) (c : ℝ) (k : Fin (n + 1)) : ℝ :=
  if k = Fin.last n then -(c ^ 2) else 1

private lemma wt_ne_zero {n : ℕ} {c : ℝ} (hc : 0 < c) (k : Fin (n + 1)) : wt n c k ≠ 0 := by
  unfold wt
  split_ifs
  · exact neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt hc))
  · exact one_ne_zero

private lemma B_self_e (n : ℕ) (c : ℝ) (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    B n c u (e n k) = u k * wt n c k := by
  unfold B e wt
  refine Fin.lastCases ?_ ?_ k
  · simp only [↓reduceIte, Pi.single_eq_same, mul_one]
    have h0 : ∑ i : Fin n, u (Fin.castSucc i) *
        (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) (Fin.castSucc i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Fin.castSucc_ne_last i]
    rw [h0]
    ring
  · intro j
    rw [if_neg (Fin.castSucc_ne_last j), Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm,
      mul_zero, mul_zero, sub_zero, mul_one]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : Fin.castSucc i ≠ Fin.castSucc j := fun h => hij (Fin.castSucc_injective n h)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ j))

private lemma B_e_e (n : ℕ) (c : ℝ) (j k : Fin (n + 1)) :
    B n c (e n j) (e n k) = if j = k then wt n c k else 0 := by
  rw [B_self_e]
  unfold e
  by_cases h : j = k
  · subst h
    simp
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), zero_mul]

private lemma eq_zero_of_B_eq_zero {n : ℕ} {c : ℝ} (hc : 0 < c) {v : Fin (n + 1) → ℝ}
    (hv : ∀ w, B n c v w = 0) : v = 0 := by
  funext k
  have h := hv (e n k)
  rw [B_self_e] at h
  exact (mul_eq_zero.mp h).resolve_right (wt_ne_zero hc k)

end OMA.P_mo_314403

open OMA.P_mo_314403 in
theorem OMA.solution : type_of% @OMA.S_mo_314403.main := by
  intro n c hc φ hφ
  let a : Fin (n + 1) → ℝ := φ 0
  let ψ0 : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => φ x - a
  have hQ_diff : ∀ x y, Q n c (ψ0 x - ψ0 y) = Q n c (x - y) := by
    intro x y
    have hsub : ψ0 x - ψ0 y = φ x - φ y := by simp [ψ0]
    rw [hsub]
    exact Q_eq_of_I_eq (hφ x y)
  have hψ0_zero : ψ0 0 = 0 := sub_self a
  have hQ_pres : ∀ x, Q n c (ψ0 x) = Q n c x := by
    intro x
    have := hQ_diff x 0
    simpa [hψ0_zero] using this
  have hB_pres : ∀ x y, B n c (ψ0 x) (ψ0 y) = B n c x y := by
    intro x y
    have h1 := hQ_diff x y
    rw [Q_sub n c (ψ0 x) (ψ0 y), Q_sub n c x y, hQ_pres x, hQ_pres y] at h1
    linarith
  have hli : LinearIndependent ℝ (fun k : Fin (n + 1) => ψ0 (e n k)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα k
    have hB0 : B n c (∑ j : Fin (n + 1), α j • ψ0 (e n j)) (ψ0 (e n k)) = 0 := by
      rw [hα]
      simp [B]
    rw [B_sum_left] at hB0
    have hsum : ∑ j : Fin (n + 1), B n c (α j • ψ0 (e n j)) (ψ0 (e n k)) =
        α k * wt n c k := by
      rw [Finset.sum_eq_single k]
      · rw [B_smul_left, hB_pres, B_e_e, if_pos rfl]
      · intro j _ hjk
        rw [B_smul_left, hB_pres, B_e_e, if_neg hjk, mul_zero]
      · intro h
        exact False.elim (h (Finset.mem_univ k))
    rw [hsum] at hB0
    exact (mul_eq_zero.mp hB0).resolve_right (wt_ne_zero hc k)
  let b : Module.Basis (Fin (n + 1)) ℝ (Fin (n + 1) → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb_apply : ∀ k, b k = ψ0 (e n k) := fun k => by simp [b]
  have hzero_of_B_basis : ∀ v : Fin (n + 1) → ℝ,
      (∀ k : Fin (n + 1), B n c v (ψ0 (e n k)) = 0) → v = 0 := by
    intro v hv
    apply eq_zero_of_B_eq_zero hc
    intro w
    have hw : w = ∑ k : Fin (n + 1), b.repr w k • ψ0 (e n k) := by
      conv_lhs => rw [← b.sum_repr w]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hb_apply]
    rw [hw, B_sum_right]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [B_smul_right, hv k, mul_zero]
  have hadd : ∀ x y, ψ0 (x + y) = ψ0 x + ψ0 y := by
    intro x y
    have hdiff : ψ0 (x + y) - ψ0 x - ψ0 y = 0 := by
      apply hzero_of_B_basis
      intro k
      have hsub1 : ψ0 (x + y) - ψ0 x - ψ0 y = ψ0 (x + y) + (-1 : ℝ) • ψ0 x + (-1 : ℝ) • ψ0 y := by
        ext i; simp; ring
      rw [hsub1, B_add_left, B_add_left, B_smul_left, B_smul_left,
        hB_pres, hB_pres, hB_pres, B_add_left]
      ring
    ext i
    have hi := congrFun hdiff i
    simp only [Pi.sub_apply, Pi.zero_apply] at hi
    simp only [Pi.add_apply]
    linarith
  have hsmul : ∀ (r : ℝ) x, ψ0 (r • x) = r • ψ0 x := by
    intro r x
    have hdiff : ψ0 (r • x) - r • ψ0 x = 0 := by
      apply hzero_of_B_basis
      intro k
      have hsub1 : ψ0 (r • x) - r • ψ0 x = ψ0 (r • x) + (-r) • ψ0 x := by
        ext i; simp; ring
      rw [hsub1, B_add_left, B_smul_left, hB_pres, hB_pres, B_smul_left]
      ring
    exact sub_eq_zero.mp hdiff
  let ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := ψ0
      map_add' := hadd
      map_smul' := hsmul }
  refine ⟨a, ψ, ?_, hQ_pres, ?_⟩
  · intro x
    simp [ψ, ψ0]
  · intro a' ψ' hφ'
    have ha' : a' = a := by
      have h0 := hφ' 0
      simpa [a] using h0.symm
    refine ⟨ha', ?_⟩
    apply LinearMap.ext
    intro x
    have hx := hφ' x
    rw [ha'] at hx
    exact eq_sub_of_add_eq hx.symm
