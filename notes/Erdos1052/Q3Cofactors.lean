import Mathlib

/-! No bounded list of cofactors covers the q = 3 mod 8 witness problem. -/
namespace Q3Cofactors

private theorem common_modulus (T : ℕ) :
    ∃ M : ℕ, M % 4 = 1 ∧ ∀ t : ℕ, 0 < t → t ≤ T → 4*t+1 ∣ M := by
  induction T with
  | zero => exact ⟨1, rfl, by omega⟩
  | succ T ih =>
    obtain ⟨M, hm, all⟩ := ih
    refine ⟨M * (4*(T+1)+1), ?_, ?_⟩
    · rw [Nat.mul_mod, hm, Nat.add_mod]
      simp
    · intro t ht hT
      rcases Nat.eq_or_lt_of_le hT with rfl | less
      · apply dvd_mul_left
      · exact dvd_mul_of_dvd_left (all t ht (by omega)) _

/-- For arbitrarily large admissible q, every positive cofactor up to T fails at every exponent. -/
theorem cofactor_obstruction (T N : ℕ) :
    ∃ q : ℕ, N < q ∧ q.Prime ∧ q % 8 = 3 ∧
      ∀ t j : ℕ, 0<t → t≤T → 0<j → ¬(4*t*q^j+1).Prime := by
  obtain ⟨M,hm,divs⟩ := common_modulus T
  have Mpos : 0 < M := by omega
  have copM : (2*M+1).Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp ha hm'
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hm' 2)).mp ha)
  have cop2 : (2*M+1).Coprime 2 := Nat.coprime_two_right.mpr ⟨M,rfl⟩
  have cop : (2*M+1).Coprime (8*M) := (cop2.pow_right 3).mul_right copM
  obtain ⟨q,hq,prime,res⟩ := Nat.forall_exists_prime_gt_and_modEq (max N 1200)
    (by positivity : 8*M ≠ 0) cop
  have eight := res.of_dvd (dvd_mul_right 8 M)
  change q % 8 = (2*M+1)%8 at eight
  refine ⟨q, by omega, prime, by omega, ?_⟩
  intro t j ht hT hj
  let w := 4*t+1
  have wm : w ∣ M := divs t ht hT
  have wa := res.of_dvd (wm.trans (dvd_mul_left M 8))
  have eq1 : (2*M+1) ≡ 1 [MOD w] := by
    have z : 2*M ≡ 0 [MOD w] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right wm 2)
    exact z.add_right 1
  have e := (((wa.trans eq1).pow j).mul_left (4*t)).add_right 1
  simp only [one_pow, mul_one] at e
  have wd : w ∣ 4*t*q^j+1 := Nat.modEq_zero_iff_dvd.mp (e.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have qle := Nat.le_self_pow (by omega : j ≠ 0) q
  apply Nat.not_prime_of_dvd_of_lt wd
  · dsimp [w]; omega
  · dsimp [w]; nlinarith [Nat.mul_le_mul_left (4*t) (show 2 ≤ q^j by omega)]

#print axioms cofactor_obstruction

private theorem checked_factor {q k x : ℕ}
    (h : (2 : ZMod (5*x))^(2*q^k) + 1 = 0) : x ∣ (2^(2*q^k)+1)/5 := by
  have nat : 5*x ∣ 2^(2*q^k)+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)
  obtain ⟨c,hc⟩ := nat
  exact ⟨c, by rw [hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]⟩

/-- The bound T=3 is already visible for q=5851, which has a witness at t=13. -/
theorem example_5851 :
    Nat.Prime 5851 ∧ 5851 % 8 = 3 ∧
    (∀ t j : ℕ, 0<t → t≤3 → 0<j → ¬(4*t*5851^j+1).Prime) ∧
    (1780178453 % 3 = 2 ∧ 1780178453 ∣ (2^(2*5851^2)+1)/5) := by
  refine ⟨by norm_num, by decide, ?_, by decide, ?_⟩
  · intro t j ht hT hj
    have hq : 5851 ≡ 1 [MOD 4*t+1] := by interval_cases t <;> decide
    have eq := ((hq.pow j).mul_left (4*t)).add_right 1
    simp only [one_pow, mul_one] at eq
    have hd : 4*t+1 ∣ 4*t*5851^j+1 := Nat.modEq_zero_iff_dvd.mp
      (eq.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    have big := Nat.le_self_pow (by omega : j≠0) 5851
    exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by nlinarith [Nat.mul_le_mul_left (4*t) big])
  · apply checked_factor (q := 5851) (k := 2)
    change (2 : ZMod 8900892265)^68468402+1=0
    reduce_mod_char

#print axioms example_5851
end Q3Cofactors
