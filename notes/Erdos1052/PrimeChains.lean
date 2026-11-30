import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! An odd divisor of the seed that is 2 mod 3 and coprime to 5 obstructs this branch. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace OddSeed

/-- Follow prime divisors of successive p+1 until the last prime is 2 mod 3. -/
inductive Blocked : ℕ → Prop where
  | terminal {p : ℕ} (bad : p % 3 = 2) : Blocked p
  | step {p c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5) (hd : c ∣ p+1)
      (rest : Blocked c) : Blocked p

private theorem not_mem {P : Finset ℕ}
    (closed_step : ∀ c, Nat.Prime c → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (terminal : ∀ p ∈ P, ¬ 3 ∣ p+1) {s : ℕ} (chain : Blocked s) : s ∉ P := by
  induction chain with
  | terminal bad => exact fun hs => terminal _ hs (by omega)
  | step hc hc2 hc5 hd rest ih => exact fun hs => ih (closed_step _ hc hc2 hc5 _ hs hd)

/-- A blocked seed prime excludes every odd multiple of q as the 2-adic valuation. -/
theorem exclude_chain {n q s : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h5 : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 5)
    (ha : Odd (padicValNat 2 n)) (hs : s.Prime) (hs5 : s ≠ 5) (hs2 : s ≠ 2)
    (chain : Blocked s) (hsq : s ∣ 2^q + 1) : ¬ q ∣ padicValNat 2 n := by
  intro hq
  have lift : s ∣ 2^padicValNat 2 n + 1 := by
    obtain ⟨t, ht⟩ := hq
    have ho : Odd (q * t) := ht ▸ ha
    have hd := (Nat.odd_mul.mp ho).2.nat_add_dvd_pow_add_pow (2^q) 1
    rw [one_pow, ← pow_mul, ← ht] at hd
    exact hsq.trans hd
  have hn := h.2.ne'
  have h5d : 5 ∣ n := (dvd_pow_self 5 two_ne_zero).trans ((h5 5).mpr rfl).2.2
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact hr5 ((h5 r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  obtain ⟨hP, eqn⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, h5d, hn⟩)
    (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at eqn
  have hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ n.factorization 5 → c ∈ ({5} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨closed_step, seed, _, disjoint, _⟩ := facts hP hK eqn
  have mem := seed s hs hs2 (by simpa using hs5) lift
  have terminal := disjoint 3 Nat.prime_three (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp ha))
  exact not_mem (fun c hp hc2 hc5 p hm hd =>
    closed_step c hp hc2 (by simpa using hc5) p hm hd) terminal chain mem

/-- The witness can be composite, so testing a certificate needs no primality proof for it. -/
theorem exclude_divisor {n q t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h5 : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 5)
    (ha : Odd (padicValNat 2 n)) (ht2 : t % 2 = 1) (ht5 : t % 5 ≠ 0)
    (ht3 : t % 3 = 2) (htq : t ∣ 2^q + 1) : ¬ q ∣ padicValNat 2 n := by
  obtain ⟨s, hp, hd, h3⟩ := exists_prime_mod3 t ht3
  exact exclude_chain h h5 ha hp (by rintro rfl; omega) (by rintro rfl; omega) (.terminal h3) (hd.trans htq)

def witnesses : List (ℕ × ℕ) :=
  [(1237, 19793), (1249, 42467), (1291, 28403), (1483, 31994243),
   (1579, 34739), (1609, 16091), (1627, 1978433), (1669, 16691),
   (1699, 118931), (1759, 15099257), (1789, 318443)]

set_option exponentiation.threshold 2200 in
theorem valid : ∀ w ∈ witnesses, w.2 % 2 = 1 ∧ w.2 % 5 ≠ 0 ∧
    w.2 % 3 = 2 ∧ w.2 ∣ 2^w.1 + 1 := by decide

theorem excluded_exponents {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h5 : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 5)
    (ha : Odd (padicValNat 2 n)) : ∀ w ∈ witnesses, ¬ w.1 ∣ padicValNat 2 n := by
  intro w hw
  obtain ⟨h2, h5', h3, hd⟩ := valid w hw
  exact exclude_divisor h h5 ha h2 h5' h3 hd

set_option exponentiation.threshold 2200 in
/-- Ten further prime divisors of the exponent fail after one or two steps. -/
theorem additional_exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h5 : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 5)
    (ha : Odd (padicValNat 2 n)) (q : ℕ)
    (hq : q ∈ ([1201, 1279, 1327, 1399, 1531, 1543, 1567, 1621, 1933, 1987] : List ℕ)) :
    ¬ q ∣ padicValNat 2 n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply exclude_chain (s := 1924003) h h5 ha (by norm_num1) (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 481001) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 706009) h h5 ha (by norm_num1) (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 17) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 7963) h h5 ha (by norm_num1) (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 11) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 33577) h h5 ha (by norm_num1) (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 163) (by norm_num1) (by decide) (by decide) (by decide)
    apply Blocked.step (c := 41) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 9187) h h5 ha (by norm_num1) (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 2297) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 45512329) h h5 ha (by norm_num1) (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 4551233) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 9403) h h5 ha (by norm_num1) (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 2351) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 6176011) h h5 ha (by norm_num1) (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 1544003) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 278353) h h5 ha (by norm_num1) (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 139177) (by norm_num1) (by decide) (by decide) (by decide)
    apply Blocked.step (c := 53) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 11923) h h5 ha (by norm_num1) (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 11) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)

end OddSeed

#print axioms OddSeed.exclude_chain
#print axioms OddSeed.excluded_exponents
#print axioms OddSeed.additional_exclusions
