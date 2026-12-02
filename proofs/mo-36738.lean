import OMAStatements.S_mo_36738

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hne1 : n ≠ 1 := by omega
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime hne1
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hmf_dvd
  constructor
  · rintro (hp | ⟨a, b, ha, hb, hab⟩)
    · left
      rw [hp.minFac_eq, Nat.div_self hp.pos]
    · right
      have hdvd : n.minFac ∣ a * b := hab ▸ hmf_dvd
      rcases hmf_prime.dvd_mul.mp hdvd with h1 | h2
      · have heq : n.minFac = a := (Nat.prime_dvd_prime_iff_eq hmf_prime ha).mp h1
        have hq : n / n.minFac = b := by
          rw [heq, hab, Nat.mul_div_cancel_left b ha.pos]
        rw [hq]; exact hb
      · have heq : n.minFac = b := (Nat.prime_dvd_prime_iff_eq hmf_prime hb).mp h2
        have hq : n / n.minFac = a := by
          rw [heq, hab, Nat.mul_div_cancel a hb.pos]
        rw [hq]; exact ha
  · rintro (h1 | hp)
    · left
      have : n = n.minFac := by
        calc n = n.minFac * (n / n.minFac) := hmul.symm
          _ = n.minFac := by rw [h1, mul_one]
      exact this.symm ▸ hmf_prime
    · right
      exact ⟨n.minFac, n / n.minFac, hmf_prime, hp, hmul.symm⟩
