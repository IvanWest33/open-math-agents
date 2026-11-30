import PrimeCertificates

/-!
# All possible prime exponents in the interval (1200, 2000]

The hypotheses describe a unitary perfect number n whose only repeated odd prime is 5.
The conclusion concerns divisors of the odd exponent of 2 in n.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OddSeed

namespace OddSeedWindow

/-- A seed prime p and a distinct prime r dividing p+1 cannot both supply the same
odd prime c different from 5. -/
theorem collision {n q p r c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h5 : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 5)
    (ha : Odd (padicValNat 2 n)) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hq : p ∣ 2^q + 1) (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hrp : r ∣ p+1) (hne : p ≠ r) (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5)
    (hcp : c ∣ p+1) (hcr : c ∣ r+1) : ¬ q ∣ padicValNat 2 n := by
  intro hdiv
  have lift : p ∣ 2^padicValNat 2 n + 1 := by
    obtain ⟨t, ht⟩ := hdiv
    have ho : Odd (q * t) := ht ▸ ha
    have hd := (Nat.odd_mul.mp ho).2.nat_add_dvd_pow_add_pow (2^q) 1
    rw [one_pow, ← pow_mul, ← ht] at hd
    exact hq.trans hd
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
  obtain ⟨closed_step, seed, unique, _⟩ := facts hP hK eqn
  have pm := seed p hp hp2 (by simpa using hp5) lift
  have rm := closed_step r hr hr2 (by simpa using hr5) p pm hrp
  exact hne (unique c hc hc2 (by simpa using hc5) p pm r rm hcp hcr)

def extraDivisors : List (ℕ × ℕ) :=
  [(1213, 1809697712203883),
   (1231, 5680156935617),
   (1297, 34114611149007864568966039210767469802327543299529),
   (1303, 53204563686868873577),
   (1381, 113738319658736238418567892099),
   (1423, 577678113814125809),
   (1429, 29061871024474524652460048148671349817057591121446211165236889497476421553),
   (1447, 1238047460871066723939449),
   (1459, 3538966647017366178930789720372963502043),
   (1489, 12344417513),
   (1549, 4451998869061989312519568123125572017257251),
   (1597, 154414585369847792316011),
   (1663, 2581722618387947),
   (1693, 4948983910284158284280949700383491609217577054379),
   (1723, 12209847761303531),
   (1741, 130611215276657814724409),
   (1747, 1016572313),
   (1753, 4893972298219433321),
   (1783, 26617305107),
   (1801, 7408690271475603907656605363),
   (1861, 855074120363),
   (1867, 239827826219),
   (1951, 4084579398971)]

set_option exponentiation.threshold 2100 in
private theorem divisor_values : ∀ w ∈ extraDivisors, w.2 % 2 = 1 ∧ w.2 % 5 ≠ 0 ∧
    w.2 % 3 = 2 ∧ w.2 ∣ 2^w.1 + 1 := by decide

def extraChains : List ℕ := [1321, 1453, 1471, 1657, 1831, 1873, 1879, 1999]

set_option exponentiation.threshold 2100 in
private theorem extra_chains_excluded {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h5 : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 5)
    (ha : Odd (padicValNat 2 n)) (hq : q ∈ extraChains) : ¬ q ∣ padicValNat 2 n := by
  simp only [extraChains, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply exclude_chain (s := 102725010187) h h5 ha prime_102725010187 (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 41507) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 52447489) h h5 ha prime_52447489 (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 3347) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · exact collision (p := 87238974742151728369) (r := 943543) (c := 7)
      h h5 ha prime_87238974742151728369 (by decide) (by decide) (by decide)
      (by norm_num1) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · apply exclude_chain (s := 1151642337187) h h5 ha prime_1151642337187 (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 3797441) prime_3797441 (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 71321113) h h5 ha prime_71321113 (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 23) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 2193521580602679261931) h h5 ha prime_2193521580602679261931 (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 10873451) prime_10873451 (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 1522229335747) h h5 ha prime_1522229335747 (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 11) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)
  · apply exclude_chain (s := 149239540543549140033403) h h5 ha prime_149239540543549140033403 (by decide) (by decide) _ (by decide)
    apply Blocked.step (c := 11) (by norm_num1) (by decide) (by decide) (by decide)
    exact .terminal (by decide)

private def earlierChains : List ℕ :=
  [1201, 1279, 1327, 1399, 1531, 1543, 1567, 1621, 1933, 1987]

private def alternatives (q : ℕ) : Prop :=
  q ∈ witnesses.map Prod.fst ∨ q ∈ earlierChains ∨ q ∈ extraDivisors.map Prod.fst ∨
    q ∈ extraChains ∨ q = 1777 ∨ q = 1993

private instance (q : ℕ) : Decidable (alternatives q) := by unfold alternatives; infer_instance

private theorem cover0 (j : ℕ) (lo : 0 ≤ j) (hi : j ≤ 9)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Or.inr (Or.inl (by decide)))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1207) hp)
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1219) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1225) hp)
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inl (by decide))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1243) hp)
  · exact (Or.inl (by decide))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1255) hp)

private theorem cover1 (j : ℕ) (lo : 10 ≤ j) (hi : j ≤ 19)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1261) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1267) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1273) hp)
  · exact (Or.inr (Or.inl (by decide)))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1285) hp)
  · exact (Or.inl (by decide))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1309) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1315) hp)

private theorem cover2 (j : ℕ) (lo : 20 ≤ j) (hi : j ≤ 29)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact (Or.inr (Or.inl (by decide)))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1333) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1339) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1345) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1351) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1357) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1363) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1369) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1375) hp)

private theorem cover3 (j : ℕ) (lo : 30 ≤ j) (hi : j ≤ 39)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1387) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1393) hp)
  · exact (Or.inr (Or.inl (by decide)))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1405) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1411) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1417) hp)
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1435) hp)

private theorem cover4 (j : ℕ) (lo : 40 ≤ j) (hi : j ≤ 49)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1441) hp)
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1465) hp)
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1477) hp)
  · exact (Or.inl (by decide))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1495) hp)

private theorem cover5 (j : ℕ) (lo : 50 ≤ j) (hi : j ≤ 59)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 58 ∨ j = 59 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1501) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1507) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1513) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1519) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1525) hp)
  · exact (Or.inr (Or.inl (by decide)))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1537) hp)
  · exact (Or.inr (Or.inl (by decide)))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1555) hp)

private theorem cover6 (j : ℕ) (lo : 60 ≤ j) (hi : j ≤ 69)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 63 ∨ j = 64 ∨ j = 65 ∨ j = 66 ∨ j = 67 ∨ j = 68 ∨ j = 69 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1561) hp)
  · exact (Or.inr (Or.inl (by decide)))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1573) hp)
  · exact (Or.inl (by decide))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1585) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1591) hp)
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1603) hp)
  · exact (Or.inl (by decide))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1615) hp)

private theorem cover7 (j : ℕ) (lo : 70 ≤ j) (hi : j ≤ 79)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 70 ∨ j = 71 ∨ j = 72 ∨ j = 73 ∨ j = 74 ∨ j = 75 ∨ j = 76 ∨ j = 77 ∨ j = 78 ∨ j = 79 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Or.inr (Or.inl (by decide)))
  · exact (Or.inl (by decide))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1633) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1639) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1645) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1651) hp)
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inl (by decide))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1675) hp)

private theorem cover8 (j : ℕ) (lo : 80 ≤ j) (hi : j ≤ 89)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 80 ∨ j = 81 ∨ j = 82 ∨ j = 83 ∨ j = 84 ∨ j = 85 ∨ j = 86 ∨ j = 87 ∨ j = 88 ∨ j = 89 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1681) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1687) hp)
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inl (by decide))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1705) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1711) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1717) hp)
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1729) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1735) hp)

private theorem cover9 (j : ℕ) (lo : 90 ≤ j) (hi : j ≤ 99)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 90 ∨ j = 91 ∨ j = 92 ∨ j = 93 ∨ j = 94 ∨ j = 95 ∨ j = 96 ∨ j = 97 ∨ j = 98 ∨ j = 99 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inl (by decide))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1765) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1771) hp)
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inl (by decide))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1795) hp)

private theorem cover10 (j : ℕ) (lo : 100 ≤ j) (hi : j ≤ 109)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 100 ∨ j = 101 ∨ j = 102 ∨ j = 103 ∨ j = 104 ∨ j = 105 ∨ j = 106 ∨ j = 107 ∨ j = 108 ∨ j = 109 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1807) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1813) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1819) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1825) hp)
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1837) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1843) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1849) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1855) hp)

private theorem cover11 (j : ℕ) (lo : 110 ≤ j) (hi : j ≤ 119)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 110 ∨ j = 111 ∨ j = 112 ∨ j = 113 ∨ j = 114 ∨ j = 115 ∨ j = 116 ∨ j = 117 ∨ j = 118 ∨ j = 119 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1885) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1891) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1897) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1903) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1909) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1915) hp)

private theorem cover12 (j : ℕ) (lo : 120 ≤ j) (hi : j ≤ 129)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 120 ∨ j = 121 ∨ j = 122 ∨ j = 123 ∨ j = 124 ∨ j = 125 ∨ j = 126 ∨ j = 127 ∨ j = 128 ∨ j = 129 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1921) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1927) hp)
  · exact (Or.inr (Or.inl (by decide)))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1939) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1945) hp)
  · exact (Or.inr (Or.inr (Or.inl (by decide))))
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1957) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1963) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1969) hp)
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1975) hp)

private theorem cover13 (j : ℕ) (lo : 130 ≤ j) (hi : j ≤ 133)
    (hp : Nat.Prime (1201 + 6*j)) : alternatives (1201 + 6*j) := by
  have hj : j = 130 ∨ j = 131 ∨ j = 132 ∨ j = 133 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · exact False.elim ((by norm_num1 : ¬ Nat.Prime 1981) hp)
  · exact (Or.inr (Or.inl (by decide)))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))

private theorem cover (j : ℕ) (hj : j ∈ List.range 134) (hp : Nat.Prime (1201 + 6*j)) :
    alternatives (1201 + 6*j) := by
  have h := List.mem_range.mp hj
  by_cases h0 : j ≤ 9
  · exact cover0 j (by omega) h0 hp
  by_cases h1 : j ≤ 19
  · exact cover1 j (by omega) h1 hp
  by_cases h2 : j ≤ 29
  · exact cover2 j (by omega) h2 hp
  by_cases h3 : j ≤ 39
  · exact cover3 j (by omega) h3 hp
  by_cases h4 : j ≤ 49
  · exact cover4 j (by omega) h4 hp
  by_cases h5 : j ≤ 59
  · exact cover5 j (by omega) h5 hp
  by_cases h6 : j ≤ 69
  · exact cover6 j (by omega) h6 hp
  by_cases h7 : j ≤ 79
  · exact cover7 j (by omega) h7 hp
  by_cases h8 : j ≤ 89
  · exact cover8 j (by omega) h8 hp
  by_cases h9 : j ≤ 99
  · exact cover9 j (by omega) h9 hp
  by_cases h10 : j ≤ 109
  · exact cover10 j (by omega) h10 hp
  by_cases h11 : j ≤ 119
  · exact cover11 j (by omega) h11 hp
  by_cases h12 : j ≤ 129
  · exact cover12 j (by omega) h12 hp
  exact cover13 j (by omega) (by omega) hp

theorem remaining {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h5 : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 5)
    (ha : Odd (padicValNat 2 n)) (hp : q.Prime) (hr : q % 6 = 1)
    (lo : 1200 < q) (hi : q ≤ 2000) (hd : q ∣ padicValNat 2 n) :
    q = 1777 ∨ q = 1993 := by
  let j := (q-1201)/6
  have he : q = 1201 + 6*j := by dsimp [j]; omega
  have hj : j ∈ List.range 134 := List.mem_range.mpr (by dsimp [j]; omega)
  have classified : alternatives q := he.symm ▸ cover j hj (he ▸ hp)
  rcases classified with old | chain | extra | more | left | right
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp old
    exact False.elim (excluded_exponents h h5 ha w hw hd)
  · exact False.elim (additional_exclusions h h5 ha q chain hd)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp extra
    obtain ⟨h2, h5', h3, hs⟩ := divisor_values w hw
    exact False.elim (exclude_divisor h h5 ha h2 h5' h3 hs hd)
  · exact False.elim (extra_chains_excluded h h5 ha more hd)
  · exact Or.inl left
  · exact Or.inr right

/-- Under the support condition in the assignment, an exponent with a prime divisor
in the interval must be a power of one of the two surviving primes. -/
theorem prime_power_case {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h5 : ∀ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ^ 2 ∣ n ↔ l = 5)
    (ha : Odd (padicValNat 2 n)) (hp : q.Prime) (hr : q % 6 = 1)
    (lo : 1200 < q) (hi : q ≤ 2000) (hd : q ∣ padicValNat 2 n)
    (support : let a := padicValNat 2 n
      a.primeFactors.card = 1 ∨
        (a.primeFactors.card = 2 ∧ ∀ l ∈ a.primeFactors, l % 4 = 3)) :
    (q = 1777 ∨ q = 1993) ∧ ∃ k : ℕ, 0 < k ∧ padicValNat 2 n = q^k := by
  have cases' := remaining h h5 ha hp hr lo hi hd
  refine ⟨cases', ?_⟩
  let a := padicValNat 2 n
  have hnz : a ≠ 0 := fun hz => by rw [show padicValNat 2 n = 0 from hz] at ha; simp at ha
  have qm : q ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hnz⟩
  have hcard : a.primeFactors.card = 1 := by
    rcases support with one | ⟨_, all⟩
    · exact one
    · have h4 := all q qm
      rcases cases' with hq | hq <;> omega
  obtain ⟨r, he⟩ := Finset.card_eq_one.mp hcard
  have qr := Finset.mem_singleton.mp (he ▸ qm : q ∈ {r})
  have poweq := Nat.eq_prime_pow_of_unique_prime_dvd (p := q) hnz (fun {c} hc hca => by
    have cm : c ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hc, hca, hnz⟩
    exact (Finset.mem_singleton.mp (he ▸ cm : c ∈ {r})).trans qr.symm)
  refine ⟨_, ?_, poweq⟩
  by_contra! hk
  have hzero : a.primeFactorsList.length = 0 := by omega
  rw [hzero, pow_zero] at poweq
  have := hd
  change q ∣ a at this
  rw [poweq] at this
  exact hp.not_dvd_one this

end OddSeedWindow

#print axioms OddSeedWindow.collision
#print axioms OddSeedWindow.remaining

#print axioms OddSeedWindow.prime_power_case
