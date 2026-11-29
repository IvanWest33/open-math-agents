import Mathlib

/-! At q = 1723, 1931 and 1979 we use higher exponents.
All other eligible primes between 1200 and 2000 use the first exponent.
Candidate factors include entries from the Cunningham Project main tables
(https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt) and FactorDB.
Each divisibility is proved by modular powering below. -/
namespace Q3FirstExponent

private theorem checked_factor {q k x : ℕ}
    (h : (2 : ZMod (5*x))^(2*q^k) + 1 = 0) : x ∣ (2^(2*q^k)+1)/5 := by
  have nat : 5*x ∣ 2^(2*q^k)+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)
  obtain ⟨c,hc⟩ := nat
  exact ⟨c, by rw [hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]⟩

/-- The three exceptions specify the certificates used, without asserting minimality. -/
def level (q : ℕ) : ℕ :=
  if q = 1723 then 2 else if q = 1931 then 5 else if q = 1979 then 12 else 1

theorem finite_witness {q : ℕ} (lo : 1200 < q) (hi : q ≤ 2000)
    (hp : q.Prime) (h8 : q%8=3) : ∃ x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^(level q))+1)/5 := by
  obtain ⟨j, hj, hjmax⟩ : ∃ j : ℕ, q = 1203 + 8*j ∧ j ≤ 99 :=
    ⟨q/8-150, by omega, by omega⟩
  subst q
  interval_cases j
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1203 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 7 ∣ 1211 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 23 ∣ 1219 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1227 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1235 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 11 ∣ 1243 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1251 by decide) (by decide) (by decide) hp).elim
  · refine ⟨28277141, by decide, checked_factor ?_⟩
    change (2 : ZMod 141385705)^2518+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 7 ∣ 1267 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1275 by decide) (by decide) (by decide) hp).elim
  · refine ⟨790966569629, by decide, checked_factor ?_⟩
    change (2 : ZMod 3954832848145)^2566+1=0
    reduce_mod_char
  · refine ⟨5024694586458429351986046167371826130316951956646312584533, by decide, checked_factor ?_⟩
    change (2 : ZMod 25123472932292146759930230836859130651584759783231562922665)^2582+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1299 by decide) (by decide) (by decide) hp).elim
  · refine ⟨684869, by decide, checked_factor ?_⟩
    change (2 : ZMod 3424345)^2614+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1315 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1323 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 11 ∣ 1331 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 13 ∣ 1339 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1347 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1355 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 29 ∣ 1363 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1371 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 7 ∣ 1379 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 19 ∣ 1387 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1395 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 23 ∣ 1403 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 17 ∣ 1411 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1419 by decide) (by decide) (by decide) hp).elim
  · refine ⟨713501, by decide, checked_factor ?_⟩
    change (2 : ZMod 3567505)^2854+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1435 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1443 by decide) (by decide) (by decide) hp).elim
  · refine ⟨133493, by decide, checked_factor ?_⟩
    change (2 : ZMod 667465)^2902+1=0
    reduce_mod_char
  · refine ⟨30277164043193, by decide, checked_factor ?_⟩
    change (2 : ZMod 151385820215965)^2918+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1467 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1475 by decide) (by decide) (by decide) hp).elim
  · refine ⟨88843448429056637, by decide, checked_factor ?_⟩
    change (2 : ZMod 444217242145283185)^2966+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1491 by decide) (by decide) (by decide) hp).elim
  · refine ⟨36123396542237915182866917, by decide, checked_factor ?_⟩
    change (2 : ZMod 180616982711189575914334585)^2998+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 11 ∣ 1507 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1515 by decide) (by decide) (by decide) hp).elim
  · refine ⟨108020109149, by decide, checked_factor ?_⟩
    change (2 : ZMod 540100545745)^3046+1=0
    reduce_mod_char
  · refine ⟨108970457, by decide, checked_factor ?_⟩
    change (2 : ZMod 544852285)^3062+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1539 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 7 ∣ 1547 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1555 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1563 by decide) (by decide) (by decide) hp).elim
  · refine ⟨691241, by decide, checked_factor ?_⟩
    change (2 : ZMod 3456205)^3142+1=0
    reduce_mod_char
  · refine ⟨6317, by decide, checked_factor ?_⟩
    change (2 : ZMod 31585)^3158+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1587 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1595 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 7 ∣ 1603 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1611 by decide) (by decide) (by decide) hp).elim
  · refine ⟨12953, by decide, checked_factor ?_⟩
    change (2 : ZMod 64765)^3238+1=0
    reduce_mod_char
  · refine ⟨45557, by decide, checked_factor ?_⟩
    change (2 : ZMod 227785)^3254+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1635 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 31 ∣ 1643 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 13 ∣ 1651 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1659 by decide) (by decide) (by decide) hp).elim
  · refine ⟨38180969, by decide, checked_factor ?_⟩
    change (2 : ZMod 190904845)^3334+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1675 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1683 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 19 ∣ 1691 by decide) (by decide) (by decide) hp).elim
  · refine ⟨67961, by decide, checked_factor ?_⟩
    change (2 : ZMod 339805)^3398+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1707 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1715 by decide) (by decide) (by decide) hp).elim
  · refine ⟨11874917, by decide, checked_factor ?_⟩
    change (2 : ZMod 59374585)^5937458+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1731 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 37 ∣ 1739 by decide) (by decide) (by decide) hp).elim
  · refine ⟨27953, by decide, checked_factor ?_⟩
    change (2 : ZMod 139765)^3494+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1755 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 41 ∣ 1763 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 7 ∣ 1771 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1779 by decide) (by decide) (by decide) hp).elim
  · refine ⟨264375929, by decide, checked_factor ?_⟩
    change (2 : ZMod 1321879645)^3574+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1795 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1803 by decide) (by decide) (by decide) hp).elim
  · refine ⟨14489, by decide, checked_factor ?_⟩
    change (2 : ZMod 72445)^3622+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 17 ∣ 1819 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1827 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1835 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 19 ∣ 1843 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1851 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 11 ∣ 1859 by decide) (by decide) (by decide) hp).elim
  · refine ⟨4382669950152869, by decide, checked_factor ?_⟩
    change (2 : ZMod 21913349750764345)^3734+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1875 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 7 ∣ 1883 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 31 ∣ 1891 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1899 by decide) (by decide) (by decide) hp).elim
  · refine ⟨948679334770882116578007929, by decide, checked_factor ?_⟩
    change (2 : ZMod 4743396673854410582890039645)^3814+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1915 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1923 by decide) (by decide) (by decide) hp).elim
  · refine ⟨15357035835386188373, by decide, checked_factor ?_⟩
    change (2 : ZMod 76785179176930941865)^53695929494357302+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 7 ∣ 1939 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1947 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 5 ∣ 1955 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 13 ∣ 1963 by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1971 by decide) (by decide) (by decide) hp).elim
  · refine ⟨187651860270628714011024605397977228297333, by decide, checked_factor ?_⟩
    change (2 : ZMod 938259301353143570055123026989886141486665)^7217379241178027461962484822999124165282+1=0
    reduce_mod_char
  · refine ⟨7949, by decide, checked_factor ?_⟩
    change (2 : ZMod 39745)^3974+1=0
    reduce_mod_char
  · exact (Nat.not_prime_of_dvd_of_lt (show 3 ∣ 1995 by decide) (by decide) (by decide) hp).elim

/-- For odd q, the normalized candidates form a divisibility chain. -/
theorem level_dvd {q j k : ℕ} (hq : Odd q) (hjk : j ≤ k) :
    (2^(2*q^j)+1)/5 ∣ (2^(2*q^k)+1)/5 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have h5 : 5 ∣ 2^(2*q^j)+1 := by
    rw [pow_mul, show (2:ℕ)^2=4 by decide]
    simpa using (hq.pow (n := j)).nat_add_dvd_pow_add_pow 4 1
  have factor := (hq.pow (n := d)).nat_add_dvd_pow_add_pow (2^(2*q^j)) 1
  simp only [one_pow, ← pow_mul, ← Nat.mul_assoc, pow_add] at factor ⊢
  obtain ⟨c,hc⟩ := factor
  refine ⟨c, ?_⟩
  rw [hc, Nat.mul_comm _ c, Nat.mul_div_assoc _ h5, Nat.mul_comm]

/-- One exponent works simultaneously for the whole interval. -/
theorem uniform_twelve {q : ℕ} (lo : 1200 < q) (hi : q ≤ 2000)
    (hp : q.Prime) (h8 : q%8=3) :
    ∃ x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^12)+1)/5 := by
  obtain ⟨x, hx, hd⟩ := finite_witness lo hi hp h8
  have le : level q ≤ 12 := by unfold level; split_ifs <;> decide
  exact ⟨x, hx, hd.trans (level_dvd (hp.odd_of_ne_two (by omega)) le)⟩

/-- A first-exponent certificate farther out in the same residue class. -/
theorem witness_19891 :
    Nat.Prime 19891 ∧ 19891 % 8 = 3 ∧ 13316944937 % 3 = 2 ∧
      13316944937 ∣ (2^(2*19891^1)+1)/5 := by
  refine ⟨by norm_num, by decide, by decide, checked_factor ?_⟩
  change (2 : ZMod 66584724685)^39782+1=0
  reduce_mod_char

#print axioms uniform_twelve
#print axioms witness_19891
#print axioms finite_witness
end Q3FirstExponent
