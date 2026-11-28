import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! For every divisor d of the odd multiplier, the level-20 seed has a prime
of order 2^21 d, congruent to one modulo 2^22 d. Its order identifies d.
A bound on the number of these primes controls the divisor count, and a bound
on the prime indices controls the prime factors of the multiplier.

Related team note #210649 counts witnesses for distinct prime divisors of the
multiplier. The cyclotomic argument here also covers prime powers and composite divisors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R4
open Polynomial

private theorem cyclotomic_factor {b : ℕ} (hb : 0 < b) :
    ((cyclotomic (2*b) ℤ).eval 2).natAbs ∣ 2^b+1 := by
  have mem : b ∈ (2*b).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, by omega⟩
  have h := map_dvd (evalRingHom (2 : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ mem)
  simp only [coe_evalRingHom, eval_mul, eval_sub, eval_X_pow, eval_one] at h
  have ident : (2 : ℤ)^(2*b)-1 = (2^b-1)*(2^b+1) := by rw [two_mul, pow_add]; ring
  rw [ident] at h
  have pos : (1 : ℤ) < 2^b := one_lt_pow₀ (by decide) (by omega)
  have div := (mul_dvd_mul_iff_left (by omega : (2:ℤ)^b-1 ≠ 0)).mp h
  have natdiv := Int.natAbs_dvd_natAbs.mpr div
  have cast : (2:ℤ)^b+1 = ((2^b+1 : ℕ) : ℤ) := by push_cast; rfl
  rwa [cast, Int.natAbs_natCast] at natdiv

private theorem avoids_exponent {b p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : Squarefree (2^b+1 : ℕ)) (hdiv : p ∣ 2^b+1) : ¬p ∣ b := by
  rintro ⟨j, rfl⟩
  let inst : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two hp2
  have hsmall : p ∣ 2^j+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at e ⊢
    rwa [Nat.mul_comm p j, pow_mul, ZMod.pow_card] at e
  have hnp : ¬p ∣ 2^j := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have lte := padicValNat.pow_add_pow ho hsmall hnp (n := p) ho
  rw [one_pow, ← pow_mul, Nat.mul_comm j p, padicValNat_self] at lte
  have hv := (dvd_iff_padicValNat_ne_zero (by positivity : 2^j+1 ≠ 0)).mp hsmall
  have hd : p^2 ∣ 2^(p*j)+1 := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by positivity)).mpr (by omega)
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by simpa [pow_two] using hd)

/-- A squarefree seed has a prime at which two has the full possible order. -/
theorem primitive_seed {b : ℕ} (hb : 0 < b) (hs : Squarefree (2^b+1 : ℕ)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^b+1 ∧ orderOf (2 : ZMod p) = 2*b ∧ 2*b ∣ p-1 := by
  let N := ((cyclotomic (2*b) ℤ).eval 2).natAbs
  have hgt : 1 < N := sub_one_lt_natAbs_cyclotomic_eval (by omega : 1 < 2*b) (by decide : (2:ℕ) ≠ 1)
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let inst : Fact p.Prime := ⟨hp⟩
  have hdiv : p ∣ 2^b+1 := (Nat.minFac_dvd N).trans (cyclotomic_factor hb)
  have hp2 : p ≠ 2 := by
    rintro h
    rw [h] at hdiv
    have ht : 2 ∣ 2^b := dvd_pow_self _ (by omega)
    omega
  have hn : ¬p ∣ 2*b := fun h => (hp.dvd_mul.mp h).elim
    (fun ht => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht)) (avoids_exponent hp hp2 hs hdiv)
  have instN : NeZero ((2*b : ℕ) : ZMod p) := NeZero.of_not_dvd (ZMod p) hn
  have hroot : (cyclotomic (2*b) (ZMod p)).IsRoot 2 := by
    rw [IsRoot.def, ← map_cyclotomic_int (2*b) (ZMod p), eval_map]
    have eq : (2 : ZMod p) = (Int.castRingHom (ZMod p)) (2:ℤ) := by simp
    rw [eq, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.mp
    exact_mod_cast Nat.minFac_dvd N
  have horder := (isRoot_cyclotomic_iff.mp hroot).eq_orderOf.symm
  refine ⟨p, hp, hdiv, horder, horder ▸ ZMod.orderOf_dvd_card_sub_one ?_⟩
  exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 from fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)))


/-- The square root of two modulo a prime congruent to one modulo eight doubles the modulus. -/
private theorem stronger_congruence {p b : ℕ} (hp : p.Prime) (hb : 4 ∣ b)
    (ord : orderOf (2 : ZMod p) = 2*b) (hd : 2*b ∣ p-1) : 4*b ∣ p-1 := by
  let inst : Fact p.Prime := ⟨hp⟩
  have eight : 8 ∣ p-1 := ((show 2*4 ∣ 2*b from Nat.mul_dvd_mul_left 2 hb)).trans hd
  have pp := hp.two_le
  have mod8 : p % 8 = 1 := by omega
  have hp2 : p ≠ 2 := by omega
  have nonzero : (2 : ZMod p) ≠ 0 := by
    intro eq
    have ht : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht)
  have square := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl mod8)
  have half := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion p nonzero).mp square)
  rw [ord] at half
  have twice := Nat.mul_dvd_mul_left 2 half
  have ident : 2*(p/2) = p-1 := by omega
  rwa [ident, ← Nat.mul_assoc] at twice

private theorem seed_properties {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (level : padicValNat 2 n % 2097152 = 1048576) :
    Squarefree (2^(padicValNat 2 n)+1 : ℕ) ∧
      (∀ q : ℕ, q.Prime → q ∣ 2^(padicValNat 2 n)+1 → q ∣ n) := by
  let a := padicValNat 2 n
  change a % 2097152 = 1048576 at level
  have ha : Even a := ⟨a/2, by omega⟩
  have nop2 : ¬2 ∣ 2^a+1 := by
    have power : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    omega
  have nop3 : ¬3 ∣ 2^a+1 := by
    intro h3
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr h3
    push_cast at eq
    rw [show (2 : ZMod 3) = -1 by decide, ha.neg_one_pow] at eq
    exact (by decide : (1:ZMod 3)+1 ≠ 0) eq
  have hn0 : n ≠ 0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h three (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, seed, _, _, sq, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK balance
  have exc {q : ℕ} (hq : q ∣ 2^a+1) : q ≠ 2 ∧ q ∉ ({3} : Finset ℕ) :=
    ⟨fun e => nop2 (e ▸ hq), fun mem => nop3 ((Finset.mem_singleton.mp mem) ▸ hq)⟩
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hd
    have hn := exc ((dvd_mul_right q q).trans hd)
    exact sq q hq hn.1 hn.2 hd
  · intro q prime hd
    have hn := exc hd
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (seed q prime hn.1 hn.2 hd)).1)

/-- Each divisor has a witness whose order identifies the divisor uniquely. -/
theorem divisor_witnesses {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (level : padicValNat 2 n % 2097152 = 1048576) :
    ∀ d ∈ (padicValNat 2 n / 1048576).divisors, ∃ q : ℕ, q.Prime ∧ q ∣ n ∧
      q ∣ 2^(padicValNat 2 n)+1 ∧ orderOf (2 : ZMod q) = 2097152*d ∧ 4194304*d ∣ q-1 := by
  let a := padicValNat 2 n
  let m := a / 1048576
  obtain ⟨sq, support⟩ := seed_properties h hiff he level
  change a % 2097152 = 1048576 at level
  have form : a = 1048576*m := by dsimp [m]; omega
  have hm : Odd m := ⟨a/2097152, by dsimp [m]; omega⟩
  intro d mem
  obtain ⟨j,hj⟩ := Nat.dvd_of_mem_divisors mem
  change m = d*j at hj
  have hod : Odd (d*j) := hj ▸ hm
  have hdp := (Nat.odd_mul.mp hod).1.pos
  have hseed := (Nat.odd_mul.mp hod).2.nat_add_dvd_pow_add_pow (2^(1048576*d)) 1
  rw [one_pow, ← pow_mul, Nat.mul_assoc, ← hj, ← form] at hseed
  obtain ⟨q,hq,small,ord,hd⟩ := primitive_seed (b := 1048576*d) (by positivity) (sq.squarefree_of_dvd hseed)
  have stronger := stronger_congruence hq (dvd_mul_of_dvd_left (by decide : 4 ∣ 1048576) d) ord hd
  exact ⟨q,hq,support q hq (small.trans hseed),small.trans hseed,by simpa [← Nat.mul_assoc] using ord,
    by simpa [← Nat.mul_assoc] using stronger⟩


/-- There are at least as many such primes as divisors of the odd multiplier. -/
theorem divisor_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) (level : padicValNat 2 n % 2097152 = 1048576) :
    (padicValNat 2 n / 1048576).divisors.card ≤ ((2^(padicValNat 2 n)+1).primeFactors.filter (fun q => q ∣ n ∧ 4194304 ∣ q-1)).card := by
  classical
  let D := (padicValNat 2 n / 1048576).divisors
  have witnesses := divisor_witnesses h hiff he level
  let f (d : D) := (witnesses d.val d.property).choose
  have spec (d : D) := (witnesses d.val d.property).choose_spec
  let g (d : D) : ((2^(padicValNat 2 n)+1).primeFactors.filter (fun q => q ∣ n ∧ 4194304 ∣ q-1)) := ⟨f d, Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨(spec d).1,(spec d).2.2.1, by positivity⟩,
     (spec d).2.1, (dvd_mul_right 4194304 d.val).trans (spec d).2.2.2.2⟩⟩
  apply Finset.card_le_card_of_injective (f := g)
  intro d e eq
  have same : f d = f e := congrArg Subtype.val eq
  have hd : orderOf (2 : ZMod (f d)) = 2097152*d.val := (spec d).2.2.2.1
  have he' : orderOf (2 : ZMod (f e)) = 2097152*e.val := (spec e).2.2.2.1
  rw [same, he'] at hd
  exact Subtype.ext (by omega)

private theorem bound_by_divisors {m B : ℕ} (hm : 0 < m)
    (hb : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B) : m ≤ (B+1)^m.divisors.card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 1 with rfl | hne
    · simp
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd hne
    have hkp : 0 < k := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hk; omega
    have hlt : k < m := by
      have pp := hp.two_le
      nlinarith [Nat.mul_le_mul_right k pp]
    have hkm : k ∣ m := ⟨p, by rw [hk, Nat.mul_comm]⟩
    have hs : k.divisors ⊂ m.divisors := Finset.ssubset_iff_of_subset (Nat.divisors_subset_of_dvd hm.ne' hkm) |>.mpr
      ⟨m, Nat.mem_divisors_self m hm.ne', fun hx => (Nat.not_le_of_lt hlt) (Nat.divisor_le hx)⟩
    have step := Finset.card_lt_card hs
    have prev := ih k hlt hkp (fun r hr hrk => hb r hr (hrk.trans hkm))
    have hpB := hb p hp ⟨k,hk⟩
    calc
      m = k*p := by rw [hk, Nat.mul_comm]
      _ ≤ (B+1)^k.divisors.card * (B+1) := Nat.mul_le_mul prev (by omega)
      _ = (B+1)^(k.divisors.card+1) := (pow_succ _ _).symm
      _ ≤ (B+1)^m.divisors.card := Nat.pow_le_pow_right (by omega) step

/-- Uniformly bound the number of high seed primes. -/
def H1 : Prop := ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → padicValNat 2 n % 2097152 = 1048576 →
    ((2^(padicValNat 2 n)+1).primeFactors.filter (fun q => q ∣ n ∧ 4194304 ∣ q-1)).card ≤ T

/-- Uniformly bound prime indices occurring as the odd part of a seed prime's order. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → padicValNat 2 n % 2097152 = 1048576 →
    ∀ r q : ℕ, r.Prime → q.Prime → q ∣ n → q ∣ 2^(padicValNat 2 n)+1 → orderOf (2 : ZMod q) = 2097152*r →
      4194304*r ∣ q-1 → r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨T, hc⟩ ⟨B,hb⟩
  refine ⟨1048576*(B+1)^T, fun n h hiff he level => ?_⟩
  let a := padicValNat 2 n
  let m := a / 1048576
  change a % 2097152 = 1048576 at level
  have hm : 0 < m := by dsimp [m]; omega
  have count : m.divisors.card ≤ T := (divisor_count h hiff he level).trans (hc n h hiff he level)
  have primeBound : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B := by
    intro p hp hd
    obtain ⟨q,hq,hqn,hqs,ord,cong⟩ := divisor_witnesses h hiff he level p (Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩)
    exact hb n h hiff he level p q hp hq hqn hqs ord cong
  have bound := (bound_by_divisors hm primeBound).trans (Nat.pow_le_pow_right (by omega : 0 < B+1) count)
  have form : a = 1048576*m := by dsimp [m]; omega
  exact form.trans_le (Nat.mul_le_mul_left _ bound)




end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R4
