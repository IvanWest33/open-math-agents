import Mathlib

/-! A local-to-global test for a divisor congruent to two modulo three. -/
namespace Q3Cube

def HasRoot (n : ℕ) : Prop := ∃ x : ZMod n, x^2+x+1=0

private theorem root_descends {a b : ℕ} (h : a ∣ b) (hr : HasRoot b) : HasRoot a := by
  obtain ⟨x,hx⟩ := hr
  let f := ZMod.castHom h (ZMod a)
  exact ⟨f x, by simpa using congrArg f hx⟩

private theorem root_product {a b : ℕ} (h : a.Coprime b) (ra : HasRoot a) (rb : HasRoot b) :
    HasRoot (a*b) := by
  obtain ⟨x,hx⟩ := ra
  obtain ⟨y,hy⟩ := rb
  let e := ZMod.chineseRemainder h
  refine ⟨e.symm (x,y), e.injective ?_⟩
  simp only [map_add,map_pow,map_one,map_zero,e.apply_symm_apply]
  exact Prod.ext hx hy

private theorem root_prime_power {p e : ℕ} (hp : p.Prime) (he : 0<e) (h3 : p%3=1) :
    HasRoot (p^e) := by
  let inst : Fact p.Prime := ⟨hp⟩
  let nn : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let red := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have unit_of_red (z : ZMod (p^e)) (hn : red z ≠ 0) : IsUnit z := by
    rw [← ZMod.natCast_zmod_val z]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr
    intro h
    apply hn
    rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h
  have card : 3 ∣ Fintype.card (ZMod (p^e))ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp he]
    exact dvd_mul_of_dvd_right (show 3 ∣ p-1 by omega) _
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod (p^e))ˣ) 3 card
  have cub : (u : ZMod (p^e))^3 = 1 := by
    exact congrArg Units.val (hu ▸ pow_orderOf_eq_one u : u^3=1)
  have ne1 : (u : ZMod (p^e)) ≠ 1 := by
    intro h
    have eu : u=1 := Units.ext h
    simp [eu] at hu
  let x : ZMod (p^e) := u
  have fac : (x-1)*(x^2+x+1)=0 := by dsimp [x]; linear_combination cub
  refine ⟨x,?_⟩
  by_cases hr : red (x-1)=0
  · have hr1 : red x = 1 := by simpa using sub_eq_zero.mp (show red x-1=0 by simpa using hr)
    have three : (3 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
      omega
    have hunit := unit_of_red (x^2+x+1) (by simpa [hr1] using (show (1:ZMod p)+1+1≠0 by convert three using 1; ring))
    have hz : x-1=0 := hunit.mul_right_cancel (by simpa using fac)
    exact (ne1 (sub_eq_zero.mp hz)).elim
  · exact (unit_of_red _ hr).mul_left_cancel (by simpa using fac)

private theorem one_mod_three_of_root {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (hr : HasRoot p) :
    p%3=1 := by
  obtain ⟨x,hx⟩ := hr
  let inst : Fact p.Prime := ⟨hp⟩
  have nz : x≠0 := by rintro rfl; simp at hx
  have ne1 : x≠1 := by
    rintro rfl
    have h : ((3:ℕ):ZMod p)=0 := by push_cast; linear_combination hx
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have cub : x^3=1 := by linear_combination (x-1)*hx
  have ord := orderOf_eq_prime cub ne1
  have div := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at div
  have := hp.two_le
  omega

/-- This includes repeated prime factors of the modulus. -/
theorem root_iff {n : ℕ} (hn : n ≠ 0) (h3 : ¬3 ∣ n) :
    HasRoot n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p%3=1 := by
  constructor
  · intro h p hp hd
    exact one_mod_three_of_root hp (fun e => h3 (e ▸ hd)) (root_descends hd h)
  · intro H
    induction n using Nat.recOnPrimePow with
    | zero => contradiction
    | one => exact ⟨0,Subsingleton.elim _ _⟩
    | prime_pow_mul a p e hp nd he ih =>
      have hpa : p ∣ p^e*a := (dvd_pow_self _ he.ne').trans (dvd_mul_right _ _)
      have ha := dvd_mul_left a (p^e)
      apply root_product ((hp.coprime_iff_not_dvd.mpr nd).pow_left e) (root_prime_power hp he (H p hp hpa))
      exact ih (by rintro rfl; simp at hn) (fun d => h3 (d.trans ha)) (fun r hr d => H r hr (d.trans ha))

-- Prime extraction follows the parent reduction, PR #45399.
private theorem prime_two_mod_three {x : ℕ} (hx : x % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p % 3 = 2 := by
  have aux : ∀ l : List ℕ, l.prod % 3 = 2 → ∃ p ∈ l, p%3=2 := by
    intro l
    induction l with
    | nil => decide
    | cons a l ih =>
      simp only [List.prod_cons]
      intro h
      by_cases ha : a%3=2
      · exact ⟨a,List.mem_cons_self,ha⟩
      have hb : l.prod%3=2 := by
        by_contra hb
        have ha' : a%3 = 0 ∨ a%3 = 1 := by omega
        have hb' : l.prod%3 = 0 ∨ l.prod%3 = 1 := by omega
        rw [Nat.mul_mod] at h
        rcases ha' with ha|ha <;> rcases hb' with hb|hb <;> simp [ha,hb] at h
      obtain ⟨p,hp,hr⟩ := ih hb
      exact ⟨p,List.mem_cons_of_mem _ hp,hr⟩
  have hx0 : x ≠ 0 := by omega
  obtain ⟨p,hp,hr⟩ := aux x.primeFactorsList (by rwa [Nat.prod_primeFactorsList hx0])
  exact ⟨p,Nat.prime_of_mem_primeFactorsList hp,
    (Nat.mem_primeFactorsList_iff_dvd hx0 (Nat.prime_of_mem_primeFactorsList hp)).mp hp,hr⟩

theorem divisor_iff_no_root {n : ℕ} (hn : n ≠ 0) (h3 : ¬3 ∣ n) :
    (∃ x : ℕ, x % 3 = 2 ∧ x ∣ n) ↔ ¬HasRoot n := by
  rw [root_iff hn h3]
  constructor
  · rintro ⟨x, hx, hd⟩ H
    obtain ⟨p, hp, hpx, hres⟩ := prime_two_mod_three hx
    have := H p hp (hpx.trans hd)
    omega
  · intro H
    push Not at H
    obtain ⟨p, _, hd, hne⟩ := H
    have hnz : ¬3 ∣ p := fun h => h3 (h.trans hd)
    exact ⟨p, by omega, hd⟩

theorem at_level {q k : ℕ} (hq : Odd q) :
    (∃ x : ℕ, x % 3 = 2 ∧ x ∣ (2^(2*q^k)+1)/5) ↔ ¬HasRoot ((2^(2*q^k)+1)/5) := by
  rw [pow_mul, show (2:ℕ)^2=4 by decide]
  have hd := hq.pow (n := k)
  have h5 : 5 ∣ 4^(q^k)+1 := by simpa using hd.nat_add_dvd_pow_add_pow 4 1
  have hpos : 1 ≤ q^k := hd.pos
  have hle : 4 ≤ 4^(q^k) := by simpa using (Nat.pow_le_pow_right (by decide : 0<4) hpos)
  apply divisor_iff_no_root (by omega)
  intro h
  have eq := Nat.div_mul_cancel h5
  have hm := (show 4 ≡ 1 [MOD 3] by decide).pow (q^k)
  simp only [one_pow, Nat.ModEq] at hm
  omega

/-- Completing the square gives a second form of the obstruction for odd moduli. -/
theorem root_iff_square {n : ℕ} (hn : Odd n) :
    HasRoot n ↔ ∃ y : ZMod n, y^2 = -3 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨2*x+1, by linear_combination 4*hx⟩
  · rintro ⟨y, hy⟩
    have unit : IsUnit (2 : ZMod n) := by
      exact (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)
    let u := unit.unit
    have hu : (u : ZMod n) = 2 := unit.unit_spec
    let x := (y-1) * (↑(u⁻¹) : ZMod n)
    have hx : 2*x = y-1 := by
      dsimp [x]
      rw [← hu, mul_left_comm, Units.mul_inv, mul_one]
    have square : 4*(x^2+x+1)=0 := by
      linear_combination (2*x+y+1)*hx + hy
    have four : IsUnit (4 : ZMod n) := by convert unit.pow 2 using 1; norm_num
    exact ⟨x, four.mul_left_cancel (by simpa using square)⟩

/-- The assigned divisor exists at this exponent exactly when -3 has no square root. -/
theorem at_level_square {q k : ℕ} (hq : Odd q) :
    (∃ x : ℕ, x % 3 = 2 ∧ x ∣ (2^(2*q^k)+1)/5) ↔
      ¬∃ y : ZMod ((2^(2*q^k)+1)/5), y^2 = -3 := by
  rw [at_level hq]
  apply not_congr
  apply root_iff_square
  have hd := hq.pow (n := k)
  have h5 : 5 ∣ 4^(q^k)+1 := by simpa using hd.nat_add_dvd_pow_add_pow 4 1
  rw [pow_mul, show (2:ℕ)^2=4 by decide]
  have eq := Nat.div_mul_cancel h5
  have hm := (show 4 ≡ 0 [MOD 2] by decide).pow (q^k)
  simp only [zero_pow hd.pos.ne', Nat.ModEq] at hm
  exact Nat.odd_iff.mpr (by omega)

#print axioms at_level_square
#print axioms root_iff
#print axioms at_level
end Q3Cube
