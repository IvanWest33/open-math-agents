import Mathlib

/-! Two new prime divisors at every step of the prime-power sequence. -/
namespace Q3Layers

private theorem index_not_divisor {q : ℕ} (hq : q.Prime) (large : 5 < q) (k : ℕ) :
    ¬q ∣ 4^(q^k)+1 := by
  let inst : Fact q.Prime := ⟨hq⟩
  have frob (i : ℕ) : (4 : ZMod q)^(q^i) = 4 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  intro h
  have t := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at t
  rw [frob] at t
  have five : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by push_cast; linear_combination t)
  exact (by omega : ¬q ≤ 5) (Nat.le_of_dvd (by decide) five)

private theorem layer_split {q : ℕ} (hq : q.Prime) (large : 5 < q) (k : ℕ) :
    ∃ L : ℕ, 4^(q^(k+1))+1 = (4^(q^k)+1)*L ∧ (4^(q^k)+1).Coprime L := by
  have qo := hq.odd_of_ne_two (by omega)
  let x := 4^(q^k)
  obtain ⟨L, eq⟩ := qo.nat_add_dvd_pow_add_pow x 1
  rw [one_pow] at eq
  refine ⟨L,by simpa [x, pow_succ, pow_mul] using eq, ?_⟩
  change (x+1).Coprime L
  apply Nat.coprime_of_dvd
  intro p hp old newd
  have nx : ¬p ∣ x := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp old)
  have ht : 2 ∣ x := (dvd_pow_self 2 (by decide : 2 ≠ 0)).trans
    (dvd_pow_self 4 (pow_ne_zero _ hq.ne_zero))
  have np2 : p ≠ 2 := by rintro rfl; omega
  have nq : ¬p ∣ q := by
    intro div
    have eqp := (Nat.prime_dvd_prime_iff_eq hp hq).mp div
    subst p
    exact index_not_divisor hq large k old
  let inst : Fact p.Prime := ⟨hp⟩
  have hv := padicValNat.pow_add_pow (hp.odd_of_ne_two np2) old nx (n := q) qo
  have lpos : L ≠ 0 := by intro e; rw [e,mul_zero] at eq; omega
  rw [one_pow, eq, padicValNat.mul (by omega) lpos, padicValNat.eq_zero_of_not_dvd nq] at hv
  have npos := (dvd_iff_padicValNat_ne_zero lpos).mp newd
  omega

private theorem new_prime {A B L : ℕ} (bound : B < A) (hpos : 0 < B)
    (div : A ∣ B*L) (cop : B.Coprime L) : ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ ¬p ∣ B := by
  by_contra! bad
  have ac : A.Coprime L := Nat.coprime_of_dvd (fun p hp ha hl =>
    (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (bad p hp ha) hl) cop)
  exact (Nat.not_le_of_lt bound) (Nat.le_of_dvd hpos (ac.dvd_of_dvd_mul_right div))

private theorem primitive_order {q p k : ℕ} (hq : q.Prime) (large : 5 < q)
    (hp : p.Prime) (hd : p ∣ 4^(q^(k+1))+1) (old : ¬p ∣ 4^(q^k)+1) :
    orderOf (2 : ZMod p) = 4*q^(k+1) := by
  let inst : Fact p.Prime := ⟨hp⟩
  have po : 2 ∣ 4^(q^(k+1)) := (show 2 ∣ 4 by decide).trans (dvd_pow_self 4 (pow_ne_zero _ hq.ne_zero))
  have p2 : p ≠ 2 := by rintro rfl; omega
  have nz : (2 : ZMod p) ≠ 0 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
  have zz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at zz
  have neg : (2 : ZMod p)^(2*q^(k+1)) = -1 := by
    rw [pow_mul, show (2 : ZMod p)^2 = 4 by ring]; linear_combination zz
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
  · rw [show 4*q^(k+1) = 2*q^(k+1)*2 by ring, pow_mul, neg]; norm_num
  · intro r hr rd
    rcases hr.dvd_mul.mp rd with h | h
    · have e : r=2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
        (hr.dvd_of_dvd_pow (show r ∣ 2^2 from h))
      subst r
      rw [show 4*q^(k+1)/2 = 2*q^(k+1) by omega, neg]
      intro eq; apply nz; linear_combination -eq
    · have e := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)
      subst r
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ hq.pos]
      intro eq
      have sq : ((2 : ZMod p)^(2*q^k))^2 = 1 := by rwa [← pow_mul, show 2*q^k*2=4*q^k by ring]
      rcases sq_eq_one_iff.mp sq with one | minus
      · rw [pow_succ, ← Nat.mul_assoc, pow_mul, one, one_pow] at neg
        apply nz; linear_combination neg
      · apply old
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        rw [pow_mul, show (2 : ZMod p)^2 = 4 by ring] at minus
        linear_combination minus

/-- Both Aurifeuillean factors supply a new prime of the exact order. -/
theorem two_primitive {q : ℕ} (hq : q.Prime) (large : 5 < q) (k : ℕ) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ p ∣ 4^(q^(k+1))+1 ∧ r ∣ 4^(q^(k+1))+1 ∧
      orderOf (2 : ZMod p) = 4*q^(k+1) ∧ orderOf (2 : ZMod r) = 4*q^(k+1) := by
  let s := q^k
  let d := q^(k+1)
  have ho : Odd d := (hq.odd_of_ne_two (by omega)).pow
  obtain ⟨t,ht⟩ := ho
  have s0 : 0 < s := pow_pos hq.pos k
  have de : d = s*q := pow_succ _ _
  have big : 2*s+1 ≤ t := by nlinarith [Nat.mul_le_mul_left s (show 6 ≤ q by omega)]
  let z := 2^t
  have zz : 2*(4^s) ≤ z := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) big
    rw [pow_succ, pow_mul, show (2:ℕ)^2 = 4 by decide, Nat.mul_comm (4^s) 2] at hh
    exact hh
  let A := 2*z*z+1-2*z
  let B := 2*z*z+1+2*z
  have pos : 0 < 4^s := by positivity
  have z2 : 2 ≤ z := by omega
  have aeq : A+2*z = 2*z*z+1 := Nat.sub_add_cancel (by nlinarith [Nat.mul_le_mul_left (2*z) (show 1 ≤ z by omega)])
  have ident : A*B = 4^d+1 := by
    rw [ht, pow_add, pow_one, Nat.mul_comm 2 t, pow_mul]
    have zpow : 4^t=z^2 := by dsimp [z]; rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    rw [zpow]
    dsimp [B]
    nlinarith only [congrArg (fun n : ℕ => n*(2*z*z+1)) aeq, congrArg (fun n : ℕ => n*(2*z)) aeq]
  obtain ⟨L, eq, cop⟩ := layer_split hq large k
  change 4^d+1 = (4^s+1)*L at eq
  have ma : 4^s+1 < A := by nlinarith [Nat.mul_le_mul_left z z2]
  have mb : 4^s+1 < B := by dsimp [B]; omega
  have aD : A ∣ 4^d+1 := ident ▸ dvd_mul_right A B
  have bD : B ∣ 4^d+1 := ident ▸ dvd_mul_left B A
  obtain ⟨p,hp,hpa,hpo⟩ := new_prime ma (by positivity) (eq ▸ aD) cop
  obtain ⟨r,hr,hrb,hro⟩ := new_prime mb (by positivity) (eq ▸ bD) cop
  have dp := hpa.trans aD
  have dr := hrb.trans bD
  refine ⟨p,r,hp,hr,?_,dp,dr,primitive_order hq large hp dp hpo,primitive_order hq large hr dr hro⟩
  rintro rfl
  have dif : B = A+4*z := by dsimp [B]; omega
  rw [dif] at hrb
  have h4 := (Nat.dvd_add_right hpa).mp hrb
  have ht2 : 4*z=2^(t+2) := by rw [pow_add]; dsimp [z]; ring
  have pe := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (ht2 ▸ h4))
  subst p
  have even : 2 ∣ 4^d := (show 2 ∣ 4 by decide).trans (dvd_pow_self 4 (Odd.pos ⟨t,ht⟩).ne')
  omega

#print axioms two_primitive
end Q3Layers

