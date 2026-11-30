import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-! Which decimal suffixes arise arbitrarily far along the powers of 16? -/
namespace SixteenSuffix

private theorem one_five (n : ℕ) : 16^n ≡ 1 [MOD 5] := by
  simpa only [one_pow] using (show 16 ≡ 1 [MOD 5] by decide).pow n

theorem order_sixteen (d : ℕ) : orderOf (16 : ZMod (5^(d+1))) = 5^d := by
  convert ZMod.orderOf_one_add_mul_prime (p:=5) (by decide) (by decide) 3 (by decide) d using 2; norm_num

private theorem five_part (d s : ℕ) (hs : s%5=1) :
    ∃ i < 5^d, 16^i ≡ s [MOD 5^(d+1)] := by
  let M := 5^(d+1)
  have fac : M = 5^d * 5 := pow_succ ..
  have pos : 0 < M := by dsimp [M]; positivity
  have keep (a : ℕ) : a % M % 5 = a % 5 := Nat.mod_mod_of_dvd _ (fac ▸ dvd_mul_left _ _)
  let f (i : Fin (5^d)) : Fin (5^d) := ⟨(16^i.val % M)/5, by
    apply (Nat.div_lt_iff_lt_mul (by decide)).2
    rw [← fac]; exact Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro i j he
    have quot := congrArg Fin.val he
    change (16^i.val%M)/5 = (16^j.val%M)/5 at quot
    have hi : 16^i.val%M%5=1 := (keep _).trans (one_five i.val)
    have hj : 16^j.val%M%5=1 := (keep _).trans (one_five j.val)
    have eq : 16^i.val ≡ 16^j.val [MOD M] := by unfold Nat.ModEq; omega
    have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
    push_cast at cast
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x:=(16:ZMod (5^(d+1)))) _ _ cast
    · simp [order_sixteen]
    · simp [order_sixteen]
  let v : Fin (5^d) := ⟨s%M/5, (Nat.div_lt_iff_lt_mul (by decide)).2 (fac ▸ Nat.mod_lt _ pos)⟩
  obtain ⟨i,h⟩ := Finite.surjective_of_injective inj v
  have quot := congrArg Fin.val h
  change (16^i.val%M)/5 = (s%M)/5 at quot
  have a : 16^i.val%M%5=1 := (keep _).trans (one_five i.val)
  have b := (keep s).trans hs
  refine ⟨i.val,i.isLt,?_⟩
  change 16^i.val%M = s%M
  omega

private theorem two_part {n w : ℕ} (hn : w ≤ n) : 2^w ∣ 16^n := by
  rw [show 16=2^4 by decide,← pow_mul]
  exact pow_dvd_pow 2 (by omega)

theorem suffix_criterion (w s : ℕ) (hw : 0 < w) (hs : s < 10^w) :
    (∀ K : ℕ, ∃ n ≥ K, 16^n % 10^w = s) ↔ 2^w ∣ s ∧ s%5=1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  let w := d+1
  have fac : 10^w = 2^w*5^w := (mul_pow 2 5 w)
  have cp : Nat.Coprime (2^w) (5^w) := ((show Nat.Coprime 2 5 by decide).pow_left w).pow_right w
  constructor
  · intro h
    obtain ⟨n,hn,hit⟩ := h w
    have eq : 16^n ≡ s [MOD 10^w] := hit.trans (Nat.mod_eq_of_lt hs).symm
    rw [fac,← Nat.modEq_and_modEq_iff_modEq_mul cp] at eq
    refine ⟨Nat.modEq_zero_iff_dvd.mp (eq.1.symm.trans (Nat.modEq_zero_iff_dvd.mpr (two_part hn))),?_⟩
    have hfive := eq.2.of_dvd (show 5 ∣ 5^w by dsimp [w]; rw [pow_succ]; exact dvd_mul_left _ _)
    exact hfive.symm.trans (one_five n)
  · rintro ⟨h2,h5⟩ K
    obtain ⟨i,hi,he⟩ := five_part d s h5
    let n := i+5^d*(K+w)
    have hp : 0 < 5^d := by positivity
    have hlarge : K+w ≤ n := by
      have := Nat.mul_le_mul_right (K+w) hp
      dsimp [n]; omega
    have cycle : 16^(5^d) ≡ 1 [MOD 5^w] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      rw [← order_sixteen d]
      exact pow_orderOf_eq_one _
    have h5n : 16^n ≡ s [MOD 5^w] := by
      change 16^(i+5^d*(K+w)) ≡ s [MOD 5^w]
      rw [pow_add 16, pow_mul 16]
      exact ((cycle.pow (K+w)).mul_left (16^i)).trans (by simpa using he)
    have h2n := (Nat.modEq_zero_iff_dvd.mpr (two_part (by omega : w ≤ n))).trans
      (Nat.modEq_zero_iff_dvd.mpr h2).symm
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨h2n,h5n⟩
    rw [← fac] at eq
    change 16^n % 10^w = s % 10^w at eq
    exact ⟨n,by omega,eq.trans (Nat.mod_eq_of_lt hs)⟩

#print axioms suffix_criterion
end SixteenSuffix
