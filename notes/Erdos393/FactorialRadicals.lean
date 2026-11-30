import Mathlib

/-! A necessary condition for the square formulation of Erdős problem 393.
This is the consecutive-factor instance of the obstruction behind Luca's
conditional result on polynomial values equal to factorials. -/

namespace FactorialRadicals

open Filter

/-- The radical of a factorial is precisely its primorial. -/
theorem factorial_radical (n : ℕ) : n.factorial.primeFactors.prod id = primorial n := by
  have h : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hd, _⟩
      exact ⟨hp.dvd_factorial.mp hd, hp⟩
    · rintro ⟨hle, hp⟩
      exact ⟨hp, hp.dvd_factorial.mpr hle, Nat.factorial_ne_zero n⟩
  rw [h, primorial_eq_prod_primesLE]
  rfl

/-- Arbitrarily large square witnesses yield consecutive integers whose
larger member exceeds any fixed polynomial bound in the radical of the product. -/
theorem exceeds_radical_powers
    (hsq : ∀ N : ℕ, ∃ n ≥ N, ∃ y : ℕ, y ^ 2 = 4 * n.factorial + 1)
    (C e N : ℕ) :
    ∃ n ≥ N, ∃ k : ℕ, n.factorial = k * (k + 1) ∧
      C * ((k * (k + 1)).primeFactors.prod id) ^ e < k + 1 := by
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (Nat.eventually_mul_pow_lt_factorial_sub (C ^ 2) ((4 ^ e) ^ 2) 0)
  obtain ⟨n, hn, y, hy⟩ := hsq (max M N)
  have hg := hM n ((le_max_left _ _).trans hn)
  simp only [Nat.sub_zero] at hg
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' y
  · subst y
    ring_nf at hy
    omega
  · subst y
    have heq : n.factorial = k * (k + 1) := by nlinarith
    refine ⟨n, (le_max_right _ _).trans hn, k, heq, ?_⟩
    rw [← heq, factorial_radical]
    have hrad := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (primorial_le_four_pow n) e)
    refine lt_of_le_of_lt hrad ?_
    have hs : (C * (4 ^ n) ^ e) ^ 2 < n.factorial := by
      convert hg using 1
      ring_nf
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    nlinarith [heq]

#print axioms exceeds_radical_powers

end FactorialRadicals
