import Digit6Verified

/-! Interval certificates for OEIS A131616. The suffix lookup, full modular
power, and one-exponent soundness proof are from RobVanProd's Digit6Verified. -/

namespace Digit6.ShortScan

private theorem trunc (x j : ℕ) : has (x % 1000^j) j = has x j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [has, pow_succ', Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, ih]

private theorem longer (x a b : ℕ) (h : has x a = true) : has x (a+b) = true := by
  induction a generalizing x with
  | zero => simp [has] at h
  | succ a ih =>
    simp only [Nat.succ_add, has, Bool.or_eq_true] at h ⊢
    exact h.imp_right (ih _)

def modulus := 1000^24

/-- Maintain only 72 decimal digits. Recompute the long suffix from the
exponent on the rare steps where the short suffix contains no six. -/
def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, k, x => (has x 24 || has (powR k) 68) && scan n (k+1) ((3*x)%modulus)

theorem sound (n k i : ℕ) (hi : i < n) (h : scan n k (3^k % modulus) = true) :
    6 ∈ Nat.digits 10 (3^(k+i)) := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases i with _ | i
    · have hit : has (3^k % m) 68 = true := by
        rcases h.1 with hshort | hlong
        · have dvd : modulus ∣ m := by decide +kernel
          have same := trunc (3^k % m) 24
          rw [show 1000^24 = modulus from rfl, Nat.mod_mod_of_dvd _ dvd] at same
          exact longer _ 24 44 (same ▸ hshort)
        · simpa only [powR_correct] using hlong
      apply scan_sound 1 k 0 (by decide)
      simp only [Digit6.scan, hit, Bool.and_self]
    · have step : 3*(3^k % modulus)%modulus = 3^(k+1)%modulus := by rw [Nat.mul_mod_mod, pow_succ']
      obtain ⟨_, hs⟩ := h
      rw [step] at hs
      simpa only [Nat.add_right_comm k 1 i, Nat.add_assoc] using ih (k+1) i (by omega) hs

private theorem seed (k : ℕ) : powR k % modulus = 3^k % modulus := by
  rw [powR_correct, Nat.mod_mod_of_dvd _ (by decide +kernel : modulus ∣ m)]

theorem interval_of_check (start len : ℕ)
    (h : scan len start (powR start % modulus) = true)
    (k : ℕ) (h₁ : start ≤ k) (h₂ : k < start+len) : 6 ∈ Nat.digits 10 (3^k) := by
  rw [seed] at h
  simpa only [show start+(k-start)=k by omega] using sound len start (k-start) (by omega) h

#print axioms interval_of_check
end Digit6.ShortScan
