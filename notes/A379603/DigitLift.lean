import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace DigitLift

/-- Digit j in base ten, counted from the units place. -/
def digit (v j : ℕ) := v / 10^j % 10

/-- Residues s modulo 10^j that survive the two digit tests, with k = s+c
and c one more than the square quotient. -/
def residues (c : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | j+1 =>
    (residues c j).flatMap fun a =>
      ((List.range 10).map fun d => a + 10^j*d).filter fun b =>
        6 ≤ digit ((b+c)^2) j && digit (2*b+c) j ≤ 3

private theorem same_digit {u v j : ℕ} (h : u ≡ v [MOD 10^j * 10]) :
    digit u j = digit v j := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self v]
  exact congrArg (fun t => t / 10^j) h

theorem mem_residues (s c j : ℕ)
    (lo : ∀ i < j, 6 ≤ digit ((s+c)^2) i)
    (hi : ∀ i < j, digit (2*s+c) i ≤ 3) :
    s % 10^j ∈ residues c j := by
  induction j with
  | zero => simp [residues, Nat.mod_one]
  | succ j ih =>
    rw [pow_succ]
    apply List.mem_flatMap.mpr
    refine ⟨s % 10^j, ih (fun i h => lo i (by omega)) (fun i h => hi i (by omega)), ?_⟩
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_map.mpr ⟨s / 10^j % 10, List.mem_range.mpr (Nat.mod_lt _ (by decide)), Nat.mod_mul.symm⟩
    · have e : s % (10^j*10) ≡ s [MOD 10^j*10] := Nat.mod_mod _ _
      have el := same_digit ((e.add_right c).pow 2)
      have eh := same_digit ((e.mul_left 2).add_right c)
      simpa [el, eh] using And.intro (lo j (by omega)) (hi j (by omega))

/-- Final pass tests the square quotient and every remaining low square digit. -/
def survivors (q n : ℕ) : List ℕ :=
  let c := q+1
  (residues c (n+2)).filter fun s =>
    (s+c)^2 / 10^(2*n+1) == q &&
    (List.range (2*n+1)).all fun j => 6 ≤ digit ((s+c)^2) j

theorem captured {n k q : ℕ} (h₅ : 5 ≤ n) (hq : q ≤ 25)
    (quot : k^2 / 10^(2*n+1) = q)
    (lo : ∀ i < 2*n+1, 6 ≤ k^2 % 10^(2*n+1) / 10^i % 10)
    (hi : ∀ i, (2*k-q-1) / 10^i % 10 ≤ 3)
    (hqpos : 2 ≤ q) : k-(q+1) ∈ survivors q n := by
  have hpow : 100 ≤ 10^n := by
    calc 100 = 10^2 := by decide
         _ ≤ 10^n := Nat.pow_le_pow_right (by decide) (by omega)
  have base : 10^(2*n+1) = 10 * (10^n)^2 := by rw [pow_succ', Nat.mul_comm 2 n, pow_mul]
  have upper := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide) : 0 < 10^(2*n+1))).mp
    (show k^2 / 10^(2*n+1) < 26 by omega)
  have lower := Nat.div_mul_le_self (k^2) (10^(2*n+1))
  rw [quot, base] at lower
  rw [base] at upper
  have ck : q+1 ≤ k := by
    by_contra! h
    have hk : k ≤ 25 := by omega
    have := Nat.pow_le_pow_left hk 2
    nlinarith [Nat.mul_le_mul_right (10*(10^n)^2) hqpos, Nat.pow_le_pow_left hpow 2]
  let s := k - (q+1)
  have ks : s+(q+1) = k := Nat.sub_add_cancel ck
  have kt : 2*s+(q+1) = 2*k-q-1 := by dsimp [s]; omega
  have small : s < 10^(n+2) := by
    rw [pow_add]; dsimp [s]
    by_contra! h
    have hh : 10^n*100 ≤ k := by omega
    nlinarith [Nat.pow_le_pow_left hh 2, (Nat.pow_pos (by decide) : 0 < 10^n)]
  have low (i : ℕ) (h : i < 2*n+1) : 6 ≤ digit ((s+(q+1))^2) i := by
    rw [ks]
    have dvd : 10^i*10 ∣ 10^(2*n+1) := by rw [← pow_succ]; exact pow_dvd_pow _ h
    simpa [digit, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd] using lo i h
  have member := mem_residues s (q+1) (n+2) (fun i h => low i (by omega))
    (fun i _ => by simpa [digit, kt] using hi i)
  rw [Nat.mod_eq_of_lt small] at member
  apply List.mem_filter.mpr
  refine ⟨member, ?_⟩
  change ((s+(q+1))^2 / 10^(2*n+1) == q && (List.range (2*n+1)).all (fun j => decide (6 ≤ digit ((s+(q+1))^2) j))) = true
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨by rw [ks, quot], low⟩

end DigitLift
