import Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

namespace PowerThreeSix
open Finset Filter
open scoped Topology

/-- Number of exceptions among exponents 0 through N-1. -/
def exceptions (N : ℕ) : ℕ :=
  ((range N).filter fun k => 6 ∉ Nat.digits 10 (3^k)).card

private theorem missing_digit {x : ℕ} (h : 6 ∉ Nat.digits 10 x) (i : ℕ) :
    x/10^i % 10 ≠ 6 := by
  induction i generalizing x with
  | zero =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · decide
    · rw [Nat.digits_def' (by decide) hx, List.mem_cons, not_or] at h
      simpa using fun e : x%10 = 6 => h.1 e.symm
  | succ i ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [Nat.digits_def' (by decide) hx, List.mem_cons, not_or] at h
      simpa [Nat.div_div_eq_div_mul, ← pow_succ'] using ih h.2

theorem clear_of_missing {x : ℕ} (h : 6 ∉ Nat.digits 10 x) (d : ℕ) :
    clear d x = true := by
  induction d with
  | zero => rfl
  | succ d ih => simp [clear, ih, missing_digit h d]

theorem exception_bound (j N : ℕ) :
    exceptions N ≤ (N / period j + 1) * (312 * 9^j) := by
  have hp : 0 < period j := by unfold period; positivity
  have hN : N ≤ period j * (N/period j+1) := by
    have := Nat.mod_lt N hp
    have := Nat.mod_add_div N (period j)
    rw [Nat.mul_add_one]; omega
  rw [← mult_count]
  unfold exceptions countTo
  rw [sum_boole]
  exact card_le_card fun k hk => by
    obtain ⟨hk,h⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hk).trans_le hN), clear_of_missing h _⟩

/-- The proportion of powers of three omitting 6 tends to zero. -/
theorem exception_density_zero :
    Tendsto (fun N : ℕ => (exceptions N : ℝ)/N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (9/10 : ℝ) < 1)
  refine ⟨period j, fun N hN => ?_⟩
  have hp : 0 < period j := by unfold period; positivity
  have bound := exception_bound j N
  have nb : (N/period j + 1) * period j ≤ 2*N := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self N (period j)
    omega
  have c : exceptions N * period j ≤ 2*N*(312*9^j) := by
    calc exceptions N * period j ≤ ((N/period j+1)*period j)*(312*9^j) := by
           simpa only [Nat.mul_right_comm] using Nat.mul_le_mul_right (period j) bound
         _ ≤ _ := Nat.mul_le_mul_right _ nb
  have hNr : (0:ℝ) < N := by exact_mod_cast hp.trans_le hN
  have hpr : (0:ℝ) < period j := by exact_mod_cast hp
  have cr : (exceptions N : ℝ) * period j ≤ 2*(N:ℝ)*(312*9^j) := by exact_mod_cast c
  have rate : (exceptions N : ℝ) / N ≤ (624/500:ℝ) * (9/10)^j := by
    rw [div_pow]
    apply (div_le_iff₀ hNr).mpr
    rw [show (624 / 500 : ℝ) * (9^j / 10^j) * N = (2*N*(312*9^j))/(500*10^j) by ring]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [period] using cr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith [show (0:ℝ) ≤ (9/10:ℝ)^j by positivity]

theorem billion_block : countTo 6 1000000000 = 331619184 := by
  exact mult_count 6 2

#print axioms exception_density_zero
#print axioms billion_block

end PowerThreeSix
