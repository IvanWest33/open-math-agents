import Count
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

namespace SixteenSuffix
open Finset Filter
open scoped Topology

/-- All exponents below N for which every decimal place avoids 1,2,4,8. -/
noncomputable def exceptions (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun k => ∀ i : ℕ, 16^k / 10^i % 10 ∈ allowed)

private theorem mod_digit {x i w : ℕ} (h : i < w) :
    x%10^w / 10^i % 10 = x / 10^i % 10 := by
  obtain ⟨b,rfl⟩ : ∃ b, w=i+(b+1) := ⟨w-i-1,by omega⟩
  rw [pow_add,Nat.mod_mul_right_div_self,pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 10 (10^b))]

private theorem stable {w k : ℕ} (hw : 0<w) (hk : w ≤ k) :
    ∀ K, ∃ n ≥ K, 16^n % 10^w = 16^k % 10^w := by
  apply (suffix_criterion w _ hw (Nat.mod_lt _ (by positivity))).2
  have fac : 10^w = 2^w * 5^w := mul_pow 2 5 w
  have h₂ : 2^w ∣ 16^k := by
    rw [show 16=2^4 by decide,← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have h₅ : 5 ∣ 10^w := dvd_trans (by decide : 5∣10) (dvd_pow_self _ hw.ne')
  constructor
  · rw [fac]
    exact (Nat.dvd_mod_iff (dvd_mul_right _ _)).2 h₂
  · rw [Nat.mod_mod_of_dvd _ h₅]
    change 16^k ≡ 1 [MOD 5]
    simpa only [one_pow] using (show 16 ≡ 1 [MOD 5] by decide).pow k

theorem suffix_injective (d : ℕ) {k l : ℕ} (hk : k < 5^(d+1)) (hl : l < 5^(d+1))
    (eq : 16^k % 10^(d+2) = 16^l % 10^(d+2)) : k = l := by
  have e : 16^k ≡ 16^l [MOD 10^(d+2)] := eq
  have e5 := e.of_dvd (pow_dvd_pow_of_dvd (by decide : 5∣10) (d+2))
  have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e5
  push_cast at cast
  exact pow_injOn_Iio_orderOf (x:=(16:ZMod (5^(d+2))))
    (by simpa [order_sixteen] using hk) (by simpa [order_sixteen] using hl) cast

/-- One exponent per bad suffix suffices throughout an exponentially long interval. -/
theorem scale_bound (d N : ℕ) (hN : N ≤ 5^(d+1)) :
    (exceptions N).card ≤ d+2+4*3^d := by
  classical
  let S := (exceptions N).filter fun k => d+2 ≤ k
  let f (k : ℕ) := 16^k%10^(d+2)
  have bound : S.card ≤ (badSuffixes (d+1)).card := by
    apply card_le_card_of_injOn f
    · intro k hk
      obtain ⟨h,hk⟩ := mem_filter.mp hk
      obtain ⟨_,miss⟩ := mem_filter.mp (show k ∈ exceptions N from h)
      apply (mem_badSuffixes (d+1) _).2
      refine ⟨stable (by omega) hk, fun i hi => ?_⟩
      dsimp [f]
      rw [mod_digit hi]
      exact miss i
    · intro k hk l hl eq
      have mem (t : ℕ) (ht : t ∈ S) : t < 5^(d+1) :=
        (mem_range.mp (mem_filter.mp (show t ∈ exceptions N from (mem_filter.mp ht).1)).1).trans_le hN
      exact suffix_injective d (mem _ hk) (mem _ hl) eq
  have cover : exceptions N ⊆ range (d+2) ∪ S := by
    intro k hk
    by_cases h : k < d+2
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,by omega⟩)
  have card := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at card
  rw [bad_suffix_count] at bound
  omega

theorem exception_density_zero :
    Tendsto (fun N : ℕ => ((exceptions N).card:ℝ)/N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ)<ε/6)
    (by norm_num : (3/5:ℝ)<1)
  refine ⟨5^j, fun N hN => ?_⟩
  let d := Nat.log 5 N
  have pos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hlow : 5^d ≤ N := Nat.pow_log_le_self _ pos.ne'
  have high : N ≤ 5^(d+1) := (Nat.lt_pow_succ_log_self (by decide) N).le
  have hjd : j ≤ d := Nat.le_log_of_pow_le (by decide) hN
  have small (k : ℕ) : k+2 ≤ 2*3^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      have hp : 0 < 3^k := by positivity
      omega
  have num : (exceptions N).card ≤ 6*3^d := by
    have := scale_bound d N high
    have := small d
    omega
  have rat : ((exceptions N).card:ℝ)/N ≤ 6*(3/5:ℝ)^d := by
    rw [div_pow]
    apply (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ)<N)).2
    calc
      ((exceptions N).card:ℝ) ≤ 6*(3:ℝ)^d := by exact_mod_cast num
      _ = 6*((3:ℝ)^d/5^d)*(5^d) := by field_simp
      _ ≤ 6*((3:ℝ)^d/5^d)*(N:ℝ) := by gcongr; exact_mod_cast hlow
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  have powle := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤3/5) (by norm_num : (3/5:ℝ)≤1) hjd
  linarith

#print axioms scale_bound
#print axioms exception_density_zero
end SixteenSuffix
