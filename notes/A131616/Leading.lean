import Mathlib.Tactic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Digits.Defs

/-! A leading six along every exponent class modulo 500 in at most 25 tries.
The interval endpoints in the finite certificate are scaled by 1000. -/
namespace LeadingSix

private structure Row where
  a : ℕ
  b : ℕ
  j : ℕ
  h : ℕ
deriving DecidableEq

private def rows : List Row := [
  ⟨1000,1101,5,1192⟩, ⟨1101,1180,21,5009⟩, ⟨1180,1310,12,2862⟩,
  ⟨1310,1456,3,715⟩, ⟨1456,1560,19,4532⟩, ⟨1560,1733,10,2385⟩,
  ⟨1733,1925,1,238⟩, ⟨1925,2062,17,4055⟩, ⟨2062,2291,8,1908⟩,
  ⟨2291,2454,24,5725⟩, ⟨2454,2727,15,3578⟩, ⟨2727,3029,6,1431⟩,
  ⟨3029,3245,22,5248⟩, ⟨3245,3605,13,3101⟩, ⟨3605,4004,4,954⟩,
  ⟨4004,4290,20,4771⟩, ⟨4290,4766,11,2624⟩, ⟨4766,5294,2,477⟩,
  ⟨5294,5672,18,4294⟩, ⟨5672,6301,9,2147⟩, ⟨6301,7000,0,0⟩,
  ⟨7000,7499,16,3817⟩, ⟨7499,8331,7,1670⟩, ⟨8331,8926,23,5487⟩,
  ⟨8926,9915,14,3340⟩, ⟨9915,10000,5,1193⟩]

private def tiled : ℕ → List Row → ℕ → Bool
  | a, [], z => a == z
  | a, r::rs, z => (a == r.a) && tiled r.b rs z

private theorem tile_hit {t z : ℕ} (ht : t < z) (rs : List Row) (a : ℕ)
    (ha : a ≤ t) (h : tiled a rs z = true) : ∃ r ∈ rs, r.a ≤ t ∧ t < r.b := by
  induction rs generalizing a with
  | nil =>
    simp [tiled] at h
    omega
  | cons r rs ih =>
    simp only [tiled, Bool.and_eq_true, beq_iff_eq] at h
    by_cases e : t < r.b
    · exact ⟨r, List.mem_cons_self, h.1 ▸ ha, e⟩
    · obtain ⟨v,hv,hit⟩ := ih r.b (by omega) h.2
      exact ⟨v,List.mem_cons_of_mem r hv,hit⟩

private theorem cover (t : Fin 10000) (ht : 1000 ≤ t.val) :
    rows.any (fun r => decide (r.a ≤ t.val ∧ t.val < r.b)) = true := by
  obtain ⟨r,hr,hit⟩ := tile_hit t.isLt rows 1000 ht (by decide +kernel)
  exact List.any_eq_true.mpr ⟨r,hr,by simpa using hit⟩

private theorem endpoints : rows.all (fun r => decide (r.j < 25 ∧
    6000 * 10^r.h ≤ r.a * 3^(500*r.j) ∧
    r.b * 3^(500*r.j) ≤ 7000 * 10^r.h)) = true := by
  decide +kernel

/-- Among any 25 successive products by 3^500, a positive starting integer
reaches an integer whose most significant decimal digit is six. -/
theorem leading_from (n : ℕ) (pos : 0 < n) : ∃ j < 25, ∃ e : ℕ,
    6 * 10^e ≤ n*3^(500*j) ∧ n*3^(500*j) < 7 * 10^e := by
  let d := Nat.log 10 n
  let q := 10^d
  have qp : 0 < q := by dsimp [q]; positivity
  have lower : q ≤ n := Nat.pow_log_le_self 10 pos.ne'
  have upper : n < 10*q := by simpa [q,d,pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1<10) n
  let t := 1000*n/q
  have tl : 1000 ≤ t := (Nat.le_div_iff_mul_le qp).2 (by omega)
  have tu : t < 10000 := (Nat.div_lt_iff_lt_mul qp).2 (by omega)
  obtain ⟨r,hr,hm⟩ := List.any_eq_true.mp (cover ⟨t,tu⟩ tl)
  simp only [decide_eq_true_eq] at hm
  have hrange : r.a*q ≤ 1000*n := (Nat.le_div_iff_mul_le qp).1 hm.1
  have hupper : 1000*n < r.b*q := (Nat.div_lt_iff_lt_mul qp).1 hm.2
  have hrow := List.all_eq_true.mp endpoints r hr
  simp only [decide_eq_true_eq] at hrow
  obtain ⟨hj,hlo,hhi⟩ := hrow
  let p := 3^(500*r.j)
  have pp : 0 < p := by dsimp [p]; positivity
  have left : 6000 * (10^r.h*q) ≤ 1000*(n*p) := calc
    _ = (6000*10^r.h)*q := by ring
    _ ≤ (r.a*p)*q := Nat.mul_le_mul_right _ hlo
    _ = (r.a*q)*p := by ring
    _ ≤ (1000*n)*p := Nat.mul_le_mul_right _ hrange
    _ = _ := by ring
  have right : 1000*(n*p) < 7000*(10^r.h*q) := calc
    _ = (1000*n)*p := by ring
    _ < (r.b*q)*p := Nat.mul_lt_mul_of_pos_right hupper pp
    _ = (r.b*p)*q := by ring
    _ ≤ (7000*10^r.h)*q := Nat.mul_le_mul_right _ hhi
    _ = _ := by ring
  refine ⟨r.j,hj,r.h+d,?_⟩
  rw [pow_add]
  change 6*(10^r.h*q) ≤ n*p ∧ n*p < 7*(10^r.h*q)
  omega

theorem leading_six (k : ℕ) : ∃ j < 25, ∃ d : ℕ,
    6 * 10^d ≤ 3^(k+500*j) ∧ 3^(k+500*j) < 7 * 10^d := by
  simpa only [pow_add] using leading_from (3^k) (by positivity)

private theorem six_of_place (i : ℕ) : ∀ x : ℕ, x/10^i%10 = 6 → 6 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp at h
    · rw [Nat.digits_def' (by decide) hx, List.mem_cons]
      exact Or.inl (by simpa using h.symm)
  | succ i ih =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp at h
    · rw [Nat.digits_def' (by decide) hx, List.mem_cons]
      exact Or.inr (ih _ (by simpa [Nat.div_div_eq_div_mul, pow_succ'] using h))

theorem digit_six_every_25 (k : ℕ) : ∃ j < 25, 6 ∈ Nat.digits 10 (3^(k+500*j)) := by
  obtain ⟨j,hj,d,lo,hi⟩ := leading_six k
  have pos : 0 < 10^d := by positivity
  have a := (Nat.le_div_iff_mul_le pos).2 lo
  have b := (Nat.div_lt_iff_lt_mul pos).2 hi
  exact ⟨j,hj,six_of_place d _ (by omega)⟩

#print axioms leading_from
#print axioms digit_six_every_25
end LeadingSix
