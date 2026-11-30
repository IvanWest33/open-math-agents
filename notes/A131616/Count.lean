import Lift

namespace PowerThreeSix
open Finset

/-- Number of exponents below N whose last 4+j decimal places have no six. -/
def countTo (j N : ℕ) : ℕ :=
  ∑ k ∈ range N, if clear (4+j) (3^k) then 1 else 0

private theorem split_sum (f : ℕ → ℕ) (p t : ℕ) :
    ∑ k ∈ range (p*t), f k =
      ∑ k ∈ range p, ∑ a ∈ range t, f (k+p*a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ _ t, Nat.add_comm (p*t) _]
    rw [sum_add_distrib]

private theorem last_digit (k : ℕ) : 3^k % 10 ∈ ([1,3,7,9] : List ℕ) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ih
    rcases ih with e | e | e | e <;> rw [e] <;> decide

private theorem nine (a b : ℕ) (hb : b % 10 ∈ ([1,3,7,9] : List ℕ)) :
    (∑ t ∈ range 10, if (a+b*t)%10 != 6 then 1 else 0) = (9:ℕ) := by
  have tab : ∀ u v : Fin 10, v.val ∈ ([1,3,7,9] : List ℕ) →
      (∑ t ∈ range 10, if (u.val+v.val*t)%10 != 6 then 1 else 0) = (9:ℕ) := by decide +kernel
  have eqn (t : ℕ) : (a+b*t)%10 = (a%10+(b%10)*t)%10 :=
    ((Nat.mod_modEq a 10).add ((Nat.mod_modEq b 10).mul_right t)).symm
  simp_rw [eqn]
  exact tab ⟨a%10,Nat.mod_lt _ (by decide)⟩ ⟨b%10,Nat.mod_lt _ (by decide)⟩ hb

private theorem layer (j k : ℕ) :
    (∑ t ∈ range 10, if clear (4+(j+1)) (3^(k+period j*t)) then 1 else 0) =
      9*(if clear (4+j) (3^k) then 1 else 0) := by
  simp_rw [show 4+(j+1) = 4+j+1 by omega, suffix_jump]
  cases hc : clear (4+j) (3^k) <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true,
    if_false, if_true, sum_const_zero, mul_zero, mul_one]
  exact nine _ _ (last_digit k)

theorem suffix_count (j : ℕ) : countTo j (period j) = 312*9^j := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [show period (j+1) = period j*10 by simp [period,pow_succ,Nat.mul_assoc]]
    unfold countTo
    rw [split_sum]
    simp_rw [layer]
    rw [← mul_sum, ← countTo, ih, pow_succ]
    ring

theorem mult_count (j t : ℕ) : countTo j (period j*t) = t*(312*9^j) := by
  unfold countTo
  rw [split_sum]
  simp_rw [suffix_period]
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [← mul_sum, ← countTo, suffix_count]
  rfl

#print axioms suffix_count
#print axioms mult_count

end PowerThreeSix
