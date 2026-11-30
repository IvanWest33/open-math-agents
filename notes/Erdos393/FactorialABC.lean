import FactorialRadicals
import FormalConjectures.Wikipedia.ABC

/-! The standard finiteness form of abc excludes arbitrarily large solutions
of y² = 4n! + 1. The conjecture enters only as a hypothesis. -/

namespace FactorialRadicals

private theorem triple_coprime (k : ℕ) : ({1, k, k + 1} : Set ℕ).Pairwise Nat.Coprime := by
  intro a ha b hb hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

/-- The exact square-witness hypothesis of the desk would contradict the
upstream statement of abc, already at epsilon = 1. -/
theorem abc_excludes_square_witnesses (habc : type_of% ABC.abc) :
    ¬ (∀ N : ℕ, ∃ n ≥ N, ∃ y : ℕ, y ^ 2 = 4 * n.factorial + 1) := by
  intro hsq
  have hfin := habc 1 zero_lt_one
  obtain ⟨B, hB⟩ := (hfin.image (fun t : ℕ × ℕ × ℕ => t.2.2)).bddAbove
  obtain ⟨n, _, k, heq, hk⟩ := exceeds_radical_powers hsq (B + 1) 2 0
  have hkp : 0 < k := by
    by_contra! hk0
    have := Nat.factorial_pos n
    simp_all
  have hr : 0 < (k * (k + 1)).primeFactors.prod id := by
    rw [← heq, factorial_radical]
    exact primorial_pos n
  have hlarge : B < k + 1 := by
    have h := Nat.le_mul_of_pos_right (B + 1) (pow_pos hr 2)
    omega
  have hsmall : (k * (k + 1)).primeFactors.prod id ^ 2 < k + 1 := by
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos B)).trans_lt hk
  apply (Nat.not_le_of_lt hlarge)
  apply hB
  refine ⟨(1, k, k + 1), ?_, rfl⟩
  refine ⟨zero_lt_one, hkp, Nat.succ_pos k, triple_coprime k, Nat.add_comm _ _, ?_⟩
  simp only [one_mul, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, ABC.radical]
  exact_mod_cast hsmall

#print axioms abc_excludes_square_witnesses

end FactorialRadicals
