import ShortScan

namespace Digit6.ShortScan

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

private theorem batches (j : Fin 20) :
    scan 2000 (60000 + 2000*j.val) (powR (60000 + 2000*j.val) % modulus) = true := by
  fin_cases j <;> decide +kernel

/-- Extends RobVanProd's certified interval by the next forty thousand exponents. -/
theorem next_forty_thousand (k : ℕ) (lo : 60000 ≤ k) (hi : k < 100000) :
    6 ∈ Nat.digits 10 (3^k) := by
  let j : Fin 20 := ⟨(k-60000)/2000, by omega⟩
  apply interval_of_check _ _ (batches j) k <;> dsimp [j] <;> omega

theorem first_sixty_thousand_of_H1 (k : ℕ) (lo : 40000 ≤ k) (hi : k < 100000) :
    6 ∈ Nat.digits 10 (3^k) := by
  by_cases h : k < 60000
  · exact checkedInterval k lo h
  · exact next_forty_thousand k (by omega) hi

#print axioms first_sixty_thousand_of_H1

end Digit6.ShortScan
