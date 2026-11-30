import DigitLift

namespace DigitLift

set_option maxRecDepth 65000
set_option maxHeartbeats 2000000

private theorem band5 : ∀ q ∈ ([2, 3, 22, 25] : List ℕ), survivors q 5 = [] := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem band6 : ∀ q ∈ ([2, 3, 22, 25] : List ℕ), survivors q 6 = [] := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem band7 : ∀ q ∈ ([2, 3, 22, 25] : List ℕ), survivors q 7 = [] := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem band8 : ∀ q ∈ ([2, 3, 22, 25] : List ℕ), survivors q 8 = [] := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem band9 : ∀ q ∈ ([2, 3, 22, 25] : List ℕ), survivors q 9 = [] := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem band10 : ∀ q ∈ ([2, 3, 22, 25] : List ℕ), survivors q 10 = [] := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem band11 : ∀ q ∈ ([2, 3, 22, 25] : List ℕ), survivors q 11 = [] := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private theorem band12 : ∀ q ∈ ([2, 3, 22, 25] : List ℕ), survivors q 12 = [] := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

/-- No interior quotient can satisfy the two digit conditions at these lengths. -/
theorem exclude_finite {n k q : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 12)
    (menu : q ∈ ([2, 3, 22, 25] : List ℕ))
    (quot : k^2 / 10^(2*n+1) = q)
    (lo : ∀ i < 2*n+1, 6 ≤ k^2 % 10^(2*n+1) / 10^i % 10)
    (hi : ∀ i, (2*k-q-1) / 10^i % 10 ≤ 3) : False := by
  have bounds : 2 ≤ q ∧ q ≤ 25 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at menu
    omega
  have h := captured hn bounds.2 quot lo hi bounds.1
  have emp : survivors q n = [] := by
    interval_cases n
    · exact band5 q menu
    · exact band6 q menu
    · exact band7 q menu
    · exact band8 q menu
    · exact band9 q menu
    · exact band10 q menu
    · exact band11 q menu
    · exact band12 q menu
  simp [emp] at h

#print axioms exclude_finite

end DigitLift
