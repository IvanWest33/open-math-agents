import OMAReductions.R_oeis_a159804_R1

namespace A159804GapCriterion

/-- Index of the first odd square strictly greater than p. -/
def firstIndex (p : ℕ) : ℕ := (p.sqrt+3)/2

def oddRoot (n : ℕ) : ℕ := 2*n-1

private theorem first_gt (p : ℕ) : p < (oddRoot (firstIndex p))^2 := by
  apply Nat.sqrt_lt'.mp
  unfold oddRoot firstIndex
  omega

private theorem first_le {n p : ℕ} (h : p < (oddRoot n)^2) : firstIndex p ≤ n := by
  have := Nat.sqrt_lt'.mpr h
  unfold firstIndex oddRoot at *
  omega

/-- The upper endpoint of the allowed interval is inclusive in this form. -/
private theorem interval_iff (n : ℕ) (hn : 1 ≤ n) : 1 ≤ OMA.S_oeis_a159804.a n ↔
    ∃ q : ℕ, q.Prime ∧ (oddRoot n)^2 < q ∧ q ≤ oddRoot n*(oddRoot n+1) := by
  let x := oddRoot n
  have succ : x+1 = 2*n := by dsimp [x, oddRoot]; omega
  have arith (q : ℕ) : q+x < (2*n)^2 ↔ q ≤ x*(x+1) := by
    rw [←succ]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    let S := {q : ℕ | q.Prime ∧ (2*n-1)^2+1 ≤ q ∧ q+(2*n-1) < (2*n)^2}
    have fin : S.Finite := (Set.finite_lt_nat ((2*n)^2)).subset (by
      intro q hq
      change q < (2*n)^2
      obtain ⟨_, _, hu⟩ := hq
      omega)
    change 0 < S.ncard at h
    obtain ⟨q, prime, lo, hi⟩ := (Set.ncard_pos fin).mp h
    exact ⟨q, prime, lo, (arith q).mp hi⟩
  · rintro ⟨q, prime, lo, hi⟩
    exact OMA.R_oeis_a159804_R1.one_le_of_exists n ⟨q,prime,lo,(arith q).mpr hi⟩

/-- Full conjecture, tested only at the first odd square after each prime. -/
theorem prime_test_iff :
    (∀ n : ℕ, 1 ≤ n → 1 ≤ OMA.S_oeis_a159804.a n) ↔
    ∀ p : ℕ, p.Prime → ∃ q : ℕ, q.Prime ∧ p < q ∧
      q ≤ oddRoot (firstIndex p)*(oddRoot (firstIndex p)+1) := by
  constructor
  · intro all p _
    have pos : 1 ≤ firstIndex p := by unfold firstIndex; omega
    obtain ⟨q, prime, lo, hi⟩ := (interval_iff _ pos).mp (all _ pos)
    exact ⟨q, prime, (first_gt p).trans lo, hi⟩
  · intro test n hn
    apply (interval_iff n hn).mpr
    by_cases one : n = 1
    · subst n; exact ⟨2, by decide, by decide, by decide⟩
    let x := oddRoot n
    have ge : 2 ≤ x := by dsimp [x, oddRoot]; omega
    have large : 2 ≤ x^2 := by nlinarith
    let p := Nat.findGreatest Nat.Prime (x^2)
    have hp : p.Prime := Nat.findGreatest_spec large Nat.prime_two
    have below : p < x^2 := lt_of_le_of_ne (Nat.findGreatest_le _) (by
      intro eq; exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (eq ▸ hp))
    obtain ⟨q, prime, pq, hi⟩ := test p hp
    have qlo : x^2 < q := by
      by_contra! h
      exact (not_lt_of_ge (Nat.le_findGreatest h prime)) pq
    have index : firstIndex p ≤ n := first_le below
    have root : oddRoot (firstIndex p) ≤ oddRoot n := by unfold oddRoot; omega
    exact ⟨q, prime, qlo, hi.trans (Nat.mul_le_mul root (by omega))⟩

/-- In a consecutive-prime scan, a gap of length at most y+1 clears the
test automatically, where y is the first odd root after the lower prime. -/
theorem long_gaps_iff :
    (∀ n : ℕ, 1 ≤ n → 1 ≤ OMA.S_oeis_a159804.a n) ↔
    ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
      oddRoot (firstIndex p)+1 < q-p →
      q ≤ oddRoot (firstIndex p)*(oddRoot (firstIndex p)+1) := by
  rw [prime_test_iff]
  constructor
  · intro test p q hp _ _ consecutive _
    obtain ⟨r, prime, pr, hi⟩ := test p hp
    exact (consecutive r prime pr).trans hi
  · intro test p hp
    obtain ex := Nat.exists_infinite_primes (p+1)
    let q := Nat.find ex
    have facts : p+1 ≤ q ∧ q.Prime := Nat.find_spec ex
    have least (r : ℕ) (hr : r.Prime) (pr : p < r) : q ≤ r := Nat.find_min' ex ⟨pr,hr⟩
    refine ⟨q, facts.2, facts.1, ?_⟩
    by_cases long : oddRoot (firstIndex p)+1 < q-p
    · exact test p q hp facts.2 facts.1 least long
    · have below := first_gt p
      have bound : q ≤ p + (oddRoot (firstIndex p)+1) := by omega
      nlinarith

end A159804GapCriterion
