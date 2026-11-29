import Offsets0
import Offsets1
import Offsets2
import Offsets3
import Offsets4
import Offsets5
import Offsets6
import Offsets7
import Offsets8
import Offsets9

namespace OddSquareGap

theorem through10000 : OnRange HasWitness 1 10001 :=
  (joinRanges (joinRanges (joinRanges thousand0 thousand1) (joinRanges thousand2 (joinRanges thousand3 thousand4))) (joinRanges (joinRanges thousand5 thousand6) (joinRanges thousand7 (joinRanges thousand8 thousand9))))

theorem positive {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 10000) : 1 ≤ OMA.S_oeis_a159804.a n := by
  obtain ⟨q, hp, hlow, _, hupp⟩ := through10000 n lo (by omega)
  exact OMA.R_oeis_a159804_R1.one_le_of_exists n ⟨q, hp, hlow, hupp⟩


private def testDivisors : ℕ → List ℕ → Bool
  | _, [] => true
  | q, f::fs => decide (1 < f ∧ f < q ∧ f ∣ q) && testDivisors (q+1) fs

private theorem compositeRun (a : ℕ) (fs : List ℕ) (ok : testDivisors a fs = true) :
    OnRange (fun q => ¬ q.Prime) a (a+fs.length) := by
  induction fs generalizing a with
  | nil => intro q lo hi; simp at hi; omega
  | cons f fs ih =>
    simp only [testDivisors, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro q lo hi
    by_cases eq : q = a
    · subst q
      intro prime
      rcases (Nat.dvd_prime prime).mp ok.1.2.2 with eq | eq <;> omega
    · apply ih (a+1) ok.2 q (by omega)
      simp only [List.length_cons] at hi
      omega

private theorem beforeRecord : OnRange (fun q => ¬ q.Prime) 270569602 270569737 :=
  compositeRun 270569602 [2, 17, 2, 5, 2, 3, 2, 73, 2, 13, 2, 3, 2, 5, 2, 3581, 2, 3, 2, 7, 2, 29, 2, 3, 2, 131, 2, 11, 2, 3, 2, 19, 2, 5, 2, 3, 2, 509, 2, 37, 2, 3, 2, 5, 2, 47, 2, 3, 2, 11, 2, 2411, 2, 3, 2, 137, 2, 461, 2, 3, 2, 7, 2, 5, 2, 3, 2, 419, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2, 229, 2, 3, 2, 1201, 2, 13, 2, 3, 2, 59, 2, 5, 2, 3, 2, 227, 2, 41, 2, 3, 2, 5, 2, 79, 2, 3, 2, 71, 2, 2633, 2, 3, 2, 11, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 10499, 2, 163, 2, 3, 2, 5, 2] (by decide +kernel)

/-- No smaller uniform offset works: at index 8225 the first prime is exactly 136 above the square. -/
theorem record : Nat.Prime 270569737 ∧
    ∀ q : ℕ, (2*8225-1)^2 < q → q < (2*8225-1)^2+136 → ¬ q.Prime := by
  obtain ⟨p, hp, lo, hi, _⟩ := through10000 8225 (by decide) (by decide)
  norm_num at lo hi
  have first : p = 270569737 := by
    by_contra ne
    exact beforeRecord p (by omega) (by omega) hp
  exact ⟨first ▸ hp, fun q lo hi => beforeRecord q lo hi⟩

end OddSquareGap
