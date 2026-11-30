import Mathlib

namespace Level96

/-- Pairs of divisor and signed exponent, arranged by order of vanishing at infinity. -/
def rows : Fin 32 → List (ℕ × ℤ) := ![
  [(2,12)],
  [(4,12)],
  [(6,12)],
  [(8,12)],
  [(8,6), (12,6)],
  [(12,12)],
  [(4,6), (24,6)],
  [(16,12)],
  [(12,6), (24,6)],
  [(12,4), (16,6), (48,2)],
  [(2,4), (32,8)],
  [(24,12)],
  [(6,4), (8,4), (32,2), (96,2)],
  [(4,4), (16,2), (48,6)],
  [(12,2), (24,6), (48,4)],
  [(16,6), (48,6)],
  [(2,2), (12,3), (16,3), (32,1), (96,3)],
  [(12,4), (48,8)],
  [(4,1), (12,3), (16,2), (32,3), (96,3)],
  [(8,2), (12,4), (16,2), (96,4)],
  [(3,4), (6,2), (48,2), (96,4)],
  [(16,6), (24,2), (96,4)],
  [(4,2), (16,1), (32,3), (48,3), (96,3)],
  [(48,12)],
  [(8,1), (12,2), (16,1), (24,1), (48,3), (96,4)],
  [(8,2), (16,2), (48,4), (96,4)],
  [(3,4), (12,1), (48,1), (96,6)],
  [(4,1), (12,-3), (16,-1), (48,15)],
  [(2,2), (6,-2), (16,-4), (48,16)],
  [(24,2), (48,6), (96,4)],
  [(4,6), (24,-2), (96,8)],
  [(32,6), (96,6)]]

def weighted (v : List (ℕ × ℤ)) (f : ℕ → ℕ) : ℤ :=
  (v.map (fun (d,r) => (f d : ℤ) * r)).sum

/-- Twice the weight, the leading exponent, the second modularity congruence,
the two square-character parities, and strict positivity at every cusp. -/
theorem certificate (i : Fin 32) :
    (∀ e ∈ rows i, e.1 ∣ 96) ∧
    weighted (rows i) (fun _ => 1) = 12 ∧
    weighted (rows i) id = 24 * (i.val + 1 : ℕ) ∧
    weighted (rows i) (fun d => 96/d) % 24 = 0 ∧
    weighted (rows i) (padicValNat 2) % 2 = 0 ∧
    weighted (rows i) (padicValNat 3) % 2 = 0 ∧
    (∀ c : Fin 97, c.val ∣ 96 →
      0 < weighted (rows i) (fun d => (96/d) * Nat.gcd c.val d ^ 2)) := by
  revert i
  decide +kernel

#print axioms certificate
end Level96
