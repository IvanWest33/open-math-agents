import OMAReductions.R_oeis_a199331_R1

namespace FiniteSemiprimeSums
open OMA.S_oeis_a199331

private def semi (n : ℕ) : Bool :=
  (List.range (n+1)).any (fun p =>
    decide (p.Prime ∧ (n/p).Prime ∧ p*(n/p) = n))

private theorem semi_iff (n : ℕ) : semi n = true ↔ IsSemiprime n := by
  simp only [semi, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨p, _, hp, hq, eq⟩
    exact ⟨p, n/p, hp, hq, eq⟩
  · rintro ⟨p,q,hp,hq,rfl⟩
    have h : p ≤ p*q := by simpa using Nat.mul_le_mul_left p hq.one_le
    exact ⟨p, by omega, hp, by simpa [Nat.mul_div_cancel_left _ hp.pos] using hq,
      by rw [Nat.mul_div_cancel_left _ hp.pos]⟩

private def represented (n : ℕ) : Bool :=
  (List.range (n+1)).any (fun a => semi a && semi (n-a))

private theorem represented_iff (n : ℕ) :
    represented n = true ↔ ∃ a b, IsSemiprime a ∧ IsSemiprime b ∧ a+b = n := by
  simp only [represented, List.any_eq_true, List.mem_range, Bool.and_eq_true, semi_iff]
  constructor
  · rintro ⟨a, ha, sa, sb⟩
    exact ⟨a, n-a, sa, sb, by omega⟩
  · rintro ⟨a,b,sa,sb,rfl⟩
    exact ⟨a, by omega, sa, by simpa using sb⟩

end FiniteSemiprimeSums

theorem OMA.solution : OMA.R_oeis_a199331_R1.H1 := by
  intro n lo hi
  rw [← FiniteSemiprimeSums.represented_iff]
  interval_cases n <;> decide +kernel
