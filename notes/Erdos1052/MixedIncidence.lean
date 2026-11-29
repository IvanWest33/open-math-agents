import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-! Prime multiplicity bounds for shifted simple factors of a unitary perfect number. -/
namespace MixedIncidence

open scoped BigOperators

/-- Every selected p contributes at least c copies of q to the product for 2n. -/
theorem shift_capacity_with_reserve {n q c : ℕ} {B : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hs : ∀ p ∈ B, p ∈ n.primeFactors ∧ n.factorization p = 1)
    (hdiv : ∀ p ∈ B, q^c ∣ p+1) :
    B.card * c + (∑ r ∈ n.primeFactors \ B, (1 + r ^ n.factorization r).factorization q) ≤
      (2*n).factorization q := by
  classical
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have heq : ∏ p ∈ n.primeFactors, f p = 2*n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have nonzero (p : ℕ) : f p ≠ 0 := by dsimp [f]; omega
  have point (p : ℕ) (hp : p ∈ B) : c ≤ (f p).factorization q := by
    have hd : q^c ∣ f p := by simpa [f,(hs p hp).2, Nat.add_comm] using hdiv p hp
    have le := (Nat.factorization_le_iff_dvd (pow_ne_zero c hq.ne_zero) (nonzero p)).mpr hd q
    simpa [hq.factorization_pow] using le
  have used : B.card * c ≤ ∑ p ∈ B, (f p).factorization q := by
    simpa using Finset.sum_le_sum point
  have sub : B ⊆ n.primeFactors := fun p hp => (hs p hp).1
  calc
    _ ≤ (∑ p ∈ B, (f p).factorization q) + ∑ p ∈ n.primeFactors \ B, (f p).factorization q :=
      Nat.add_le_add_right used _
    _ = ∑ p ∈ n.primeFactors, (f p).factorization q := by
      rw [add_comm, Finset.sum_sdiff sub]
    _ = (2*n).factorization q := by
      rw [← heq, Nat.factorization_prod (fun p _ => nonzero p), Finsupp.finsetSum_apply]

/-- For odd q the full budget is exactly its exponent in n. -/
theorem odd_capacity {n q c : ℕ} {B : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hodd : q ≠ 2)
    (hs : ∀ p ∈ B, p ∈ n.primeFactors ∧ n.factorization p = 1)
    (hdiv : ∀ p ∈ B, q^c ∣ p+1) : B.card * c ≤ n.factorization q := by
  have cap := (Nat.le_add_right _ _).trans (shift_capacity_with_reserve hn hq hs hdiv)
  simpa [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne',
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hodd] using cap

/-- Count the selected p across all allowed odd suppliers, allowing overlaps. -/
theorem covered_card {n : ℕ} {B R : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p ∈ B, p ∈ n.primeFactors ∧ n.factorization p = 1)
    (hr : ∀ q ∈ R, q.Prime ∧ q ≠ 2)
    (covered : ∀ p ∈ B, ∃ q ∈ R, q ∣ p+1) : B.card ≤ ∑ q ∈ R, n.factorization q := by
  classical
  let fiber (q : ℕ) := B.filter (fun p => q ∣ p+1)
  have sub : B ⊆ R.biUnion fiber := by
    intro p hp
    obtain ⟨q,hq,hd⟩ := covered p hp
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨hp,hd⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_))
  intro q hq
  have cap := odd_capacity (B := fiber q) (c := 1) hn (hr q hq).1 (hr q hq).2
    (fun p hp => hs p (Finset.mem_filter.mp hp).1)
    (fun p hp => by simpa using (Finset.mem_filter.mp hp).2)
  simpa using cap

#print axioms shift_capacity_with_reserve
#print axioms covered_card
#print axioms odd_capacity
end MixedIncidence
