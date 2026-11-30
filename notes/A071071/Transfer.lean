import OMAReductions.R_oeis_a071071_R1
import Sparse

namespace ShallitBasis
open OMA.S_oeis_a071071 OMA.R_oeis_a071071_R1 Finset

noncomputable def extraExponents (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun k => 16 < k ∧ 2^k ∈ minimalPowersOfTwo

/-- On each scale, divide exponents by four and inject the extra minimal powers
into the suffix survivors counted for A137998. -/
theorem extra_scale_bound (d N : ℕ) (hN : N ≤ 5^(d+1)) :
    (extraExponents (4*N)).card ≤ d+2+4*3^d := by
  classical
  apply le_trans _ (SixteenSuffix.scale_bound d N hN)
  apply card_le_card_of_injOn (fun k => k/4)
  · intro k hk
    obtain ⟨hbk,high,hm⟩ := mem_filter.mp (show k ∈ extraExponents (4*N) from hk)
    have bk := mem_range.mp hbk
    obtain ⟨n,hn⟩ := minimal_exponent high hm
    have q : k/4 = n := by omega
    have val : (2:ℕ)^k = 16^n := by rw [hn,pow_mul]; rfl
    change k/4 ∈ SixteenSuffix.exceptions N
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),fun i => ?_⟩
    rw [q, ← val]
    rcases decimal_place i (2^k) with hz | hd
    · simp [hz,SixteenSuffix.allowed]
    · simpa [SixteenSuffix.allowed] using extra_digits high hm hd
  · intro a ha b hb eq
    have ah := (mem_filter.mp (show a ∈ extraExponents (4*N) from ha)).2
    have bh := (mem_filter.mp (show b ∈ extraExponents (4*N) from hb)).2
    have := minimal_exponent ah.1 ah.2
    have := minimal_exponent bh.1 bh.2
    change a/4 = b/4 at eq
    omega

/-- Higman's lemma gives qualitative finiteness without a bound on the largest exponent. -/
theorem minimal_finite : minimalPowersOfTwo.Finite := by
  classical
  by_contra infinite
  change minimalPowersOfTwo.Infinite at infinite
  let f := infinite.natEmbedding minimalPowersOfTwo
  have w : (Set.Iio 10 : Set ℕ).PartiallyWellOrderedOn Eq :=
    (Set.finite_Iio 10).partiallyWellOrderedOn
  have lists := w.partiallyWellOrderedOn_sublistForall₂ Eq
  obtain ⟨m,n,hmn,sub⟩ := (Set.partiallyWellOrderedOn_iff_exists_lt.mp lists)
    (fun n => Nat.digits 10 (f n).val) (fun _ x hx => Nat.digits_lt_base (by decide) hx)
  obtain ⟨digits,eq,hs⟩ := List.sublistForall₂_iff.mp sub
  rw [List.forall₂_eq_eq_eq] at eq
  subst digits
  obtain ⟨k,hk⟩ := (f m).property.1
  have value : (f m).val = (f n).val := by
    rw [hk]
    apply (f n).property.2
    simpa only [IsSubword,← hk] using hs
  exact hmn.ne (f.injective (Subtype.ext value))

#print axioms extra_scale_bound
#print axioms minimal_finite
end ShallitBasis
