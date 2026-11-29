import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-! Periodic quotients in ascending chains of simple primes of a unitary perfect number. -/
namespace PeriodicChain

open scoped BigOperators

/-- Every selected p contributes at least c copies of q to the product for 2n. -/
private theorem shift_capacity_with_reserve {n q c : ℕ} {B : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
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
private theorem odd_capacity {n q c : ℕ} {B : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hodd : q ≠ 2)
    (hs : ∀ p ∈ B, p ∈ n.primeFactors ∧ n.factorization p = 1)
    (hdiv : ∀ p ∈ B, q^c ∣ p+1) : B.card * c ≤ n.factorization q := by
  have cap := (Nat.le_add_right _ _).trans (shift_capacity_with_reserve hn hq hs hdiv)
  simpa [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne',
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hodd] using cap

/-- If the quotients repeat a word of length d modulo the starting prime, there are fewer than d*f(0)
edges. The entries of the word need no size bound. -/
theorem periodic_residue_bound {n d k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hd : 0 < d)
    (f m : ℕ → ℕ)
    (simple : ∀ i ≤ k, f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ n.factorization (f i) = 1)
    (step : ∀ i < k, f (i+1)+1 = m i * f i)
    (period : ∀ i < k, m i ≡ m (i%d) [MOD f 0]) : k < d*f 0 := by
  classical
  by_contra! long
  let p := f 0
  have prime (i : ℕ) (hi : i ≤ k) := Nat.prime_of_mem_primeFactors (simple i hi).1
  have hp : p.Prime := prime 0 (by omega)
  let inst : Fact p.Prime := ⟨hp⟩
  have big := hp.two_le
  change d*p ≤ k at long
  have twice : d+d ≤ k := by nlinarith [Nat.mul_le_mul_left d big]
  have growth (i : ℕ) (hi : i < k) : f i < f (i+1) := by
    have eq := step i hi
    have odd1 := (prime i (by omega)).odd_of_ne_two (simple i (by omega)).2.1
    have odd2 := (prime (i+1) (by omega)).odd_of_ne_two (simple (i+1) (by omega)).2.1
    obtain ⟨a,ha⟩ := odd1
    obtain ⟨b,hb⟩ := odd2
    have mult : 2 ≤ m i := by
      by_contra! small
      have : m i=0 ∨ m i=1 := by omega
      rcases this with h|h <;> simp [h] at eq <;> omega
    have := Nat.mul_le_mul_right (f i) mult
    have := (prime i (by omega)).two_le
    omega
  have inc (i j : ℕ) (hij : i < j) (hj : j ≤ k) : f i < f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | h
      · exact growth i (by omega)
      · exact (ih h (by omega)).trans (growth j (by omega))
  have units (r : ℕ) (hr : r < d) : (m r : ZMod p) ≠ 0 := by
    intro zero
    have hmr := (ZMod.natCast_eq_zero_iff _ _).mp zero
    let j := r+d
    have hj : j < k := by dsimp [j]; omega
    have first : p ∣ f 1+1 := by rw [step 0 (by omega)]; exact dvd_mul_left _ _
    have second : p ∣ f (j+1)+1 := by
      have z := (period j hj).trans (show m (j%d) ≡ 0 [MOD p] by
        rw [show j%d=r by dsimp [j]; simp [Nat.mod_eq_of_lt hr]]
        exact Nat.modEq_zero_iff_dvd.mpr hmr)
      rw [step j hj]
      exact dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp z) _
    have neq : f 1 ≠ f (j+1) := (inc 1 (j+1) (by dsimp [j]; omega) (by omega)).ne
    have cap := odd_capacity (B := {f 1, f (j+1)}) (c := 1) hn hp (simple 0 (by omega)).2.1
      (by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact ⟨(simple 1 (by omega)).1,(simple 1 (by omega)).2.2⟩
        · exact ⟨(simple (j+1) (by omega)).1,(simple (j+1) (by omega)).2.2⟩)
      (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl|rfl <;> simp_all only [pow_one])
    have fac : n.factorization p = 1 := (simple 0 (by omega)).2.2
    simp [neq,fac] at cap
  let v (i : ℕ) : ZMod p := f i
  have forward (i : ℕ) (hi : i < k) : v (i+1)+1 = (m (i%d) : ZMod p)*v i := by
    dsimp [v]
    rw [← (ZMod.natCast_eq_natCast_iff _ _ p).mpr (period i hi)]
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using congrArg (fun z : ℕ => (z : ZMod p)) (step i hi)
  have return_zero (s u : ℕ) (hu : d ∣ u) (hs : s+u ≤ k)
      (eq : v s = v (s+u)) : v 0 = v u := by
    induction s with
    | zero => simpa using eq
    | succ s ih =>
      apply ih (by omega)
      have h1 := forward s (by omega)
      have h2 := forward (s+u) (by omega)
      have rem : (s+u)%d = s%d := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hu]; simp
      rw [rem] at h2
      rw [show s+1+u=s+u+1 by omega] at eq
      exact mul_left_cancel₀ (units _ (Nat.mod_lt _ hd)) (h1.symm.trans ((congrArg (·+1) eq).trans h2))
  let row (i : Fin (p+1)) := v (i.val*d)
  obtain ⟨i,j,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt row (by simp [ZMod.card])
  have contradict_pair (a b : Fin (p+1)) (lt : a<b) (eq : row a = row b) : False := by
    have ab : a.val < b.val := lt
    let u := (b.val-a.val)*d
    have split : a.val*d + u = b.val*d := by dsimp [u]; rw [← Nat.add_mul, Nat.add_sub_of_le ab.le]
    have bound : b.val*d ≤ k := by
      rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left d (by have := b.isLt; omega)).trans long
    have z := return_zero (a.val*d) u (dvd_mul_left _ _) (split ▸ bound) (by simpa only [split] using eq)
    have u0 : 0<u := Nat.mul_pos (by omega) hd
    have uk : u ≤ k := by omega
    have zp : (f u : ZMod p)=0 := by
      change (p : ZMod p) = (f u : ZMod p) at z
      simpa using z.symm
    have same := (Nat.prime_dvd_prime_iff_eq hp (prime u uk)).mp ((ZMod.natCast_eq_zero_iff _ _).mp zp)
    exact (inc 0 u u0 uk).ne same
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact contradict_pair i j lt heq
  · exact contradict_pair j i gt heq.symm

/-- In particular a constant quotient modulo the starting prime gives fewer than p edges. -/
theorem constant_residue_bound {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (f m : ℕ → ℕ)
    (simple : ∀ i ≤ k, f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ n.factorization (f i) = 1)
    (step : ∀ i < k, f (i+1)+1 = m i * f i)
    (same : ∀ i < k, m i ≡ m 0 [MOD f 0]) : k < f 0 := by
  simpa using periodic_residue_bound hn (d := 1) (by decide) f m simple step
    (fun i hi => by rw [Nat.mod_one]; exact same i hi)

#print axioms periodic_residue_bound
#print axioms constant_residue_bound
end PeriodicChain
