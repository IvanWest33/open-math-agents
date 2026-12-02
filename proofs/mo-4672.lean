import OMAStatements.S_mo_4672

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hdeg
  have hp1 : p - Polynomial.C a ≠ 0 := by
    intro h0
    have hd : (p - Polynomial.C a).natDegree = p.natDegree := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg]
      exact Polynomial.natDegree_add_C
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  have hp2 : p + Polynomial.C a ≠ 0 := by
    intro h0
    have hd : (p + Polynomial.C a).natDegree = p.natDegree := Polynomial.natDegree_add_C
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  let S : Finset ℝ := (p - Polynomial.C a).roots.toFinset ∪ (p + Polynomial.C a).roots.toFinset
  have hsub : {x : ℝ | |p.eval x| = a} ⊆ (S : Set ℝ) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Finset.mem_coe, S, Finset.mem_union, Multiset.mem_toFinset,
      Polynomial.mem_roots hp1, Polynomial.mem_roots hp2, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C]
    rcases eq_or_eq_neg_of_abs_eq hx with h1 | h2
    · left; linarith
    · right; linarith
  calc
    Set.ncard {x : ℝ | |p.eval x| = a} ≤ Set.ncard (S : Set ℝ) :=
      Set.ncard_le_ncard hsub S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ (p - Polynomial.C a).roots.toFinset.card + (p + Polynomial.C a).roots.toFinset.card :=
      Finset.card_union_le _ _
    _ ≤ (p - Polynomial.C a).roots.card + (p + Polynomial.C a).roots.card :=
      Nat.add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
    _ ≤ (p - Polynomial.C a).natDegree + (p + Polynomial.C a).natDegree :=
      Nat.add_le_add (Polynomial.card_roots' _) (Polynomial.card_roots' _)
    _ = 2 * p.natDegree := by
      have hd1 : (p - Polynomial.C a).natDegree = p.natDegree := by
        rw [sub_eq_add_neg, ← Polynomial.C_neg]
        exact Polynomial.natDegree_add_C
      have hd2 : (p + Polynomial.C a).natDegree = p.natDegree := Polynomial.natDegree_add_C
      omega
