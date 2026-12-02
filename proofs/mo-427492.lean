import OMAStatements.S_mo_427492

open OMA.S_mo_427492

namespace OMA.P_mo_427492

private lemma shortest_spec {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) :
    Attains w x (shortest w x) := by
  classical
  exact Nat.find_spec (exists_cost w x)

private lemma shortest_le_of_attains {d : ℕ} (w : Lattice d → ℕ) {x : Lattice d} {n : ℕ}
    (h : Attains w x n) : shortest w x ≤ n := by
  classical
  exact Nat.find_min' (exists_cost w x) h

private lemma shortest_le_self {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) :
    shortest w x ≤ w x :=
  shortest_le_of_attains w ⟨[x], by simp, by simp [Cost]⟩

private lemma shortest_zero {d : ℕ} (w : Lattice d → ℕ) : shortest w 0 = 0 := by
  have hle : shortest w 0 ≤ 0 := shortest_le_of_attains w ⟨[], by simp, by simp [Cost]⟩
  omega

private lemma sum_map_neg {d : ℕ} (v : List (Lattice d)) :
    (v.map Neg.neg).sum = -v.sum := by
  induction v with
  | nil => simp
  | cons a t ih =>
    simp [ih, add_comm]

private lemma cost_map_neg {d : ℕ} {w : Lattice d → ℕ} (hw : ∀ x, w (-x) = w x)
    (v : List (Lattice d)) : Cost w (v.map Neg.neg) = Cost w v := by
  induction v with
  | nil => simp [Cost]
  | cons a t ih =>
    simp only [Cost, List.map_cons, List.sum_cons, hw a] at ih ⊢
    exact congrArg (w a + ·) ih

private lemma shortest_neg_le {d : ℕ} {w : Lattice d → ℕ} (hw : ∀ x, w (-x) = w x)
    (x : Lattice d) : shortest w (-x) ≤ shortest w x := by
  obtain ⟨v, hsum, hcost⟩ := shortest_spec w x
  refine shortest_le_of_attains w ⟨v.map Neg.neg, ?_, ?_⟩
  · rw [sum_map_neg, hsum]
  · rw [cost_map_neg hw, hcost]

private lemma shortest_neg {d : ℕ} {w : Lattice d → ℕ} (hw : ∀ x, w (-x) = w x)
    (x : Lattice d) : shortest w (-x) = shortest w x := by
  apply le_antisymm (shortest_neg_le hw x)
  simpa using shortest_neg_le hw (-x)

private lemma shortest_add_le {d : ℕ} (w : Lattice d → ℕ) (x y : Lattice d) :
    shortest w (x + y) ≤ shortest w x + shortest w y := by
  obtain ⟨v₁, hs₁, hc₁⟩ := shortest_spec w x
  obtain ⟨v₂, hs₂, hc₂⟩ := shortest_spec w y
  refine shortest_le_of_attains w ⟨v₁ ++ v₂, ?_, ?_⟩
  · simp [hs₁, hs₂]
  · simp [Cost, ← hc₁, ← hc₂]

private lemma isLength_shortest {d : ℕ} {w : Lattice d → ℕ} (hw : ∀ x, w (-x) = w x) :
    IsLength (shortest w) :=
  ⟨shortest_zero w, shortest_neg hw, shortest_add_le w⟩

private lemma length_sum_le_cost {d : ℕ} {ℓ : Lattice d → ℕ} (hℓ : IsLength ℓ)
    (v : List (Lattice d)) : ℓ v.sum ≤ Cost ℓ v := by
  induction v with
  | nil => simp [Cost, hℓ.1]
  | cons a t ih =>
    simp only [List.sum_cons, Cost, List.map_cons] at ih ⊢
    exact le_trans (hℓ.2.2 a t.sum) (Nat.add_le_add_left ih (ℓ a))

private lemma shortest_eq_self {d : ℕ} {ℓ : Lattice d → ℕ} (hℓ : IsLength ℓ) :
    ℓ = shortest ℓ := by
  funext x
  apply le_antisymm
  · obtain ⟨v, hsum, hcost⟩ := shortest_spec ℓ x
    rw [← hcost, ← hsum]
    exact length_sum_le_cost hℓ v
  · exact shortest_le_self ℓ x

private lemma sum_replicate {d : ℕ} (k : ℕ) (x : Lattice d) :
    (List.replicate k x).sum = k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.sum_cons, ih, succ_nsmul']

private lemma cost_replicate {d : ℕ} (w : Lattice d → ℕ) (k : ℕ) (x : Lattice d) :
    Cost w (List.replicate k x) = k * w x := by
  induction k with
  | zero => simp [Cost]
  | succ k ih =>
    simp only [Cost, List.replicate_succ, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private lemma proper_imp_pos {d : ℕ} {w : Lattice d → ℕ} (hp : Proper (shortest w))
    {x : Lattice d} (hx : x ≠ 0) : 0 < w x := by
  by_contra h0
  have hwx : w x = 0 := by omega
  have hsub : Set.range (fun k : ℕ => k • x) ⊆ {y : Lattice d | shortest w y = 0} := by
    rintro y ⟨k, rfl⟩
    have hle : shortest w (k • x) ≤ 0 := by
      refine shortest_le_of_attains w ⟨List.replicate k x, sum_replicate k x, ?_⟩
      rw [cost_replicate, hwx, mul_zero]
    exact Nat.eq_zero_of_le_zero hle
  have hinj : Function.Injective (fun k : ℕ => k • x) := by
    intro k₁ k₂ hEq
    have hex : ∃ i : Fin d, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hEq_i := congrFun hEq i
    simp only [Pi.smul_apply, nsmul_eq_mul] at hEq_i
    have hmul : (k₁ : ℤ) = (k₂ : ℤ) := mul_right_cancel₀ hi hEq_i
    exact Int.ofNat.inj hmul
  have hinf : (Set.range (fun k : ℕ => k • x)).Infinite :=
    Set.infinite_range_of_injective hinj
  exact hinf ((hp 0).subset hsub)

private lemma proper_imp_finite_le {d : ℕ} {w : Lattice d → ℕ} (hp : Proper (shortest w))
    (n : ℕ) : {x : Lattice d | w x ≤ n}.Finite := by
  have hsub : {x : Lattice d | w x ≤ n} ⊆ ⋃ k ∈ Set.Iic n, {x : Lattice d | shortest w x = k} := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_setOf_eq]
    exact ⟨shortest w x, le_trans (shortest_le_self w x) hx, rfl⟩
  exact ((Set.finite_Iic n).biUnion fun k _ => hp k).subset hsub

private lemma sum_filter_ne_zero {d : ℕ} (v : List (Lattice d)) :
    (v.filter (fun y => decide (y ≠ 0))).sum = v.sum := by
  induction v with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.sum_cons]
    by_cases ha : a = 0
    · simp only [ha, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        zero_add]
      exact ih
    · simp only [ha, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.sum_cons]
      rw [ih]

private lemma cost_filter_le {d : ℕ} (w : Lattice d → ℕ) (p : Lattice d → Bool)
    (v : List (Lattice d)) : Cost w (v.filter p) ≤ Cost w v := by
  induction v with
  | nil => simp [Cost]
  | cons a t ih =>
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ↓reduceIte, Cost, List.map_cons, List.sum_cons] at ih ⊢
      exact Nat.add_le_add_left ih (w a)
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, Cost, List.map_cons,
        List.sum_cons] at ih ⊢
      exact le_trans ih (Nat.le_add_left _ _)

private lemma length_le_cost {d : ℕ} {w : Lattice d → ℕ} (v : List (Lattice d))
    (hpos : ∀ y ∈ v, 0 < w y) : v.length ≤ Cost w v := by
  induction v with
  | nil => simp [Cost]
  | cons a t ih =>
    simp only [List.length_cons, Cost, List.map_cons, List.sum_cons] at ih ⊢
    have ha : 1 ≤ w a := hpos a (by simp)
    have ht : t.length ≤ (t.map w).sum := ih (fun y hy => hpos y (by simp [hy]))
    omega

private lemma mem_le_cost {d : ℕ} (w : Lattice d → ℕ) {v : List (Lattice d)} {y : Lattice d}
    (hy : y ∈ v) : w y ≤ Cost w v := by
  induction v with
  | nil => cases hy
  | cons a t ih =>
    simp only [Cost, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp hy with rfl | ht
    · exact Nat.le_add_right _ _
    · exact le_trans (ih ht) (Nat.le_add_left _ _)

private lemma finite_lists_of_length {α : Type*} {S : Set α} (hS : S.Finite) :
    ∀ k : ℕ, {v : List α | v.length = k ∧ ∀ y ∈ v, y ∈ S}.Finite
  | 0 => by
    refine (Set.finite_singleton ([] : List α)).subset ?_
    rintro v ⟨hlen, _⟩
    exact List.eq_nil_of_length_eq_zero hlen
  | k + 1 => by
    have ih := finite_lists_of_length hS k
    have hprod := (hS.prod ih).image (fun p : α × List α => p.1 :: p.2)
    refine hprod.subset ?_
    rintro v ⟨hlen, hmem⟩
    cases v with
    | nil => simp at hlen
    | cons a t =>
      refine ⟨(a, t), ⟨hmem a (by simp), ?_, fun y hy => hmem y (by simp [hy])⟩, rfl⟩
      simpa using hlen

private lemma pos_finite_imp_proper {d : ℕ} {w : Lattice d → ℕ}
    (hpos : ∀ x ≠ 0, 0 < w x) (hfin : ∀ n, {x : Lattice d | w x ≤ n}.Finite) :
    Proper (shortest w) := by
  intro n
  let S : Set (Lattice d) := {x | w x ≤ n}
  let T : Set (List (Lattice d)) := ⋃ k ∈ Set.Iic n, {v | v.length = k ∧ ∀ y ∈ v, y ∈ S}
  have hT : T.Finite := (Set.finite_Iic n).biUnion fun k _ => finite_lists_of_length (hfin n) k
  refine (hT.image List.sum).subset ?_
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  obtain ⟨v, hsum, hcost⟩ := shortest_spec w x
  rw [hx] at hcost
  let v' := v.filter (fun y => decide (y ≠ 0))
  refine ⟨v', ?_, ?_⟩
  · have hcost' : Cost w v' ≤ n := by
      rw [← hcost]
      exact cost_filter_le w _ v
    have hmem_ne : ∀ y ∈ v', y ≠ 0 := by
      intro y hy
      exact of_decide_eq_true (List.mem_filter.mp hy).2
    have hlen' : v'.length ≤ n :=
      le_trans (length_le_cost v' fun y hy => hpos y (hmem_ne y hy)) hcost'
    simp only [T, Set.mem_iUnion, Set.mem_Iic, Set.mem_setOf_eq]
    exact ⟨v'.length, hlen', rfl, fun y hy => le_trans (mem_le_cost w hy) hcost'⟩
  · rw [sum_filter_ne_zero, hsum]

end OMA.P_mo_427492

open OMA.P_mo_427492 in
theorem OMA.solution : type_of% @OMA.S_mo_427492.main := by
  intro d
  constructor
  · intro ℓ
    constructor
    · intro hℓ
      exact ⟨ℓ, hℓ.2.1, shortest_eq_self hℓ⟩
    · rintro ⟨w, hw, rfl⟩
      exact isLength_shortest hw
  · intro w _hw
    constructor
    · intro hp
      exact ⟨fun x hx => proper_imp_pos hp hx, proper_imp_finite_le hp⟩
    · rintro ⟨hpos, hfin⟩
      exact pos_finite_imp_proper hpos hfin
