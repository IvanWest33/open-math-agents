import OMAStatements.S_mo_272639

open MeasureTheory Set

namespace OMA.P_mo_272639

private abbrev J : Type := Set.Icc (0 : ℝ) 1

private noncomputable def m : Measure J :=
  Measure.comap (fun x : J => (x : ℝ)) (volume : Measure ℝ)

private noncomputable def μ : Measure (J × J) := m.prod m

/-! ### Part 1: Davies's covering lemma in pure ZFC -/

private def daviesStep {X : Type} (d : ℕ → X → ℝ) (A Y : Set X) : Set X :=
  Y ∪ {z ∈ A | ∃ n₁ n₂ : ℕ, n₁ ≠ n₂ ∧ ∃ p ∈ Y, ∃ q ∈ Y, d n₁ z = d n₁ p ∧ d n₂ z = d n₂ q}

private def daviesCl {X : Type} (d : ℕ → X → ℝ) (A Y : Set X) : Set X :=
  ⋃ k : ℕ, (daviesStep d A)^[k] Y

private lemma subset_daviesStep {X : Type} (d : ℕ → X → ℝ) (A Y : Set X) :
    Y ⊆ daviesStep d A Y := Set.subset_union_left

private lemma daviesStep_mono {X : Type} (d : ℕ → X → ℝ) (A : Set X) :
    Monotone (daviesStep d A) := by
  intro Y₁ Y₂ hY z hz
  rcases hz with hz | ⟨hzA, n₁, n₂, hne, p, hp, q, hq, h1, h2⟩
  · exact Or.inl (hY hz)
  · exact Or.inr ⟨hzA, n₁, n₂, hne, p, hY hp, q, hY hq, h1, h2⟩

private lemma daviesStep_iterate_mono_k {X : Type} (d : ℕ → X → ℝ) (A Y : Set X)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (daviesStep d A)^[k₁] Y ⊆ (daviesStep d A)^[k₂] Y := by
  induction hk with
  | refl => exact Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_daviesStep d A _)

private lemma subset_daviesCl {X : Type} (d : ℕ → X → ℝ) (A Y : Set X) :
    Y ⊆ daviesCl d A Y := by
  intro y hy
  exact Set.mem_iUnion.mpr ⟨0, hy⟩

private lemma daviesCl_mono {X : Type} (d : ℕ → X → ℝ) (A : Set X) :
    Monotone (daviesCl d A) := by
  intro Y₁ Y₂ hY
  refine Set.iUnion_mono fun k => ?_
  exact (daviesStep_mono d A).iterate k hY

private lemma daviesCl_subset {X : Type} (d : ℕ → X → ℝ) {A Y : Set X} (hYA : Y ⊆ A) :
    daviesCl d A Y ⊆ A := by
  refine Set.iUnion_subset fun k => ?_
  induction k with
  | zero => exact hYA
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Set.union_subset ih (fun _ h => h.1)

private lemma daviesCl_closed {X : Type} (d : ℕ → X → ℝ) (A Y : Set X)
    {z : X} (hzA : z ∈ A) {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂)
    {p q : X} (hp : p ∈ daviesCl d A Y) (hq : q ∈ daviesCl d A Y)
    (h1 : d n₁ z = d n₁ p) (h2 : d n₂ z = d n₂ q) :
    z ∈ daviesCl d A Y := by
  rcases Set.mem_iUnion.mp hp with ⟨k₁, hk₁⟩
  rcases Set.mem_iUnion.mp hq with ⟨k₂, hk₂⟩
  refine Set.mem_iUnion.mpr ⟨max k₁ k₂ + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  refine Or.inr ⟨hzA, n₁, n₂, hne, p, ?_, q, ?_, h1, h2⟩
  · exact daviesStep_iterate_mono_k d A Y (le_max_left k₁ k₂) hk₁
  · exact daviesStep_iterate_mono_k d A Y (le_max_right k₁ k₂) hk₂

private lemma mk_daviesStep_le {X : Type} (d : ℕ → X → ℝ)
    (hunique : ∀ {n₁ n₂ : ℕ}, n₁ ≠ n₂ → ∀ {p q : X},
      d n₁ p = d n₁ q → d n₂ p = d n₂ q → p = q)
    (A Y : Set X) :
    Cardinal.mk (daviesStep d A Y) ≤ max Cardinal.aleph0 (Cardinal.mk Y) := by
  classical
  set μ := max Cardinal.aleph0 (Cardinal.mk Y)
  have hμ_inf : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hY_le : Cardinal.mk Y ≤ μ := le_max_right _ _
  -- Define a partial surjection from (ℕ × ℕ) × (Y × Y) onto the added set
  let S := {z ∈ A | ∃ n₁ n₂ : ℕ, n₁ ≠ n₂ ∧ ∃ p ∈ Y, ∃ q ∈ Y, d n₁ z = d n₁ p ∧ d n₂ z = d n₂ q}
  have hS_le : Cardinal.mk S ≤ μ := by
    let P : (ℕ × ℕ) × (Y × Y) → Prop := fun t =>
      t.1.1 ≠ t.1.2 ∧ ∃ z ∈ A, d t.1.1 z = d t.1.1 t.2.1.1 ∧ d t.1.2 z = d t.1.2 t.2.2.1
    let g : {t : (ℕ × ℕ) × (Y × Y) // P t} → S := fun ⟨t, ht⟩ =>
      ⟨ht.2.choose, ht.2.choose_spec.1, t.1.1, t.1.2, ht.1,
        t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2,
        ht.2.choose_spec.2.1, ht.2.choose_spec.2.2⟩
    have hg_surj : Function.Surjective g := by
      rintro ⟨z, hzA, n₁, n₂, hne, p, hp, q, hq, h1, h2⟩
      have hP : P ((n₁, n₂), (⟨p, hp⟩, ⟨q, hq⟩)) := ⟨hne, z, hzA, h1, h2⟩
      refine ⟨⟨((n₁, n₂), (⟨p, hp⟩, ⟨q, hq⟩)), hP⟩, ?_⟩
      ext
      exact hunique hne (hP.2.choose_spec.2.1.trans h1.symm) (hP.2.choose_spec.2.2.trans h2.symm)
    calc Cardinal.mk S
        ≤ Cardinal.mk {t : (ℕ × ℕ) × (Y × Y) // P t} := Cardinal.mk_le_of_surjective hg_surj
      _ ≤ Cardinal.mk ((ℕ × ℕ) × (Y × Y)) := Cardinal.mk_subtype_le P
      _ = (Cardinal.aleph0 * Cardinal.aleph0) * (Cardinal.mk Y * Cardinal.mk Y) := by
            simp [Cardinal.mk_prod, Cardinal.mk_denumerable]
      _ ≤ (μ * μ) * (μ * μ) := by gcongr
      _ = μ := by simp [Cardinal.mul_eq_self hμ_inf]
  calc Cardinal.mk (daviesStep d A Y)
      ≤ Cardinal.mk Y + Cardinal.mk S := Cardinal.mk_union_le Y S
    _ ≤ μ + μ := add_le_add hY_le hS_le
    _ = μ := Cardinal.add_eq_self hμ_inf

private lemma mk_daviesCl_le {X : Type} (d : ℕ → X → ℝ)
    (hunique : ∀ {n₁ n₂ : ℕ}, n₁ ≠ n₂ → ∀ {p q : X},
      d n₁ p = d n₁ q → d n₂ p = d n₂ q → p = q)
    (A Y : Set X) :
    Cardinal.mk (daviesCl d A Y) ≤ max Cardinal.aleph0 (Cardinal.mk Y) := by
  set μ := max Cardinal.aleph0 (Cardinal.mk Y)
  have hμ_inf : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hiter : ∀ k : ℕ, Cardinal.mk ((daviesStep d A)^[k] Y) ≤ μ := by
    intro k
    induction k with
    | zero => exact le_max_right _ _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (mk_daviesStep_le d hunique A _).trans (max_le hμ_inf ih)
  calc Cardinal.mk (daviesCl d A Y)
      ≤ Cardinal.sum (fun k : ℕ => Cardinal.mk ((daviesStep d A)^[k] Y)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : ℕ => μ) := Cardinal.sum_le_sum _ _ hiter
    _ = Cardinal.aleph0 * μ := by simp [Cardinal.sum_const, Cardinal.mk_denumerable]
    _ ≤ μ * μ := by gcongr
    _ = μ := Cardinal.mul_eq_self hμ_inf

private lemma davies_cover_countable {X : Type} (d : ℕ → X → ℝ)
    {A : Set X} (hA : A.Countable) (bad : X → Finset ℕ) :
    ∃ c : X → ℕ, (∀ p ∈ A, c p ∉ bad p) ∧ ∀ n, Set.InjOn (d n) {p ∈ A | c p = n} := by
  classical
  obtain ⟨e, he⟩ := hA.exists_injective_nat
  -- Define a strictly increasing sequence of colors avoiding bad at each index
  let badAt : ℕ → Finset ℕ := fun k =>
    if h : ∃ a : A, e a = k then bad h.choose.1 else ∅
  let colNat : ℕ → ℕ := fun k =>
    Nat.rec ((badAt 0).sup id + 1) (fun i prev => max prev ((badAt (i + 1)).sup id) + 1) k
  have hcol_gt_bad : ∀ k, (badAt k).sup id < colNat k := by
    intro k
    cases k with
    | zero => dsimp [colNat]; omega
    | succ i => dsimp [colNat]; exact Nat.lt_succ_of_le (le_max_right _ _)
  have hcol_strict : StrictMono colNat := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    dsimp [colNat]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  let c : X → ℕ := fun x => if hx : x ∈ A then colNat (e ⟨x, hx⟩) else 0
  refine ⟨c, ?_, ?_⟩
  · intro p hp
    have hmem : ∃ a : A, e a = e ⟨p, hp⟩ := ⟨⟨p, hp⟩, rfl⟩
    have hch : hmem.choose = ⟨p, hp⟩ := he hmem.choose_spec
    have hbad : badAt (e ⟨p, hp⟩) = bad p := by
      dsimp [badAt]
      rw [dif_pos hmem, hch]
    intro hcontra
    have hle : c p ≤ (bad p).sup id := Finset.le_sup (f := id) hcontra
    have hlt := hcol_gt_bad (e ⟨p, hp⟩)
    rw [hbad] at hlt
    have hcp : c p = colNat (e ⟨p, hp⟩) := dif_pos hp
    omega
  · intro n p hp q hq _
    have hcp : c p = colNat (e ⟨p, hp.1⟩) := dif_pos hp.1
    have hcq : c q = colNat (e ⟨q, hq.1⟩) := dif_pos hq.1
    have heq : colNat (e ⟨p, hp.1⟩) = colNat (e ⟨q, hq.1⟩) := by
      rw [← hcp, ← hcq, hp.2, hq.2]
    have heq2 : (⟨p, hp.1⟩ : A) = ⟨q, hq.1⟩ := he (hcol_strict.injective heq)
    exact congrArg Subtype.val heq2

private lemma davies_cover {X : Type} (d : ℕ → X → ℝ)
    (hunique : ∀ {n₁ n₂ : ℕ}, n₁ ≠ n₂ → ∀ {p q : X},
      d n₁ p = d n₁ q → d n₂ p = d n₂ q → p = q) :
    ∀ (κ : Cardinal.{0}) (A : Set X), Cardinal.mk A ≤ κ →
      ∀ (bad : X → Finset ℕ),
        ∃ c : X → ℕ, (∀ p ∈ A, c p ∉ bad p) ∧
          ∀ n, Set.InjOn (d n) {p ∈ A | c p = n} := by
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro A hA bad
    by_cases hcount : κ ≤ Cardinal.aleph0
    · have hAc : A.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hA.trans hcount)
      exact davies_cover_countable d hAc bad
    · push Not at hcount
      by_cases hlt : Cardinal.mk A < κ
      · exact ih (Cardinal.mk A) hlt A le_rfl bad
      · have hmkA : Cardinal.mk A = κ := le_antisymm hA (not_lt.mp hlt)
        -- Obtain a well-order on A of order type κ.ord (initial ordinal)
        obtain ⟨r, hr, htype⟩ := Cardinal.exists_ord_eq A
        -- Every initial segment of (A, r) has cardinality < κ
        have hinit : ∀ a : A, Cardinal.mk {b : A | r b a} < κ := fun a => by
          have h := Cardinal.card_typein_lt a htype
          rw [hmkA] at h
          exact h
        let B' : A → Set X := fun a =>
          daviesCl d A ((Subtype.val : A → X) '' {b : A | r b a ∨ b = a})
        let C : A → Set X := fun a => ⋃ b ∈ {b : A | r b a}, B' b
        let D : A → Set X := fun a => B' a \ C a
        -- B' is monotone in r
        have hB'_mono : ∀ {a₁ a₂ : A}, r a₁ a₂ → B' a₁ ⊆ B' a₂ := by
          intro a₁ a₂ h12
          refine daviesCl_mono d A (Set.image_mono fun b hb => ?_)
          rcases hb with hba | rfl
          · exact Or.inl (IsTrans.trans _ _ _ hba h12)
          · exact Or.inl h12
        -- B' a ⊆ A
        have hB'_sub : ∀ a : A, B' a ⊆ A := fun a =>
          daviesCl_subset d (by rintro _ ⟨b, _, rfl⟩; exact b.2)
        -- C a is closed under daviesStep intersections
        have hC_closed : ∀ a : A, ∀ {z : X}, z ∈ A → ∀ {n₁ n₂ : ℕ}, n₁ ≠ n₂ →
            ∀ {p q : X}, p ∈ C a → q ∈ C a → d n₁ z = d n₁ p → d n₂ z = d n₂ q → z ∈ C a := by
          intro a z hzA n₁ n₂ hne p q hp hq h1 h2
          rcases Set.mem_iUnion₂.mp hp with ⟨b₁, hb₁, hp₁⟩
          rcases Set.mem_iUnion₂.mp hq with ⟨b₂, hb₂, hq₂⟩
          rcases trichotomous_of r b₁ b₂ with h12 | rfl | h21
          · refine Set.mem_iUnion₂.mpr ⟨b₂, hb₂, ?_⟩
            exact daviesCl_closed d A _ hzA hne (hB'_mono h12 hp₁) hq₂ h1 h2
          · refine Set.mem_iUnion₂.mpr ⟨b₁, hb₁, ?_⟩
            exact daviesCl_closed d A _ hzA hne hp₁ hq₂ h1 h2
          · refine Set.mem_iUnion₂.mpr ⟨b₁, hb₁, ?_⟩
            exact daviesCl_closed d A _ hzA hne hp₁ (hB'_mono h21 hq₂) h1 h2
        -- Cardinality of D a is strictly less than κ
        have hmkD : ∀ a : A, Cardinal.mk (D a) < κ := by
          intro a
          have hsub_le : Cardinal.mk ({b : A | r b a ∨ b = a} : Set A) < κ := by
            have heq : ({b : A | r b a ∨ b = a} : Set A) = {b : A | r b a} ∪ {a} := by
              ext b; simp [or_comm]
            rw [heq]
            calc Cardinal.mk (({b : A | r b a} ∪ {a} : Set A))
                ≤ Cardinal.mk ({b : A | r b a} : Set A) + Cardinal.mk ({a} : Set A) :=
                  Cardinal.mk_union_le _ _
              _ < κ := Cardinal.add_lt_of_lt (le_of_lt hcount) (hinit a)
                  (by simp; exact lt_trans (Cardinal.one_lt_aleph0) hcount)
          have himg : Cardinal.mk ((Subtype.val : A → X) '' {b : A | r b a ∨ b = a}) < κ :=
            lt_of_le_of_lt Cardinal.mk_image_le hsub_le
          have hcl : Cardinal.mk (B' a) < κ :=
            lt_of_le_of_lt (mk_daviesCl_le d hunique A _) (max_lt hcount himg)
          exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset Set.diff_subset) hcl
        -- For each a : A and z ∈ D a, at most one n shares a d_n value with C a
        have hbad_extra : ∀ (a : A) (z : X), z ∈ D a →
            ∃ F : Finset ℕ, ∀ n : ℕ, (∃ p ∈ C a, d n z = d n p) → n ∈ F := by
          intro a z hzD
          classical
          by_cases hex : ∃ n : ℕ, ∃ p ∈ C a, d n z = d n p
          · refine ⟨{hex.choose}, fun n ⟨p, hp, hnp⟩ => ?_⟩
            rw [Finset.mem_singleton]
            by_contra hne
            have hzA : z ∈ A := hB'_sub a hzD.1
            obtain ⟨q, hq, hnq⟩ := hex.choose_spec
            have hzC : z ∈ C a := hC_closed a hzA hne hp hq hnp hnq
            exact hzD.2 hzC
          · exact ⟨∅, fun n h => (hex ⟨n, h⟩).elim⟩
        -- Apply IH to each D a!
        have hcolD : ∀ a : A, ∃ c_a : X → ℕ,
            (∀ z ∈ D a, c_a z ∉ bad z ∧ ¬ ∃ p ∈ C a, d (c_a z) z = d (c_a z) p) ∧
            ∀ n, Set.InjOn (d n) {z ∈ D a | c_a z = n} := by
          intro a
          classical
          let bad' : X → Finset ℕ := fun z =>
            if hz : z ∈ D a then bad z ∪ (hbad_extra a z hz).choose else bad z
          obtain ⟨c_a, hc1, hc2⟩ := ih (Cardinal.mk (D a)) (hmkD a) (D a) le_rfl bad'
          refine ⟨c_a, fun z hz => ?_, hc2⟩
          have hnot := hc1 z hz
          dsimp [bad'] at hnot
          rw [dif_pos hz, Finset.mem_union, not_or] at hnot
          refine ⟨hnot.1, fun hex => hnot.2 ((hbad_extra a z hz).choose_spec _ hex)⟩
        choose colA hcolA_bad hcolA_inj using hcolD
        -- Every x ∈ A lies in a unique D a (namely the r-least a with x ∈ B' a)
        have hcover : ∀ x : A, ∃ a : A, x.1 ∈ D a := by
          intro x
          have hne : {a : A | x.1 ∈ B' a}.Nonempty :=
            ⟨x, subset_daviesCl d A _ ⟨x, Or.inr rfl, rfl⟩⟩
          let a₀ := hr.wf.min {a : A | x.1 ∈ B' a} hne
          have ha₀_mem : x.1 ∈ B' a₀ := hr.wf.min_mem _ hne
          refine ⟨a₀, ha₀_mem, ?_⟩
          intro hcontra
          rcases Set.mem_iUnion₂.mp hcontra with ⟨b, hba, hxb⟩
          exact hr.wf.not_lt_min _ hxb hba
        choose slice hslice using hcover
        -- Assemble global coloring
        classical
        let c : X → ℕ := fun x => if hx : x ∈ A then colA (slice ⟨x, hx⟩) x else 0
        refine ⟨c, ?_, ?_⟩
        · intro p hp
          have hcp : c p = colA (slice ⟨p, hp⟩) p := dif_pos hp
          rw [hcp]
          exact (hcolA_bad (slice ⟨p, hp⟩) p (hslice ⟨p, hp⟩)).1
        · intro n p hp q hq hdeq
          have hcp : c p = colA (slice ⟨p, hp.1⟩) p := dif_pos hp.1
          have hcq : c q = colA (slice ⟨q, hq.1⟩) q := dif_pos hq.1
          set a₁ := slice ⟨p, hp.1⟩
          set a₂ := slice ⟨q, hq.1⟩
          have hpD : p ∈ D a₁ := hslice ⟨p, hp.1⟩
          have hqD : q ∈ D a₂ := hslice ⟨q, hq.1⟩
          have hpcol : colA a₁ p = n := hcp ▸ hp.2
          have hqcol : colA a₂ q = n := hcq ▸ hq.2
          rcases trichotomous_of r a₁ a₂ with h12 | heq | h21
          · exfalso
            have hpC : p ∈ C a₂ := Set.mem_iUnion₂.mpr ⟨a₁, h12, hpD.1⟩
            exact (hcolA_bad a₂ q hqD).2 ⟨p, hpC, by rw [hqcol]; exact hdeq.symm⟩
          · rw [heq] at hpD hpcol
            exact hcolA_inj a₂ n ⟨hpD, hpcol⟩ ⟨hqD, hqcol⟩ hdeq
          · exfalso
            have hqC : q ∈ C a₁ := Set.mem_iUnion₂.mpr ⟨a₂, h21, hqD.1⟩
            exact (hcolA_bad a₁ p hpD).2 ⟨q, hqC, by rw [hpcol]; exact hdeq⟩

/-! ### Part 2: Measure-preserving horizontal shear bijections on `J × J` -/

private noncomputable def shiftVal (c x : ℝ) : ℝ :=
  if x < 1 then (if x + c < 1 then x + c else x + c - 1) else 1

private lemma shiftVal_mem_Icc {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : shiftVal c x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold shiftVal
  split_ifs with h1 h2
  · exact ⟨by linarith [hx.1], by linarith⟩
  · exact ⟨by linarith, by linarith [hx.2]⟩
  · exact ⟨by norm_num, le_rfl⟩

private noncomputable def shiftJ (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) (x : J) : J :=
  ⟨shiftVal c x.1, shiftVal_mem_Icc hc0 hc1 x.2⟩

private lemma shiftJ_bijective (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Function.Bijective (shiftJ c hc0 hc1) := by
  let invVal : ℝ → ℝ := fun u =>
    if u < 1 then (if c ≤ u then u - c else u - c + 1) else 1
  have hinv_mem : ∀ u : J, invVal u.1 ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    dsimp [invVal]
    split_ifs with h1 h2
    · exact ⟨by linarith, by linarith [u.2.2]⟩
    · exact ⟨by linarith [u.2.1], by linarith⟩
    · exact ⟨by norm_num, le_rfl⟩
  let g : J → J := fun u => ⟨invVal u.1, hinv_mem u⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
  · intro x
    ext
    change invVal (shiftVal c x.1) = x.1
    dsimp [invVal, shiftVal]
    have hx0 := x.2.1
    have hx1 := x.2.2
    by_cases h1 : x.1 < 1
    · rw [if_pos h1]
      by_cases h2 : x.1 + c < 1
      · rw [if_pos h2, if_pos h2, if_pos (by linarith)]
        ring
      · rw [if_neg h2, if_pos (by linarith), if_neg (by linarith)]
        ring
    · have hx_eq : x.1 = 1 := le_antisymm hx1 (not_lt.mp h1)
      rw [if_neg h1, if_neg (lt_irrefl 1), hx_eq]
  · intro u
    ext
    change shiftVal c (invVal u.1) = u.1
    dsimp [invVal, shiftVal]
    have hu0 := u.2.1
    have hu1 := u.2.2
    by_cases h1 : u.1 < 1
    · rw [if_pos h1]
      by_cases h2 : c ≤ u.1
      · rw [if_pos h2, if_pos (by linarith), if_pos (by linarith)]
        ring
      · rw [if_neg h2, if_pos (by linarith), if_neg (by linarith)]
        ring
    · have hu_eq : u.1 = 1 := le_antisymm hu1 (not_lt.mp h1)
      rw [if_neg h1, if_neg (lt_irrefl 1), hu_eq]

private lemma measurable_shiftJ (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Measurable (shiftJ c hc0 hc1) := by
  refine Measurable.subtype_mk ?_
  unfold shiftVal
  refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) ?_ measurable_const
  refine Measurable.ite
    (measurableSet_lt (measurable_subtype_coe.add measurable_const) measurable_const)
    (measurable_subtype_coe.add measurable_const)
    ((measurable_subtype_coe.add measurable_const).sub measurable_const)

private lemma m_apply {s : Set J} (hs : MeasurableSet s) :
    m s = volume ((Subtype.val : J → ℝ) '' s) := by
  unfold m
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr ht)
    volume hs

private instance : IsProbabilityMeasure m := by
  constructor
  rw [m_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe_subtype]
  change volume (Set.Icc (0 : ℝ) 1) = 1
  simp [Real.volume_Icc]

private lemma measurePreserving_shiftJ (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    MeasurePreserving (shiftJ c hc0 hc1) m m := by
  refine ⟨measurable_shiftJ c hc0 hc1, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_shiftJ c hc0 hc1) hs,
      m_apply ((measurable_shiftJ c hc0 hc1) hs), m_apply hs]
  -- Compare images in ℝ by splitting s into [0, c), [c, 1), and {1}
  set E : Set ℝ := Subtype.val '' s
  have hE_meas : MeasurableSet E :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs
  have hE_sub : E ⊆ Set.Icc 0 1 := by rintro _ ⟨x, _, rfl⟩; exact x.2
  set E1 := E ∩ Set.Ico 0 c
  set E2 := E ∩ Set.Ico c 1
  set E3 := E ∩ {1}
  have hE_eq : E = E1 ∪ E2 ∪ E3 := by
    ext t
    simp only [E1, E2, E3, mem_union, mem_inter_iff, mem_Ico, mem_singleton_iff]
    constructor
    · intro ht
      have h0 := (hE_sub ht).1
      have h1 := (hE_sub ht).2
      by_cases hlt1 : t < 1
      · by_cases hltc : t < c
        · exact Or.inl (Or.inl ⟨ht, h0, hltc⟩)
        · exact Or.inl (Or.inr ⟨ht, not_lt.mp hltc, hlt1⟩)
      · exact Or.inr ⟨ht, le_antisymm h1 (not_lt.mp hlt1)⟩
    · rintro ((h | h) | h) <;> exact h.1
  -- Compute image of preimage under Subtype.val
  set F : Set ℝ := Subtype.val '' (shiftJ c hc0 hc1 ⁻¹' s)
  have hF_eq : F = ((fun x => x + (c - 1)) ⁻¹' E1) ∪ ((fun x => x + c) ⁻¹' E2) ∪ E3 := by
    ext x
    simp only [F, E, E1, E2, E3, mem_image, mem_preimage, mem_union, mem_inter_iff,
      mem_Ico, mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hy⟩, hys, rfl⟩
      dsimp [shiftJ, shiftVal] at hys
      by_cases h1 : y < 1
      · by_cases h2 : y + c < 1
        · left; right
          refine ⟨⟨⟨y + c, by linarith [hy.1], by linarith⟩, ?_, rfl⟩, by linarith [hy.1], h2⟩
          simpa [h1, h2] using hys
        · left; left
          refine ⟨⟨⟨y + c - 1, by linarith, by linarith [hy.2]⟩, ?_, by ring⟩, by linarith, by linarith⟩
          simpa [h1, h2] using hys
      · have hy1 : y = 1 := le_antisymm hy.2 (not_lt.mp h1)
        right
        refine ⟨⟨⟨1, by norm_num, le_rfl⟩, ?_, hy1.symm⟩, hy1⟩
        have hsub : (⟨1, by norm_num, le_rfl⟩ : J) =
            ⟨if y < 1 then if y + c < 1 then y + c else y + c - 1 else 1,
              shiftVal_mem_Icc hc0 hc1 hy⟩ := by
          ext; dsimp; rw [if_neg h1]
        rw [hsub]; exact hys
    · rintro ((⟨⟨⟨u, hu⟩, hus, heq⟩, hlo, hhi⟩ | ⟨⟨⟨u, hu⟩, hus, heq⟩, hlo, hhi⟩) | ⟨⟨⟨u, hu⟩, hus, heq⟩, rfl⟩)
      · have hx0 : 0 ≤ x := by linarith
        have hx1 : x < 1 := by linarith
        refine ⟨⟨x, hx0, le_of_lt hx1⟩, ?_, rfl⟩
        have hge : ¬ x + c < 1 := by linarith
        have hsub : (⟨shiftVal c x, shiftVal_mem_Icc hc0 hc1 ⟨hx0, le_of_lt hx1⟩⟩ : J) = ⟨u, hu⟩ := by
          ext; dsimp [shiftVal]; rw [if_pos hx1, if_neg hge]; linarith
        simpa [shiftJ, hsub] using hus
      · have hx0 : 0 ≤ x := by linarith
        have hx1 : x < 1 := by linarith
        refine ⟨⟨x, hx0, le_of_lt hx1⟩, ?_, rfl⟩
        have hlt : x + c < 1 := by linarith
        have hsub : (⟨shiftVal c x, shiftVal_mem_Icc hc0 hc1 ⟨hx0, le_of_lt hx1⟩⟩ : J) = ⟨u, hu⟩ := by
          ext; dsimp [shiftVal]; rw [if_pos hx1, if_pos hlt]; linarith
        simpa [shiftJ, hsub] using hus
      · refine ⟨⟨1, by norm_num, le_rfl⟩, ?_, rfl⟩
        have hsub : (⟨shiftVal c 1, shiftVal_mem_Icc hc0 hc1 ⟨by norm_num, le_rfl⟩⟩ : J) = ⟨u, hu⟩ := by
          ext; dsimp [shiftVal]; rw [if_neg (lt_irrefl 1)]; exact heq.symm
        simpa [shiftJ, hsub] using hus
  -- Pairwise disjointness on both sides & translation invariance
  have hE1_m : MeasurableSet E1 := hE_meas.inter measurableSet_Ico
  have hE2_m : MeasurableSet E2 := hE_meas.inter measurableSet_Ico
  have hE3_m : MeasurableSet E3 := hE_meas.inter (measurableSet_singleton 1)
  have hd_E12 : Disjoint E1 E2 :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h2.2.1 h1.2.2
  have hd_F12 : Disjoint ((fun x => x + (c - 1)) ⁻¹' E1) ((fun x => x + c) ⁻¹' E2) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2.1, h2.2.2]
  have hd_E12_3 : Disjoint (E1 ∪ E2) E3 :=
    Set.disjoint_left.mpr fun x h12 h3 => by
      have hx1 : x = 1 := h3.2
      rcases h12 with h1 | h2
      · linarith [h1.2.2, hx1]
      · linarith [h2.2.2, hx1]
  have hd_F12_3 : Disjoint (((fun x => x + (c - 1)) ⁻¹' E1) ∪ ((fun x => x + c) ⁻¹' E2)) E3 :=
    Set.disjoint_left.mpr fun x h12 h3 => by
      have hx1 : x = 1 := h3.2
      rcases h12 with h1 | h2
      · linarith [h1.2.2, hx1]
      · linarith [h2.2.2, hx1]
  rw [hF_eq, hE_eq,
      measure_union hd_F12_3 hE3_m, measure_union hd_E12_3 hE3_m,
      measure_union hd_F12 ((measurable_id.add measurable_const) hE2_m),
      measure_union hd_E12 hE2_m,
      measure_preimage_add_right volume (c - 1) E1,
      measure_preimage_add_right volume c E2]

private noncomputable def shear (n : ℕ) (p : J × J) : J × J :=
  let c : ℝ := p.2.1 / ((n : ℝ) + 2)
  have hc0 : 0 ≤ c := div_nonneg p.2.2.1 (by positivity)
  have hc1 : c < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [p.2.2.2]
  (shiftJ c hc0 hc1 p.1, p.2)

private lemma shear_bijective (n : ℕ) : Function.Bijective (shear n) := by
  constructor
  · intro p₁ p₂ h
    have h2 : p₁.2 = p₂.2 := by simpa [shear] using congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    ext
    · have h1' : shiftJ (p₁.2.1 / ((n : ℝ) + 2))
          (div_nonneg p₁.2.2.1 (by positivity))
          ((div_lt_one (by positivity)).mpr (by linarith [p₁.2.2.2])) p₁.1 =
        shiftJ (p₁.2.1 / ((n : ℝ) + 2))
          (div_nonneg p₁.2.2.1 (by positivity))
          ((div_lt_one (by positivity)).mpr (by linarith [p₁.2.2.2])) p₂.1 := by
        simpa [shear, h2] using h1
      exact congrArg Subtype.val ((shiftJ_bijective _ _ _).1 h1')
    · exact congrArg Subtype.val h2
  · rintro ⟨u, y⟩
    have hc0 : 0 ≤ y.1 / ((n : ℝ) + 2) := div_nonneg y.2.1 (by positivity)
    have hc1 : y.1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [y.2.2])
    obtain ⟨x, hx⟩ := (shiftJ_bijective _ hc0 hc1).2 u
    exact ⟨(x, y), Prod.ext hx rfl⟩

private lemma measurable_shear (n : ℕ) : Measurable (shear n) := by
  refine Measurable.prodMk ?_ measurable_snd
  refine Measurable.subtype_mk ?_
  have h1 : Measurable (fun p : J × J => p.1.1) := measurable_subtype_coe.comp measurable_fst
  have h2 : Measurable (fun p : J × J => p.2.1 / ((n : ℝ) + 2)) :=
    (measurable_subtype_coe.comp measurable_snd).div_const _
  unfold shiftVal
  refine Measurable.ite (measurableSet_lt h1 measurable_const) ?_ measurable_const
  refine Measurable.ite (measurableSet_lt (h1.add h2) measurable_const)
    (h1.add h2) ((h1.add h2).sub measurable_const)

private lemma measurePreserving_shear (n : ℕ) : MeasurePreserving (shear n) μ μ := by
  refine ⟨measurable_shear n, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_shear n) hs]
  -- Use Measure.prod_apply_symm to integrate over y : J first!
  rw [μ, Measure.prod_apply_symm (measurable_shear n hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y => ?_
  have hc0 : 0 ≤ y.1 / ((n : ℝ) + 2) := div_nonneg y.2.1 (by positivity)
  have hc1 : y.1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [y.2.2])
  have hsec : MeasurableSet ((fun x => (x, y)) ⁻¹' s) :=
    hs.preimage measurable_prodMk_right
  have hpre : ((fun x => (x, y)) ⁻¹' (shear n ⁻¹' s)) =
      shiftJ (y.1 / ((n : ℝ) + 2)) hc0 hc1 ⁻¹' ((fun x => (x, y)) ⁻¹' s) := rfl
  change m ((fun x => (x, y)) ⁻¹' (shear n ⁻¹' s)) = m ((fun x => (x, y)) ⁻¹' s)
  rw [hpre]
  exact (measurePreserving_shiftJ _ hc0 hc1).measure_preimage hsec.nullMeasurableSet

/-! ### Part 3: Covering the positive-measure square `S = [1/4, 3/4] × [0, 1/2]` -/

private def S : Set (J × J) :=
  {p : J × J | (1 / 4 : ℝ) ≤ p.1.1 ∧ p.1.1 ≤ 3 / 4 ∧ p.2.1 ≤ 1 / 2}

private lemma measurableSet_S : MeasurableSet S := by
  have h1 : Measurable (fun p : J × J => p.1.1) := measurable_subtype_coe.comp measurable_fst
  have h2 : Measurable (fun p : J × J => p.2.1) := measurable_subtype_coe.comp measurable_snd
  exact (measurableSet_le measurable_const h1).inter
    ((measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const))

private lemma μ_S_ne_zero : μ S ≠ 0 := by
  let S1 : Set J := {x : J | (1 / 4 : ℝ) ≤ x.1 ∧ x.1 ≤ 3 / 4}
  let S2 : Set J := {y : J | y.1 ≤ 1 / 2}
  have hS_eq : S = S1 ×ˢ S2 := by ext p; simp [S, S1, S2, and_assoc]
  have hS1_m : MeasurableSet S1 :=
    (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  have hS2_m : MeasurableSet S2 := measurableSet_le measurable_subtype_coe measurable_const
  rw [hS_eq, μ, Measure.prod_prod, m_apply hS1_m, m_apply hS2_m]
  have himg1 : (Subtype.val : J → ℝ) '' S1 = Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    ext t; simp only [S1, mem_image, mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro ht; exact ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, ht, rfl⟩
  have himg2 : (Subtype.val : J → ℝ) '' S2 = Set.Icc (0 : ℝ) (1 / 2) := by
    ext t; simp only [S2, mem_image, mem_Icc]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩
    · intro ht; exact ⟨⟨t, ht.1, by linarith [ht.2]⟩, ht.2, rfl⟩
  rw [himg1, himg2, Real.volume_Icc, Real.volume_Icc]
  norm_num

private noncomputable def dir (n : ℕ) (p : J × J) : ℝ :=
  p.1.1 - p.2.1 / ((n : ℝ) + 2)

private lemma dir_unique {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) {p q : J × J}
    (h1 : dir n₁ p = dir n₁ q) (h2 : dir n₂ p = dir n₂ q) : p = q := by
  dsimp [dir] at h1 h2
  have hdiff : (p.2.1 - q.2.1) * (((n₂ : ℝ) + 2)⁻¹ - ((n₁ : ℝ) + 2)⁻¹) = 0 := by
    have hsub : (p.1.1 - p.2.1 / ((n₁ : ℝ) + 2)) - (p.1.1 - p.2.1 / ((n₂ : ℝ) + 2)) =
        (q.1.1 - q.2.1 / ((n₁ : ℝ) + 2)) - (q.1.1 - q.2.1 / ((n₂ : ℝ) + 2)) := by
      linarith
    calc (p.2.1 - q.2.1) * (((n₂ : ℝ) + 2)⁻¹ - ((n₁ : ℝ) + 2)⁻¹)
        = (p.1.1 - p.2.1 / ((n₁ : ℝ) + 2)) - (p.1.1 - p.2.1 / ((n₂ : ℝ) + 2)) -
            ((q.1.1 - q.2.1 / ((n₁ : ℝ) + 2)) - (q.1.1 - q.2.1 / ((n₂ : ℝ) + 2))) := by
          simp only [div_eq_mul_inv]; ring
      _ = 0 := sub_eq_zero.mpr hsub
  have hne_frac : (((n₂ : ℝ) + 2)⁻¹ - ((n₁ : ℝ) + 2)⁻¹) ≠ 0 := by
    intro h0
    have heq : ((n₂ : ℝ) + 2)⁻¹ = ((n₁ : ℝ) + 2)⁻¹ := sub_eq_zero.mp h0
    have hcast : (n₂ : ℝ) + 2 = (n₁ : ℝ) + 2 := inv_injective heq
    exact hne (Nat.cast_injective (by linarith : (n₁ : ℝ) = (n₂ : ℝ)))
  have hy : p.2.1 = q.2.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne_frac)
  have hx : p.1.1 = q.1.1 := by rw [hy] at h1; linarith
  exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)

private lemma shear_of_dir (n : ℕ) {p : J × J} (hp : p ∈ S) :
    shear n (⟨dir n p, by
      dsimp [dir]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv : p.2.1 / ((n : ℝ) + 2) ≤ 1 / 4 := by
        rw [div_le_iff₀ hpos]
        nlinarith [hp.2.2, p.2.2.1, Nat.cast_nonneg (α := ℝ) n]
      exact ⟨by linarith [hp.1], by linarith [hp.2.1, div_nonneg p.2.2.1 (le_of_lt hpos)]⟩⟩, p.2) = p := by
  ext
  · dsimp [shear, shiftJ, shiftVal, dir]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : p.1.1 - p.2.1 / ((n : ℝ) + 2) < 1 := by
      linarith [hp.2.1, div_nonneg p.2.2.1 (le_of_lt hpos)]
    have h2 : p.1.1 - p.2.1 / ((n : ℝ) + 2) + p.2.1 / ((n : ℝ) + 2) < 1 := by
      linarith [hp.2.1]
    rw [if_pos h1, if_pos h2]
    ring
  · rfl

end OMA.P_mo_272639

open OMA.P_mo_272639 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_272639.main := by
  classical
  dsimp only
  intro hall
  obtain ⟨c, _, hcinj⟩ :=
    davies_cover dir (fun hne _ _ h1 h2 => dir_unique hne h1 h2) (Cardinal.mk S) S le_rfl (fun _ => ∅)
  -- For each n : ℕ and x : J, pick the unique p ∈ S with c p = n and dir n p = x.1 (if any)
  let K : ℕ → J → J := fun n x =>
    if h : ∃ p ∈ S, c p = n ∧ dir n p = x.1 then h.choose.2 else ⟨0, by norm_num, by norm_num⟩
  have hS_cov : S ⊆ ⋃ n : ℕ, (shear n) '' (Set.range (fun x : J => (x, K n x))) := by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨c p, ?_⟩
    have hdir_mem : dir (c p) p ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [dir]
      have hpos : (0 : ℝ) < (c p : ℝ) + 2 := by positivity
      have hdiv : p.2.1 / ((c p : ℝ) + 2) ≤ 1 / 4 := by
        rw [div_le_iff₀ hpos]
        nlinarith [hp.2.2, p.2.2.1, Nat.cast_nonneg (α := ℝ) (c p)]
      exact ⟨by linarith [hp.1], by linarith [hp.2.1, div_nonneg p.2.2.1 (le_of_lt hpos)]⟩
    let x : J := ⟨dir (c p) p, hdir_mem⟩
    have hex : ∃ q ∈ S, c q = c p ∧ dir (c p) q = x.1 := ⟨p, hp, rfl, rfl⟩
    have hch_eq : hex.choose = p := by
      obtain ⟨hqS, hqc, hqdir⟩ := hex.choose_spec
      exact hcinj (c p) ⟨hqS, hqc⟩ ⟨hp, rfl⟩ hqdir
    have hKx : K (c p) x = p.2 := by
      dsimp [K]
      rw [dif_pos hex, hch_eq]
    refine ⟨(x, K (c p) x), ⟨x, rfl⟩, ?_⟩
    rw [hKx]
    exact shear_of_dir (c p) hp
  have hzero := hall K shear (fun n => ⟨shear_bijective n, measurePreserving_shear n⟩)
    S measurableSet_S.nullMeasurableSet hS_cov
  exact μ_S_ne_zero hzero
