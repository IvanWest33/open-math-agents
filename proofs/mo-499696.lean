import OMAStatements.S_mo_499696

open OMA.S_mo_499696 Set

namespace OMA.P_mo_499696

private abbrev X : Type := Set.Icc (0 : ℝ) 1

private def C : Set X := {x : X | (x : ℝ) < 1 / 2}

private lemma isConnected_X : IsConnected (Set.univ : Set X) := by
  have h : ConnectedSpace X :=
    Subtype.connectedSpace (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))
  exact isConnected_univ

private lemma retroCompact_open_eq_empty_or_univ {W : Set X}
    (hopen : IsOpen W) (hrc : RetroCompact W) : W = ∅ ∨ W = Set.univ := by
  have hcompX : IsCompact (Set.univ : Set X) := isCompact_univ
  have hcompW : IsCompact W := by
    simpa using hrc Set.univ isOpen_univ hcompX
  have hclopen : IsClopen W := ⟨hcompW.isClosed, hopen⟩
  exact isClopen_iff.mp hclopen

private lemma not_globallyConstructible_C : ¬ GloballyConstructible C := by
  rintro ⟨n, U, V, hU, hV, hC⟩
  have hsub : ∀ i, U i ∩ (Set.univ \ V i) = ∅ ∨ U i ∩ (Set.univ \ V i) = Set.univ := by
    intro i
    rcases retroCompact_open_eq_empty_or_univ (hU i).1 (hU i).2 with hUi | hUi <;>
    rcases retroCompact_open_eq_empty_or_univ (hV i).1 (hV i).2 with hVi | hVi <;>
      simp [hUi, hVi]
  have hC_eq : C = ∅ ∨ C = Set.univ := by
    by_cases hex : ∃ i, U i ∩ (Set.univ \ V i) = Set.univ
    · right
      obtain ⟨i, hi⟩ := hex
      rw [hC]
      exact Set.eq_univ_of_subset (Set.subset_iUnion _ i) hi
    · left
      push Not at hex
      rw [hC]
      refine Set.iUnion_eq_empty.mpr fun i => ?_
      exact (hsub i).resolve_right (hex i)
  rcases hC_eq with h0 | h1
  · have hmem : (⟨0, by norm_num, by norm_num⟩ : X) ∈ C := by
      change (0 : ℝ) < 1 / 2
      norm_num
    rw [h0] at hmem
    exact hmem
  · have hmem : (⟨1, by norm_num, by norm_num⟩ : X) ∈ C := by
      rw [h1]
      trivial
    change (1 : ℝ) < 1 / 2 at hmem
    norm_num at hmem

private lemma globallyConstructible_univ {Y : Type} [TopologicalSpace Y] :
    GloballyConstructible (Set.univ : Set Y) := by
  refine ⟨1, fun _ => Set.univ, fun _ => ∅, ?_, ?_, ?_⟩
  · intro _
    exact ⟨isOpen_univ, fun U _ hU => by simpa using hU⟩
  · intro _
    exact ⟨isOpen_empty, fun U _ _ => by simp⟩
  · simp [Set.iUnion_const]

private lemma compact_open_Ioc_eq_empty :
    let U : Set X := {y : X | 0 < (y : ℝ)}
    ∀ K : Set U, IsOpen K → IsCompact K → K = ∅ := by
  intro U K hopen hcomp
  have hIoc_conn : IsConnected (Set.Ioc (0 : ℝ) 1) := isConnected_Ioc (by norm_num)
  have hU_conn : IsConnected U := by
    let φ : ℝ → X := fun y =>
      ⟨max 0 (min 1 y), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hφ_cont : Continuous φ :=
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
    have himg : φ '' Set.Ioc (0 : ℝ) 1 = U := by
      ext ⟨x, hx0, hx1⟩
      constructor
      · rintro ⟨y, ⟨hy0, hy1⟩, hxy⟩
        have hx : max 0 (min 1 y) = x := congrArg Subtype.val hxy
        rw [min_eq_right hy1, max_eq_right (le_of_lt hy0)] at hx
        change (0 : ℝ) < x
        linarith
      · intro hxpos
        refine ⟨x, ⟨hxpos, hx1⟩, Subtype.ext ?_⟩
        change max 0 (min 1 x) = x
        rw [min_eq_right hx1, max_eq_right hx0]
    rw [← himg]
    exact hIoc_conn.image φ hφ_cont.continuousOn
  have : ConnectedSpace U := Subtype.connectedSpace hU_conn
  have hclopen : IsClopen K := ⟨hcomp.isClosed, hopen⟩
  rcases isClopen_iff.mp hclopen with h0 | h1
  · exact h0
  · exfalso
    have hcompU : IsCompact (Set.univ : Set U) := by rwa [← h1]
    have hcompImg : IsCompact ((fun y : U => (y.1 : ℝ)) '' (Set.univ : Set U)) :=
      hcompU.image (continuous_subtype_val.comp continuous_subtype_val)
    have himg : (fun y : U => (y.1 : ℝ)) '' (Set.univ : Set U) = Set.Ioc (0 : ℝ) 1 := by
      ext y
      constructor
      · rintro ⟨⟨⟨x, hx0, hx1⟩, hxpos⟩, _, rfl⟩
        exact ⟨hxpos, hx1⟩
      · rintro ⟨hy0, hy1⟩
        exact ⟨⟨⟨y, le_of_lt hy0, hy1⟩, hy0⟩, trivial, rfl⟩
    rw [himg] at hcompImg
    have hclosed : IsClosed (Set.Ioc (0 : ℝ) 1) := hcompImg.isClosed
    have h0mem : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
      rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl, by norm_num⟩
    rw [hclosed.closure_eq] at h0mem
    exact lt_irrefl (0 : ℝ) h0mem.1

private lemma constructible_C : Constructible C := by
  intro x
  by_cases hx : (x : ℝ) < 1 / 2
  · refine ⟨C, ?_, hx, ?_⟩
    · exact isOpen_lt continuous_subtype_val continuous_const
    · have hpre : (Subtype.val : C → X) ⁻¹' C = Set.univ := by
        ext ⟨y, hy⟩
        simp
      rw [hpre]
      exact globallyConstructible_univ
  · let U : Set X := {y : X | 0 < (y : ℝ)}
    have hxU : x ∈ U := by
      change (0 : ℝ) < (x : ℝ)
      linarith
    have hUopen : IsOpen U := isOpen_lt continuous_const continuous_subtype_val
    refine ⟨U, hUopen, hxU, ?_⟩
    let W : Set U := (Subtype.val : U → X) ⁻¹' C
    have hWopen : IsOpen W :=
      (isOpen_lt continuous_subtype_val continuous_const).preimage continuous_subtype_val
    have hWrc : RetroCompact W := by
      intro K hKopen hKcomp
      have hK0 : K = ∅ := compact_open_Ioc_eq_empty K hKopen hKcomp
      simp [hK0]
    refine ⟨1, fun _ => W, fun _ => ∅, ?_, ?_, ?_⟩
    · intro _
      exact ⟨hWopen, hWrc⟩
    · intro _
      exact ⟨isOpen_empty, fun K _ _ => by simp⟩
    · simp [W, Set.iUnion_const]

end OMA.P_mo_499696

open OMA.P_mo_499696 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro hmain
  have hcompX : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  have hiff := hmain X hcompX C
  exact not_globallyConstructible_C (hiff.mp constructible_C)
