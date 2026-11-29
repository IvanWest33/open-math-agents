import Mathlib

/-! Pair deficits and six-point configurations in three-colour collinear triples. -/
namespace CurveTriangles

open SimpleGraph TripartiteFromTriangles

abbrev Point := EuclideanSpace ℝ (Fin 2)
abbrev Triple := Point × Point × Point

/-- Two distinct vertices specify the original line, in any of the three pairs. -/
theorem linear_of_lines (T : Finset Triple)
    (geo : ∀ e ∈ T, e.2.2 ∈ line[ℝ,e.1,e.2.1] ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2)
    (lines : (T : Set Triple).InjOn (fun e => line[ℝ,e.1,e.2.1])) :
    ExplicitDisjoint T := by
  have ac {a b c : Point} (h : (a,b,c) ∈ T) :
      line[ℝ,a,c] = line[ℝ,a,b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a b)
      (geo _ h).1 (geo _ h).2.1
  have bc {a b c : Point} (h : (a,b,c) ∈ T) :
      line[ℝ,b,c] = line[ℝ,a,b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ a b)
      (geo _ h).1 (geo _ h).2.2
  constructor
  · intro a b c a' h h'
    exact congrArg Prod.fst (lines h h' ((bc h).symm.trans (bc h')))
  · intro a b c b' h h'
    exact congrArg (fun e : Triple => e.2.1) (lines h h' ((ac h).symm.trans (ac h')))
  · intro a b c c' h h'
    exact congrArg (fun e : Triple => e.2.2) (lines h h' rfl)

section Tagged
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
variable (E : Finset (α × β × γ)) [ExplicitDisjoint E]

theorem pair_bounds : E.card ≤ Fintype.card α * Fintype.card β ∧
    E.card ≤ Fintype.card α * Fintype.card γ ∧ E.card ≤ Fintype.card β * Fintype.card γ := by
  classical
  have injAB : Function.Injective (fun t : E => (t.val.1,t.val.2.1)) := by
    rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨a',b',c'⟩,h'⟩ eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain rfl := ExplicitDisjoint.inj₂ h h'
    rfl
  have injAC : Function.Injective (fun t : E => (t.val.1,t.val.2.2)) := by
    rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨a',b',c'⟩,h'⟩ eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain rfl := ExplicitDisjoint.inj₁ h h'
    rfl
  have injBC : Function.Injective (fun t : E => (t.val.2.1,t.val.2.2)) := by
    rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨a',b',c'⟩,h'⟩ eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain rfl := ExplicitDisjoint.inj₀ h h'
    rfl
  exact ⟨by simpa using Fintype.card_le_of_injective _ injAB,
    by simpa using Fintype.card_le_of_injective _ injAC,
    by simpa using Fintype.card_le_of_injective _ injBC⟩

/-- Twice the loss from the density ceiling equals six times the number of
uncovered cross-class pairs plus the squared differences in class sizes. -/
theorem defect :
    let a : ℤ := Fintype.card α
    let b : ℤ := Fintype.card β
    let c : ℤ := Fintype.card γ
    let t : ℤ := E.card
    0 ≤ a*b-t ∧ 0 ≤ a*c-t ∧ 0 ≤ b*c-t ∧
    2*((a+b+c)^2-9*t) =
      6*((a*b-t)+(a*c-t)+(b*c-t))+(a-b)^2+(b-c)^2+(c-a)^2 := by
  dsimp only
  obtain ⟨x,y,z⟩ := pair_bounds E
  exact ⟨sub_nonneg.mpr (by exact_mod_cast x),sub_nonneg.mpr (by exact_mod_cast y),
    sub_nonneg.mpr (by exact_mod_cast z),by ring⟩

/-- The ceiling and its equality case. All three pair sets are fully covered at equality. -/
theorem ceiling :
    let a : ℤ := Fintype.card α
    let b : ℤ := Fintype.card β
    let c : ℤ := Fintype.card γ
    let t : ℤ := E.card
    9*t ≤ (a+b+c)^2 ∧ ((a+b+c)^2 = 9*t ↔ a=b ∧ b=c ∧ a*b=t) := by
  dsimp only
  obtain ⟨ab,ac,bc,eq⟩ := defect E
  generalize (Fintype.card α : ℤ) = a at *
  generalize (Fintype.card β : ℤ) = b at *
  generalize (Fintype.card γ : ℤ) = c at *
  generalize (E.card : ℤ) = t at *
  have z1 := sq_nonneg (a-b)
  have z2 := sq_nonneg (b-c)
  have z3 := sq_nonneg (c-a)
  constructor
  · linarith
  constructor
  · intro h
    have u : (a-b)^2=0 := by linarith
    have v : (b-c)^2=0 := by linarith
    exact ⟨by simpa [sub_eq_zero] using u, by simpa [sub_eq_zero] using v, by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩; ring

/-- An unsupported triple whose three pairs are covered by supplied triples. -/
noncomputable def corners (E : Finset (α × β × γ)) : Finset (α × β × γ) := by
  classical
  exact Finset.univ.filter fun x => x ∉ E ∧
    (∃ c, (x.1,x.2.1,c) ∈ E) ∧ (∃ b, (x.1,b,x.2.2) ∈ E) ∧ (∃ a, (a,x.2.1,x.2.2) ∈ E)

theorem corner_count (η : ℝ)
    (dense : η * (((Fintype.card α + Fintype.card β + Fintype.card γ)^2 : ℕ) : ℝ) ≤ E.card) :
    triangleRemovalBound η * (Fintype.card α + Fintype.card β + Fintype.card γ : ℝ)^3 ≤
      (E.card : ℝ) + (corners E).card := by
  classical
  have sub : (graph E).cliqueFinset 3 ⊆ (E ∪ corners E).map toTriangle := by
    intro t ht
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    obtain ⟨a,b,c,eq,ab,ac,bc⟩ := graph_triple hxy hxz hyz
    apply Finset.mem_map.mpr
    refine ⟨(a,b,c),?_,eq⟩
    by_cases listed : (a,b,c) ∈ E
    · exact Finset.mem_union_left _ listed
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,listed,Graph.in₀₁_iff.mp ab,
        Graph.in₀₂_iff.mp ac, Graph.in₁₂_iff.mp bc⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_map] at count
  have le := count.trans (Finset.card_union_le _ _)
  have many := (farFromTriangleFree E dense).le_card_cliqueFinset
  simp only [Fintype.card_sum, Nat.cast_add, ← add_assoc] at many
  exact many.trans (by exact_mod_cast le)

end Tagged
/-- The corners a,b,c of each triangle are noncollinear. Each side contains a supplied
triple with a different third point. For disjoint colour classes all six points are distinct. -/
noncomputable def planarCorners (A B C : Finset Point) (T : Finset Triple) : Finset Triple := by
  classical
  exact (A ×ˢ (B ×ˢ C)).filter fun e => e.2.2 ∉ line[ℝ,e.1,e.2.1] ∧
    ∃ a' b' c', e.1 ≠ a' ∧ e.2.1 ≠ b' ∧ e.2.2 ≠ c' ∧
      (a',e.2.1,e.2.2) ∈ T ∧ (e.1,b',e.2.2) ∈ T ∧ (e.1,e.2.1,c') ∈ T

/-- The lower bound counts different triples of corner points in the original plane. -/
theorem plane_count (A B C : Finset Point) (T : Finset Triple) (η : ℝ)
    (mem : ∀ e ∈ T, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C)
    (geo : ∀ e ∈ T, e.2.2 ∈ line[ℝ,e.1,e.2.1] ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2)
    (lines : (T : Set Triple).InjOn (fun e => line[ℝ,e.1,e.2.1]))
    (dense : η * (((A.card+B.card+C.card)^2 : ℕ) : ℝ) ≤ T.card) :
    let n : ℕ := A.card+B.card+C.card
    9*T.card ≤ n^2 ∧ triangleRemovalBound η * (n : ℝ)^3 ≤
      (T.card : ℝ) + (planarCorners A B C T).card := by
  classical
  let orig := linear_of_lines T geo lines
  let castTriple (e : A × B × C) : Triple := (e.1.val,e.2.1.val,e.2.2.val)
  have inj : Function.Injective castTriple := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
    change (a.val,b.val,c.val)=(x.val,y.val,z.val) at eq
    simp only [Prod.mk.injEq,Subtype.val_inj] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq; rfl
  let E := Finset.univ.filter fun x : A × B × C => castTriple x ∈ T
  have extE {e : A × B × C} : e ∈ E ↔ castTriple e ∈ T := by simp [E]
  have im : E.image castTriple = T := by
    ext e
    constructor
    · rintro he
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      exact extE.mp hu
    · intro he
      obtain ⟨ha,hb,hc⟩ := mem e he
      let u : A × B × C := (⟨e.1,ha⟩,⟨e.2.1,hb⟩,⟨e.2.2,hc⟩)
      exact Finset.mem_image.mpr ⟨u,extE.mpr he,rfl⟩
  have ce : E.card=T.card := by rw [← im,Finset.card_image_of_injective _ inj]
  let dis : ExplicitDisjoint E := {
    inj₀ := fun ⦃_ _ _ _⦄ h j => Subtype.ext (orig.inj₀ (extE.mp h) (extE.mp j))
    inj₁ := fun ⦃_ _ _ _⦄ h j => Subtype.ext (orig.inj₁ (extE.mp h) (extE.mp j))
    inj₂ := fun ⦃_ _ _ _⦄ h j => Subtype.ext (orig.inj₂ (extE.mp h) (extE.mp j)) }
  have ceilingE := (ceiling E).1
  simp only [Fintype.card_coe,ce] at ceilingE
  refine ⟨by exact_mod_cast ceilingE,?_⟩
  have sub : (corners E).image castTriple ⊆ planarCorners A B C T := by
    intro u hu
    obtain ⟨⟨a,b,c⟩,corner,rfl⟩ := Finset.mem_image.mp hu
    simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and] at corner
    obtain ⟨missing,⟨c',hz⟩,⟨b',hy⟩,⟨a',hx⟩⟩ := corner
    have na : (a : Point) ≠ a' := fun e => missing ((Subtype.ext e : a=a') ▸ hx)
    have nb : (b : Point) ≠ b' := fun e => missing ((Subtype.ext e : b=b') ▸ hy)
    have nc : (c : Point) ≠ c' := fun e => missing ((Subtype.ext e : c=c') ▸ hz)
    have x := extE.mp hx
    have z := extE.mp hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨a.property,Finset.mem_product.mpr ⟨b.property,c.property⟩⟩,
      ?_,a'.val,b'.val,c'.val,na,nb,nc,x,extE.mp hy,z⟩
    intro coll
    have ne : (b : Point) ≠ c := (geo _ x).2.2
    have l1 : line[ℝ,(b : Point),(c : Point)] = line[ℝ,(a' : Point),(b : Point)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) (geo _ x).1 ne
    have l2 : line[ℝ,(b : Point),(c : Point)] = line[ℝ,(a : Point),(b : Point)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) coll ne
    exact na (congrArg Prod.fst (lines x z (l1.symm.trans l2))).symm
  have cmp := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at cmp
  have low := corner_count E η (by simpa [ce] using dense)
  simp only [Fintype.card_coe, ce] at low
  push_cast
  exact low.trans (add_le_add_right (by exact_mod_cast cmp) _)

/-- Every fixed positive density forces a positive cubic proportion of noncollinear
triangles with a supplied third point on each side. -/
theorem many_plane_corners {η : ℝ} (hη : 0<η) :
    ∃ κ : ℝ, 0<κ ∧ ∃ N : ℕ, ∀ (A B C : Finset Point) (T : Finset Triple),
    let n := A.card+B.card+C.card
    N ≤ n →
    (∀ e ∈ T, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C) →
    (∀ e ∈ T, e.2.2 ∈ line[ℝ,e.1,e.2.1] ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) →
    (T : Set Triple).InjOn (fun e => line[ℝ,e.1,e.2.1]) →
    η * (n : ℝ)^2 ≤ T.card →
    κ * (n : ℝ)^3 ≤ (planarCorners A B C T).card := by
  let δ := triangleRemovalBound η
  have hp : 0<δ := triangleRemovalBound_pos hη
  obtain ⟨N, cutoff⟩ := exists_nat_gt (2/δ)
  refine ⟨δ/2,by positivity,N,?_⟩
  intro A B C T
  dsimp only
  intro hn mem geo lines dense
  obtain ⟨cap,low⟩ := plane_count A B C T η mem geo lines (by simpa only [Nat.cast_pow] using dense)
  let n := A.card+B.card+C.card
  change triangleRemovalBound η * (n : ℝ)^3 ≤ _ at low
  change 9*T.card ≤ n^2 at cap
  change δ/2 * (n : ℝ)^3 ≤ _
  have size : (2:ℝ) ≤ δ*n := by
    have e : 2 < (N:ℝ)*δ := (div_lt_iff₀ hp).mp cutoff
    have f : (N:ℝ) ≤ n := by exact_mod_cast hn
    calc 2 ≤ (N:ℝ)*δ := e.le
         _ ≤ n*δ := mul_le_mul_of_nonneg_right f hp.le
         _ = _ := mul_comm _ _
  have cap' : (T.card : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show T.card ≤ n^2 by omega)
  have sm := mul_le_mul_of_nonneg_right size (sq_nonneg (n:ℝ))
  change δ*(n:ℝ)^3 ≤ _ at low
  nlinarith only [cap',sm,low]

/-- Fix two corners and keep linearly many choices for the third one. -/
theorem pin_two_corners (A B C : Finset Point) (T : Finset Triple) {κ : ℝ} (hk : 0<κ)
    (n : ℕ) (hn : n=A.card+B.card+C.card) (hn0 : 0<n)
    (many : κ*(n:ℝ)^3 ≤ (planarCorners A B C T).card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ U ⊆ C, (κ/2)*(n:ℝ) < (U.card:ℝ) ∧
      ∀ c ∈ U, (a,b,c) ∈ planarCorners A B C T := by
  classical
  let V := planarCorners A B C T
  let f (e : Triple) : Point × Point := (e.1,e.2.1)
  have support {e : Triple} (h : e ∈ V) : e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C := by
    have sub : e ∈ A ×ˢ (B ×ˢ C) := (Finset.mem_filter.mp h).1
    simpa only [Finset.mem_product] using sub
  have maps : ∀ e ∈ V, f e ∈ A ×ˢ B := fun e h =>
    Finset.mem_product.mpr ⟨(support h).1,(support h).2.1⟩
  have bound : (A ×ˢ B).card ≤ n^2 := by
    rw [Finset.card_product,pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hq : (A ×ˢ B).card • (κ/2*(n:ℝ)) < (V.card : ℝ) := by
    rw [nsmul_eq_mul]
    calc
      _ ≤ (n:ℝ)^2 * (κ/2*n) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)
      _ < κ*(n:ℝ)^3 := by nlinarith only [mul_pos hk (pow_pos nr 3)]
      _ ≤ _ := many
  obtain ⟨⟨a,b⟩,hab,large⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to maps hq
  let S := V.filter (fun e => f e=(a,b))
  let U := S.image (fun e => e.2.2)
  have spec {c : Point} (hc : c ∈ U) : (a,b,c) ∈ V := by
    obtain ⟨⟨a',b',c'⟩,hh,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hv,hf⟩ := Finset.mem_filter.mp hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
    exact hv
  have same : U.card=S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy e
    obtain ⟨ax,bx⟩ := Prod.mk.inj (Finset.mem_filter.mp hx).2
    obtain ⟨ay,by'⟩ := Prod.mk.inj (Finset.mem_filter.mp hy).2
    exact Prod.ext (ax.trans ay.symm) (Prod.ext (bx.trans by'.symm) e)
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  exact ⟨a,ha,b,hb,U,(fun c hc => (support (spec hc)).2.2),same.symm ▸ large,fun c h => spec h⟩

#print axioms pin_two_corners

#print axioms many_plane_corners

#print axioms plane_count
#print axioms corner_count
#print axioms ceiling
#print axioms defect
end CurveTriangles
