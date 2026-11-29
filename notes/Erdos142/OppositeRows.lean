import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-! Four-term progressions alternating between two opposite residue classes modulo four.
The two rows are indexed in their interleaving: coordinate t lifts to r+2*t, r=0 or 1. -/
namespace OppositeRows

def starts (A : Finset ℕ) (h : ℕ) := A.filter (fun x => x+h ∈ A)

def shift (C : Finset ℕ) (s : ℕ) := C.image (·+s)

private theorem mem_starts {A : Finset ℕ} {h x : ℕ} :
    x ∈ starts A h ↔ x ∈ A ∧ x+h ∈ A := Finset.mem_filter

private theorem mem_shift {C : Finset ℕ} {s y : ℕ} :
    y ∈ shift C s ↔ ∃ x ∈ C, x+s=y := Finset.mem_image

private theorem card_shift (C : Finset ℕ) (s : ℕ) : (shift C s).card = C.card :=
  Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

def occupied (A B : Finset ℕ) (t : ℕ) : Prop :=
  if t%2=0 then t/2 ∈ A else t/2 ∈ B

def run (A B : Finset ℕ) (s : ℕ) : Prop :=
  ∃ t : ℕ, ∀ i : ℕ, i<4 → occupied A B (t+i*(2*s+1))

private theorem occupied_even (A B : Finset ℕ) (x : ℕ) :
    occupied A B (2*x) ↔ x ∈ A := by
  unfold occupied
  rw [if_pos (by omega), show 2*x/2=x by omega]

private theorem occupied_odd (A B : Finset ℕ) (x : ℕ) :
    occupied A B (2*x+1) ↔ x ∈ B := by
  unfold occupied
  rw [if_neg (by omega), show (2*x+1)/2=x by omega]

private theorem even_start (A B : Finset ℕ) (x s : ℕ) :
    (∀ i : ℕ, i<4 → occupied A B (2*x+i*(2*s+1))) ↔
    x ∈ starts A (2*s+1) ∧ x+s ∈ starts B (2*s+1) := by
  simp only [mem_starts]
  have e (i : ℕ) (hi : i<4) : occupied A B (2*x+i*(2*s+1)) ↔
      match i with
      | 0 => x ∈ A
      | 1 => x+s ∈ B
      | 2 => x+(2*s+1) ∈ A
      | _ => x+s+(2*s+1) ∈ B := by
    interval_cases i
    · rw [show 2*x+0*(2*s+1)=2*(x) by ring, occupied_even]
      exact Iff.rfl
    · rw [show 2*x+1*(2*s+1)=2*(x+s)+1 by ring, occupied_odd]
      exact Iff.rfl
    · rw [show 2*x+2*(2*s+1)=2*(x+(2*s+1)) by ring, occupied_even]
      exact Iff.rfl
    · rw [show 2*x+3*(2*s+1)=2*(x+s+(2*s+1))+1 by ring, occupied_odd]
      exact Iff.rfl
  constructor
  · intro H
    exact ⟨⟨(e 0 (by decide)).mp (H 0 (by decide)),(e 2 (by decide)).mp (H 2 (by decide))⟩,
      (e 1 (by decide)).mp (H 1 (by decide)),(e 3 (by decide)).mp (H 3 (by decide))⟩
  · rintro ⟨⟨a,c⟩,b,d⟩ i hi
    apply (e _ hi).mpr
    interval_cases i <;> assumption

private theorem odd_start (A B : Finset ℕ) (x s : ℕ) :
    (∀ i : ℕ, i<4 → occupied A B (2*x+1+i*(2*s+1))) ↔
    x ∈ starts B (2*s+1) ∧ x+s+1 ∈ starts A (2*s+1) := by
  simp only [mem_starts]
  have e (i : ℕ) (hi : i<4) : occupied A B (2*x+1+i*(2*s+1)) ↔
      match i with
      | 0 => x ∈ B
      | 1 => x+s+1 ∈ A
      | 2 => x+(2*s+1) ∈ B
      | _ => x+s+1+(2*s+1) ∈ A := by
    interval_cases i
    · rw [show 2*x+1+0*(2*s+1)=2*(x)+1 by ring, occupied_odd]
      exact Iff.rfl
    · rw [show 2*x+1+1*(2*s+1)=2*(x+s+1) by ring, occupied_even]
      exact Iff.rfl
    · rw [show 2*x+1+2*(2*s+1)=2*(x+(2*s+1))+1 by ring, occupied_odd]
      exact Iff.rfl
    · rw [show 2*x+1+3*(2*s+1)=2*(x+s+1+(2*s+1)) by ring, occupied_even]
      exact Iff.rfl
  constructor
  · intro H
    exact ⟨⟨(e 0 (by decide)).mp (H 0 (by decide)),(e 2 (by decide)).mp (H 2 (by decide))⟩,
      (e 1 (by decide)).mp (H 1 (by decide)),(e 3 (by decide)).mp (H 3 (by decide))⟩
  · rintro ⟨⟨a,c⟩,b,d⟩ i hi
    apply (e _ hi).mpr
    interval_cases i <;> assumption

theorem run_iff (A B : Finset ℕ) (s : ℕ) :
    run A B s ↔
      (∃ x ∈ starts A (2*s+1), x+s ∈ starts B (2*s+1)) ∨
      (∃ y ∈ starts B (2*s+1), y+s+1 ∈ starts A (2*s+1)) := by
  constructor
  · rintro ⟨t,ht⟩
    rcases (show t=2*(t/2) ∨ t=2*(t/2)+1 by omega) with h|h
    · exact Or.inl ⟨t/2, (even_start A B _ s).mp (h ▸ ht)⟩
    · exact Or.inr ⟨t/2, (odd_start A B _ s).mp (h ▸ ht)⟩
  · rintro (⟨x,h⟩ | ⟨x,h⟩)
    · exact ⟨_, (even_start A B _ s).mpr h⟩
    · exact ⟨_, (odd_start A B _ s).mpr h⟩

/-- In a row without four terms at gap h, the endpoints of its h-pairs
occupy at least three distinct positions per two pairs. -/
theorem endpoints_bound (A : Finset ℕ) (h : ℕ)
    (free : ∀ x ∈ A, x+h ∈ A → x+h+h ∈ A → x+h+h+h ∉ A) :
    3*(starts A h).card ≤ 2*(starts A h ∪ shift (starts A h) h).card := by
  let C := starts A h
  let I := C ∩ shift C h
  have dis : Disjoint I (shift I h) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_shift.mp hy'
    obtain ⟨z,hz,ez⟩ := mem_shift.mp (Finset.mem_inter.mp hx).2
    subst x
    exact free z (mem_starts.mp hz).1 (mem_starts.mp hz).2
      (mem_starts.mp (Finset.mem_inter.mp hx).1).2 (mem_starts.mp (Finset.mem_inter.mp hy).1).2
  -- Count the middle points of triples and their preceding pair starts inside C.
  let J := C.filter (fun x => x+h ∈ I)
  have image : shift J h = I := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_shift.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_shift.mp (Finset.mem_inter.mp hy).2
      exact mem_shift.mpr ⟨_,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  have disj : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact Finset.disjoint_left.mp dis (Finset.mem_filter.mp hj).2 (mem_shift.mpr ⟨x,hi,rfl⟩)
  have le := Finset.card_le_card (show I ∪ J ⊆ C from
    Finset.union_subset (fun x hx => (Finset.mem_inter.mp hx).1) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint disj] at le
  have je : J.card = I.card := by rw [← image, card_shift]
  have eq := Finset.card_union_add_card_inter C (shift C h)
  rw [card_shift] at eq
  change 3*C.card ≤ 2*(C ∪ shift C h).card
  change (C ∪ shift C h).card + I.card = _ at eq
  omega

private theorem packing (A B : Finset ℕ) (h t M : ℕ)
    (ha : A ⊆ Finset.range M) (hb : B ⊆ Finset.range M) (ht : t ≤ h)
    (free : ∀ x ∈ A, x+h ∈ A → x+h+h ∈ A → x+h+h+h ∉ A)
    (dis : Disjoint (starts A h ∪ shift (starts A h) h) (shift (starts B h) t)) :
    3*(starts A h).card + 2*(starts B h).card ≤ 2*M := by
  have sub : (starts A h ∪ shift (starts A h) h) ∪ shift (starts B h) t ⊆ Finset.range M := by
    intro z hz
    rcases Finset.mem_union.mp hz with he|hm
    · rcases Finset.mem_union.mp he with left|right
      · exact ha (mem_starts.mp left).1
      · obtain ⟨x,hx,rfl⟩ := mem_shift.mp right
        exact ha (mem_starts.mp hx).2
    · obtain ⟨y,hy,rfl⟩ := mem_shift.mp hm
      have := Finset.mem_range.mp (hb (mem_starts.mp hy).2)
      exact Finset.mem_range.mpr (by omega)
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, card_shift, Finset.card_range] at bound
  have e := endpoints_bound A h free
  omega

/-- A necessary bound for avoiding a run at this particular gap. Both rows are assumed
four-free only at h = 2s+1, so the criterion also applies without global four-freeness. -/
theorem no_run_pair_bounds (A B : Finset ℕ) (s M : ℕ)
    (ha : A ⊆ Finset.range M) (hb : B ⊆ Finset.range M)
    (fa : ∀ x ∈ A, x+(2*s+1) ∈ A → x+(2*s+1)+(2*s+1) ∈ A →
        x+(2*s+1)+(2*s+1)+(2*s+1) ∉ A)
    (fb : ∀ x ∈ B, x+(2*s+1) ∈ B → x+(2*s+1)+(2*s+1) ∈ B →
        x+(2*s+1)+(2*s+1)+(2*s+1) ∉ B)
    (avoid : ¬run A B s) :
    let a := (starts A (2*s+1)).card
    let b := (starts B (2*s+1)).card
    3*a+2*b ≤ 2*M ∧ 2*a+3*b ≤ 2*M ∧ 5*(a+b) ≤ 4*M := by
  let h := 2*s+1
  let C := starts A h
  let D := starts B h
  have bad := fun e => avoid ((run_iff A B s).mpr e)
  have da : Disjoint (C ∪ shift C h) (shift D (s+1)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hy
    obtain ⟨y,yd,rfl⟩ := mem_shift.mp hy
    rcases Finset.mem_union.mp hz with inC|inShift
    · exact bad (Or.inr ⟨y,yd,by simpa [Nat.add_assoc] using inC⟩)
    · obtain ⟨x,xc,eq⟩ := mem_shift.mp inShift
      have same : x+s=y := by dsimp [h] at eq; omega
      exact bad (Or.inl ⟨x,xc,same ▸ yd⟩)
  have db : Disjoint (D ∪ shift D h) (shift C s) := by
    apply Finset.disjoint_left.mpr
    intro z hz hx
    obtain ⟨x,xc,rfl⟩ := mem_shift.mp hx
    rcases Finset.mem_union.mp hz with inD|inShift
    · exact bad (Or.inl ⟨x,xc,inD⟩)
    · obtain ⟨y,yd,eq⟩ := mem_shift.mp inShift
      have same : y+s+1=x := by dsimp [h] at eq; omega
      exact bad (Or.inr ⟨y,yd,same ▸ xc⟩)
  have left := packing A B h (s+1) M ha hb (by dsimp [h]; omega) fa da
  have right := packing B A h s M hb ha (by dsimp [h]; omega) fb db
  change 3*C.card+2*D.card ≤ 2*M ∧ 2*C.card+3*D.card ≤ 2*M ∧ 5*(C.card+D.card) ≤ 4*M
  change 3*C.card+2*D.card ≤ 2*M at left
  change 3*D.card+2*C.card ≤ 2*M at right
  omega

#print axioms no_run_pair_bounds

/-- Interleaving puts the rows at even and odd positions in an interval of width 2M. -/
def woven (A B : Finset ℕ) := A.image (fun x => 2*x) ∪ B.image (fun y => 2*y+1)

private theorem woven_mem (A B : Finset ℕ) (t : ℕ) :
    t ∈ woven A B ↔ occupied A B t := by
  constructor
  · intro ht
    rcases Finset.mem_union.mp ht with ha|hb
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact (occupied_even A B x).mpr hx
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
      exact (occupied_odd A B x).mpr hx
  · intro ht
    by_cases h : t%2=0
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨t/2, by simpa [occupied,h] using ht, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨t/2, by simpa [occupied,h] using ht, by omega⟩)

def free4 (A : Finset ℕ) : Prop :=
  ∀ x d : ℕ, 0<d → ¬∀ i<4, x+i*d ∈ A

private theorem woven_free (A B : Finset ℕ) (fa : free4 A) (fb : free4 B)
    (avoid : ∀ s, ¬run A B s) : free4 (woven A B) := by
  intro x d hd hits
  have occ (i : ℕ) (hi : i<4) := (woven_mem A B _).mp (hits i hi)
  by_cases even : d%2=0
  · have de : d=2*(d/2) := by omega
    have move (i : ℕ) : i*d = 2*(i*(d/2)) := by
      calc i*d = i*(2*(d/2)) := congrArg (i*·) de
           _ = _ := by ring
    by_cases par : x%2=0
    · apply fa (x/2) (d/2) (by omega)
      intro i hi
      apply (occupied_even A B _).mp
      convert occ i hi using 1
      rw [move]
      omega
    · apply fb (x/2) (d/2) (by omega)
      intro i hi
      apply (occupied_odd A B _).mp
      convert occ i hi using 1
      rw [move]
      omega
  · exact avoid (d/2) ⟨x,fun i hi => by
      rw [show 2*(d/2)+1=d by omega]; exact occ i hi⟩

/-- The project extremal number at twice the width gives a second sufficient criterion. -/
theorem doubling_forces_run (A B : Finset ℕ) (M : ℕ) (ha : A ⊆ Finset.range M)
    (hb : B ⊆ Finset.range M) (fa : free4 A) (fb : free4 B)
    (mass : Erdos142.r 4 (2*M) < A.card+B.card) : ∃ s, run A B s := by
  classical
  by_contra! avoid
  let W := woven A B
  have free := woven_free A B fa fb avoid
  have width (t : ℕ) (ht : t ∈ W) : t < 2*M := by
    rcases Finset.mem_union.mp ht with left|right
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp left
      have := Finset.mem_range.mp (ha hx); omega
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp right
      have := Finset.mem_range.mp (hb hx); omega
  have card : W.card = A.card+B.card := by
    dsimp [W,woven]
    have even_inj : Function.Injective (fun x : ℕ => 2*x) := fun x y e => by dsimp at e; omega
    have odd_inj : Function.Injective (fun x : ℕ => 2*x+1) := fun x y e => by dsimp at e; omega
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ even_inj,
      Finset.card_image_of_injective _ odd_inj]
    apply Finset.disjoint_left.mpr
    intro z za zb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp za
    obtain ⟨y,_,eq⟩ := Finset.mem_image.mp zb
    omega
  have sub : shift W 1 ⊆ Finset.Icc 1 (2*M) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_shift.mp hy
    have := width x hx; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have isfree : (↑(shift W 1) : Set ℕ).IsAPOfLengthFree 4 := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨x,d,hd,hits⟩
    obtain ⟨a,_,eq⟩ := mem_shift.mp (show x ∈ shift W 1 by simpa using hits 0 (by decide))
    apply free a d hd
    intro i hi
    obtain ⟨z,hz,ez⟩ := mem_shift.mp (hits i hi)
    have : a+i*d=z := by omega
    exact this ▸ hz
  have le := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard sub isfree
  rw [card_shift,card] at le
  exact (Nat.not_le_of_gt mass) le

/-- Two maximum-size four-free rows of width five can avoid all alternating runs. -/
theorem width_five :
    let A : Finset ℕ := {0,1,2,4}
    let B : Finset ℕ := {0,2,3,4}
    A.card=4 ∧ B.card=4 ∧ free4 A ∧ free4 B ∧ (∀ s, ¬run A B s) ∧
      (∀ U ⊆ Finset.range 5, free4 U → U.card ≤ 4) := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro x d hd hs
    have a := hs 0 (by decide); have b := hs 1 (by decide)
    have c := hs 2 (by decide); have e := hs 3 (by decide)
    simp at a b c e; omega
  · intro x d hd hs
    have a := hs 0 (by decide); have b := hs 1 (by decide)
    have c := hs 2 (by decide); have e := hs 3 (by decide)
    simp at a b c e; omega
  · intro s hh
    rcases (run_iff _ _ _).mp hh with ⟨x,hx,hy⟩|⟨x,hx,hy⟩ <;>
      simp [mem_starts] at hx hy <;> omega
  · intro U hu hf
    by_contra! large
    have eq := Finset.eq_of_subset_of_card_le hu (by rw [Finset.card_range]; omega)
    subst U
    exact hf 0 1 (by decide) (by intro i hi; simp; omega)

/-- Translating a run back to the four rows gives exactly the two equations
and the distinct first two residues required by ReflectedRun in the assignment. -/
theorem lifted_run (rows : Fin 4 → Finset ℕ) (r s : ℕ) (hr : r<2)
    (hit : run (rows ⟨r,by omega⟩) (rows ⟨r+2,by omega⟩) s) :
    let occ (n : ℕ) := n/4 ∈ rows ⟨n%4,Nat.mod_lt _ (by decide)⟩
    ∃ a b c d : ℕ, a<b ∧ b<c ∧ c<d ∧ a+d=b+c ∧ d-a=3*(c-b) ∧ a%4≠b%4 ∧
      occ a ∧ occ b ∧ occ c ∧ occ d := by
  dsimp only
  obtain ⟨t,ht⟩ := hit
  have lift (z : ℕ) (hz : occupied (rows ⟨r,by omega⟩) (rows ⟨r+2,by omega⟩) z) :
      (2*z+r)/4 ∈ rows ⟨(2*z+r)%4,Nat.mod_lt _ (by decide)⟩ := by
    have half : (2*z+r)/4=z/2 := by omega
    rw [half]
    by_cases par : z%2=0
    · have e : (⟨(2*z+r)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)=⟨r,by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e]; simpa [occupied,par] using hz
    · have e : (⟨(2*z+r)%4,Nat.mod_lt _ (by decide)⟩ : Fin 4)=⟨r+2,by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e]; simpa [occupied,par] using hz
  let x (i : ℕ) := 2*(t+i*(2*s+1))+r
  refine ⟨x 0,x 1,x 2,x 3,?_,?_,?_,?_,?_,?_,lift _ (ht 0 (by decide)),
    lift _ (ht 1 (by decide)),lift _ (ht 2 (by decide)),lift _ (ht 3 (by decide))⟩ <;>
    dsimp [x] <;> omega

/-- The width-five example attains equality in the doubling test. -/
theorem width_ten_extremal : Erdos142.r 4 10 = 8 := by
  classical
  have lower : 8 ≤ Erdos142.r 4 10 := by
    obtain ⟨a,b,fa,fb,av,_⟩ := width_five
    by_contra! small
    have mass : Erdos142.r 4 (2*5) < ({0,1,2,4} : Finset ℕ).card + ({0,2,3,4} : Finset ℕ).card := by
      rw [a,b]; exact small
    obtain ⟨s,h⟩ := doubling_forces_run _ _ 5 (by decide) (by decide) fa fb mass
    exact av s h
  have five : Erdos142.r 4 5 ≤ 4 := by
    apply csSup_le'
    rintro _ ⟨V,sub,free,rfl⟩
    by_contra! large
    have full := Finset.eq_of_subset_of_card_le sub (by rw [Nat.card_Icc]; omega)
    subst V
    let T : Finset ℕ := Finset.Icc 1 4
    have ap : (T : Set ℕ).IsAPOfLength 4 := by
      refine ⟨1,1,?_,?_⟩
      · simp [T]
      · ext x
        change x ∈ T ↔ ∃ j : ℕ, ∃ _ : (j : ℕ∞) < 4, 1+j • (1:ℕ)=x
        simp only [T,Finset.mem_Icc, nsmul_eq_mul,mul_one]
        constructor
        · rintro ⟨lo,hi⟩
          exact ⟨x-1, by exact_mod_cast (by omega : x-1<4), by change 1+(x-1)=x; omega⟩
        · rintro ⟨j,hj,eq⟩
          change 1+j=x at eq
          have bound : j<4 := by exact_mod_cast hj
          omega
    have bad := free (↑T) (show (T:Set ℕ) ⊆ ↑(Finset.Icc 1 5 : Finset ℕ) by
      intro x hx; exact Finset.Icc_subset_Icc_right (by decide : 4 ≤ 5) hx) ap
    norm_num at bad
  have upper := OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_add_le 4 5 5
  change Erdos142.r 4 10 ≤ Erdos142.r 4 5 + Erdos142.r 4 5 at upper
  omega

#print axioms width_ten_extremal

#print axioms lifted_run

#print axioms doubling_forces_run
#print axioms width_five

#print axioms run_iff
#print axioms endpoints_bound
end OppositeRows
