import Mathlib

/-!
# The index, cusps and elliptic cosets of Γ₀(96)

The 192 determinant-one matrices below represent right cosets. At the identity
the representative is unique. Right multiplication by S and T permutes their
indices, so generation of SL₂(ℤ) transports uniqueness to every coset.
The lower rows test equality by their determinant modulo 96.

The finite tables store one byte per entry, with index zero in the low byte.
The integer offsets recover signed entries. The kernel checks the determinants,
both generator permutations and both directions of the translation-cycle labels.

Each translation cycle maps to a cusp. Conversely, two cusp representatives
in the same Γ₀(96) orbit differ, after a left multiplication in Γ₀(96), by an
integral matrix fixing infinity. Such a matrix is ±Tⁿ and preserves the cycle.
-/

namespace Level96.Cosets
open Matrix Matrix.SpecialLinearGroup ModularGroup CongruenceSubgroup
open scoped MatrixGroups
/-! Representatives of the right cosets, indexed consecutively along translation cycles.
Each determinant, transition and inequivalence below is checked by the kernel. -/
def a (i : Fin 192) : ℤ :=
  (((0xc0c1816120c0c0608060a0c100e0a0e0c080c0c0a0a0a0a0c0c0c0a0a0a0a0a0a0c0c0c0c0c0c0c0c0c0a0a09090909120c040d0d0d0d0c0c0a0a0a0a0a0a07070a0f0f0c0c0c0c0c0c0c0c080c0e0c0c0c06100a0a0a080c0e0c0c0c0c0c0b0b0b0b0b0b0b0b0b0b0b0b0e0e0e0b0c0c0c0c0c05050b06090909090d0d0b130a0a09090909090c0c08080811160b00050e0e0e0a0a0d0d0d0d0d0c0c030b09090d0d0d0d100b11110a0a0a0a0a0b0808080b0b0b0b0b0b0b0b0b0b0b0b0b0c >>> (8*i.val)) % 256):ℤ) - 11
def b (i : Fin 192) : ℤ :=
  (((0xb0b0102070b0b100e0e0c0b090a0c0d0b0d0c0b0b0c0d0e0e0d0c0c0d0e090a0b0b0a090e0d0c0b0a090c0d090b0d0f0401040f0d0b090d0c090a0b0c0d0e0b0f110f0b0e0d0c0b0a0908070e050a0d0c0b12120b0c0d0a120e100f0e0d0c0b0b0b0b0b0b0b0b0b0b0b0b0e0b080b0e0d0c0b0a0b110b06090b0d0f0b090b130b0c07090b0d0f0c0b0a0d0e07000b00070e0d0a0b0c0f0d0b09070c0b130b090b0f0d0b09060b110b0a0b0c0d0e0b080b0e0b0b0b0b0b0b0b0b0b0b0b0b0b0c >>> (8*i.val)) % 256):ℤ) - 12
def c (i : Fin 192) : ℤ :=
  (((0x3020202018181010100c0c0c0c08080808080806060606060606060404040404040404040404040303030909090909090f030f090909090909030303030303090903090903030302020202020a020e0a0a0a0e0e0a0a0a0e020a02020202020101010101010101010101010707070105050505050d0d010b070707070d0d01110b0b050505050507070b0b0d11170117110d0b0b070705050505050b0b11010d0d070707070b010d0d0505050505010707070101010101010101010101010100 >>> (8*i.val)) % 256):ℤ) - 0
def d (i : Fin 192) : ℤ :=
  (((0x11115131f192123252b2f25292b2f33292d312b352f29233d37312f2b273b37332d29253935312e2b282f263d342b221f10413e352c233a313835322f2c29322920372e3734312f2d2b29272923273b31271f41392f25393d3739373533312f2e2d2c2b2a292827262524352e27203b36312c273225183d3a332c252a1d103f3a2f3c37322d28312a372c27221700493e393429362f38332e29243126215043363b342d2623483b2e39342f2a254039322b3c3b3a3938373635343332313031 >>> (8*i.val)) % 256):ℤ) - 48
def inversion (i : Fin 192) : Fin 192 :=
  ⟨((0x31218e4119497e11513d0d25552909963986594f13072b1f43375b0515923545827a1d2d8a4d5d6228b00a6b34a2166840bd22714c9b2e6e58ae3a77049f467410b952651c9e5e03843b0f80474b8c2357882f33940b3f90171b7c5327985f026179994ea538ad876f24b326647db712ac5c9a8b7248ba4a7381a036a720bc8f690cb60e7685af5aa644a1936c30bf326d899c1ea908b2976354b456708dbe42a82c9d7b6618bb1a6791a306ab50b87f753cb53e6a95b12aaa14a48378600001 >>> (8*i.val)) % 256) % 192, Nat.mod_lt _ (by decide)⟩
def translation (i : Fin 192) : Fin 192 :=
  ⟨((0xbfbcbebdbbbab7b9b8b5b6b3b4b0b2b1adafaea5acabaaa9a8a7a69fa4a3a2a1a0999e9d9c9b9a799897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a617877767574737271706f6e6d6c6b6a696867666564636201605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060504030200 >>> (8*i.val)) % 256) % 192, Nat.mod_lt _ (by decide)⟩
def back (i : Fin 192) : Fin 192 :=
  ⟨((0xbfbdbcbebbbab8b7b9b5b6b3b4b1b0b2aeadafabaaa9a8a7a6a5aca3a2a1a09fa49d9c9b9a999e97969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a799877767574737271706f6e6d6c6b6a696867666564636261785f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040302016000 >>> (8*i.val)) % 256) % 192, Nat.mod_lt _ (by decide)⟩
def cycle (i : Fin 192) : Fin 16 :=
  ⟨((0xf0e0e0e0d0c0b0b0b0a0a09090808080707070606060606060606050505050505040404040404030303030303030303030303030303030303030303030303030303030303030302020202020202020202020202020202020202020202020201010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010100 >>> (8*i.val)) % 256) % 16, Nat.mod_lt _ (by decide)⟩
def first (i : Fin 16) : Fin 192 :=
  ⟨((0xbfbcbbbab7b5b3b0ada59f9979610100 >>> (8*i.val)) % 256) % 192, Nat.mod_lt _ (by decide)⟩
def position (i : Fin 192) : Nat :=
  ((0x2010000000201000100010002010002010007060504030201000504030201000504030201001f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040302010017161514131211100f0e0d0c0b0a090807060504030201005f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040302010000 >>> (8*i.val)) % 256)


theorem det_one : ∀ i, a i*d i-b i*c i=1 := by decide +kernel

theorem inversion_step : ∀ i, (c (inversion i)*(-c i)-d (inversion i)*d i) % 96 = 0 := by decide +kernel

theorem translation_step : ∀ i, (c (translation i)*(c i+d i)-d (translation i)*c i) % 96=0 := by decide +kernel

theorem inverse_steps : (∀ i, inversion (inversion i) = i) ∧
    (∀ i, translation (back i) = i) := by decide +kernel

theorem fixed_points : (∀ i, inversion i ≠ i) ∧ (∀ i, translation (inversion i) ≠ i) := by decide +kernel

theorem cycle_step : (∀ i, cycle (translation i) = cycle i) ∧ (∀ j, cycle (first j) = j) := by decide +kernel

theorem position_step : ∀ i, (position i = 0 → first (cycle i) = i) ∧
    (0 < position i → position (back i) < position i) := by decide +kernel

theorem back_translation : ∀ i, back (translation i) = i := by decide +kernel

theorem identity_class : ∀ i, (-c i) % 96 = 0 → i = 0 := by decide +kernel

end Level96.Cosets

namespace Level96.Cosets
open Matrix Matrix.SpecialLinearGroup ModularGroup CongruenceSubgroup
open scoped MatrixGroups

abbrev Space := Quotient (QuotientGroup.rightRel (Gamma0 96))
def point (A : SL(2,ℤ)) : Space := Quotient.mk _ A
def rep (i : Fin 192) : SL(2,ℤ) :=
  ⟨!![a i,b i;c i,d i],by rw [Matrix.det_fin_two_of]; exact det_one i⟩
def cell (i : Fin 192) := point (rep i)

lemma entry (M G : SL(2,ℤ)) (i j : Fin 2) : (M*G) i j = M i 0*G 0 j + M i 1*G 1 j := by
  change (M.val * G.val) i j = _
  rw [Matrix.mul_apply,Fin.sum_univ_two]

lemma point_eq (A B : SL(2,ℤ)) : point A = point B ↔ (B 1 0*A 1 1-B 1 1*A 1 0)%96=0 := by
  rw [point,point,Quotient.eq,QuotientGroup.rightRel_apply,Gamma0_mem,entry,SL2_inv_expl]
  change (((B 1 0 * A 1 1 + B 1 1 * (-A 1 0) : ℤ) : ZMod 96) = 0) ↔ _
  rw [mul_neg,←sub_eq_add_neg,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.dvd_iff_emod_eq_zero

def move (G : SL(2,ℤ)) : Space → Space :=
  Quotient.map (· * G) (by
    intro A B h
    change QuotientGroup.rightRel (Gamma0 96) A B at h
    change QuotientGroup.rightRel (Gamma0 96) (A*G) (B*G)
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa only [_root_.mul_inv_rev,mul_assoc,mul_inv_cancel_left] using h)
lemma move_point (G A : SL(2,ℤ)) : move G (point A) = point (A*G) := rfl

lemma cell_S (i : Fin 192) : move S (cell i) = cell (inversion i) := by
  apply (point_eq _ _).2
  rw [entry,entry]
  change (c (inversion i)*(c i*(-1)+d i*0)-d (inversion i)*(c i*0+d i*1))%96=0
  simpa only [mul_neg_one,mul_zero,mul_one,add_zero,zero_add] using inversion_step i

lemma cell_T (i : Fin 192) : move T (cell i) = cell (translation i) := by
  apply (point_eq _ _).2
  rw [entry,entry]
  change (c (translation i)*(c i*1+d i*1)-d (translation i)*(c i*1+d i*0))%96=0
  simpa only [mul_zero,mul_one,add_zero] using translation_step i

private lemma cancel_move (G : SL(2,ℤ)) (x : Space) : move G⁻¹ (move G x) = x := by
  induction x using Quotient.inductionOn with
  | _ A => change point ((A*G)*G⁻¹) = point A; rw [mul_inv_cancel_right]

private def permS : Equiv.Perm (Fin 192) := ⟨inversion,inversion,inverse_steps.1,inverse_steps.1⟩
private def permT : Equiv.Perm (Fin 192) := ⟨translation,back,back_translation,inverse_steps.2⟩

private lemma transfer (G : SL(2,ℤ)) (p : Equiv.Perm (Fin 192))
    (step : ∀ i, move G (cell i) = cell (p i)) (x : Space) :
    (∃! i, cell i = x) → ∃! i, cell i = move G x := by
  rintro ⟨i,hi,unique⟩
  refine ⟨p i,(step i).symm.trans (congrArg (move G) hi),?_⟩
  intro j hj
  have eq : move G (cell (p.symm j)) = move G x := by rw [step,p.apply_symm_apply,hj]
  have e := unique (p.symm j) (by simpa only [cancel_move] using congrArg (move G⁻¹) eq)
  simpa only [p.apply_symm_apply] using congrArg p e

theorem single_cell (A : SL(2,ℤ)) : ∃! i, cell i = point A := by
  have perms (G : SL(2,ℤ)) (hg : G ∈ ({S,T} : Set (SL(2,ℤ)))) :
      ∃ p : Equiv.Perm (Fin 192), ∀ i, move G (cell i) = cell (p i) := by
    rcases hg with rfl | h
    · exact ⟨permS,cell_S⟩
    · have : G = T := h
      subst G
      exact ⟨permT,cell_T⟩
  have ha : A ∈ Subgroup.closure ({S,T} : Set (SL(2,ℤ))) := by rw [SpecialLinearGroup.SL2Z_generators]; trivial
  apply Subgroup.closure_induction_right (p:=fun A _ => ∃! i, cell i = point A) _ _ _ ha
  · refine ⟨0,(point_eq _ _).2 (by decide +kernel),?_⟩
    intro i hi
    have e := (point_eq _ _).1 hi
    change (0 * d i - 1 * c i) % 96 = 0 at e
    exact identity_class i (by simpa only [zero_mul,one_mul,zero_sub] using e)
  · intro M _ G hg old
    obtain ⟨p,hp⟩ := perms G hg
    exact transfer G p hp _ old
  · intro M _ G hg old
    obtain ⟨p,hp⟩ := perms G hg
    apply transfer G⁻¹ p.symm _ _ old
    intro i
    have h := congrArg (move G⁻¹) (hp (p.symm i))
    simpa only [cancel_move,p.apply_symm_apply] using h.symm

theorem unique_cell (x : Space) : ∃! i, cell i = x := by
  induction x using Quotient.inductionOn with
  | _ A => exact single_cell A

theorem cell_injective : Function.Injective cell := by
  intro i j h
  exact (unique_cell (cell j)).unique h rfl

theorem cell_surjective : Function.Surjective cell := fun x => (unique_cell x).exists

noncomputable def cells : Fin 192 ≃ Space := Equiv.ofBijective cell ⟨cell_injective,cell_surjective⟩

theorem gamma0_index : (Gamma0 96).index = 192 := by
  rw [Subgroup.index_eq_card,← Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel (Gamma0 96)),← Nat.card_congr cells]
  simp

end Level96.Cosets

namespace Level96.Cosets
open Matrix Matrix.SpecialLinearGroup ModularGroup CongruenceSubgroup OnePoint
open scoped MatrixGroups
noncomputable section

abbrev group96 : Subgroup (GL (Fin 2) ℝ) := Gamma0 96
def label (x : Space) : Fin 16 := cycle (cells.symm x)

lemma label_cell (i : Fin 192) : label (cell i) = cycle i := by
  change cycle (cells.symm (cells i)) = _
  rw [cells.symm_apply_apply]

lemma label_T (A : SL(2,ℤ)) : label (point (A*T)) = label (point A) := by
  obtain ⟨i,h⟩ := cell_surjective (point A)
  rw [←move_point,←h,cell_T,label_cell,label_cell,cycle_step.1]

lemma label_T_pow (A : SL(2,ℤ)) (n : ℤ) : label (point (A*T^n)) = label (point A) := by
  apply zpow_induction_right (P:=fun g => label (point (A*g)) = label (point A))
  · rw [mul_one]
  · intro g hg
    rw [←mul_assoc,label_T,hg]
  · intro g hg
    have h := label_T ((A*g)*T⁻¹)
    rw [inv_mul_cancel_right] at h
    rw [←mul_assoc,←h,hg]

lemma point_neg (A : SL(2,ℤ)) : point (-A) = point A := by
  apply (point_eq _ _).2
  change (A 1 0*(-A 1 1)-A 1 1*(-A 1 0))%96=0
  ring_nf
  decide

lemma upper_label (A g : SL(2,ℤ)) (hc : g 1 0 = 0) : label (point (A*g)) = label (point A) := by
  have had := g.det_coe
  replace had : g 0 0 * g 1 1 = 1 := by rw [det_fin_two,hc] at had; lia
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with (⟨ha, hd⟩ | ⟨ha, hd⟩)
  · have eq : g = T ^ g 0 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ha,hc,hd,coe_T_zpow,show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    rw [eq,label_T_pow]
  · have eq : g = -(T ^ (-(g 0 1))) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ha,hc,hd,coe_T_zpow,show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    rw [eq,mul_neg,point_neg,label_T_pow]

def vertex (A : SL(2,ℤ)) : cuspsSubMulAction group96 :=
  ⟨mapGL ℝ A • (∞ : OnePoint ℝ),(Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).2 (isCusp_SL2Z_iff'.2 ⟨A,rfl⟩)⟩
def cusp (A : SL(2,ℤ)) : CuspOrbits group96 := Quotient.mk _ (vertex A)

lemma cusp_left (A B : SL(2,ℤ)) (eq : point A = point B) : cusp A = cusp B := by
  have h := QuotientGroup.rightRel_apply.mp (Quotient.exact eq)
  apply Quotient.sound
  refine ⟨⟨mapGL ℝ (A*B⁻¹),⟨_,(by simpa using (Gamma0 96).inv_mem h),rfl⟩⟩,Subtype.ext ?_⟩
  change mapGL ℝ (A*B⁻¹) • (mapGL ℝ B • (∞ : OnePoint ℝ)) = mapGL ℝ A • (∞ : OnePoint ℝ)
  rw [map_mul,map_inv,mul_smul,inv_smul_smul]

lemma cusp_T (A : SL(2,ℤ)) : cusp (A*T) = cusp A := by
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change mapGL ℝ (A*T) • (∞ : OnePoint ℝ) = mapGL ℝ A • (∞ : OnePoint ℝ)
  rw [map_mul,mul_smul,show mapGL ℝ T • (∞ : OnePoint ℝ) = ∞ from smul_infty_eq_self_iff.mpr (by change ((0:ℤ):ℝ) = 0; exact Int.cast_zero)]

lemma label_of_cusp_eq (A B : SL(2,ℤ)) (h : cusp A = cusp B) : label (point A) = label (point B) := by
  obtain ⟨⟨_,⟨g,hg,rfl⟩⟩,eq⟩ := Quotient.exact h
  have e := congrArg Subtype.val eq
  change mapGL ℝ g • (mapGL ℝ B • (∞ : OnePoint ℝ)) = mapGL ℝ A • (∞ : OnePoint ℝ) at e
  have ei : mapGL ℝ (A⁻¹*(g*B)) • (∞ : OnePoint ℝ) = ∞ := by rw [map_mul,map_inv,map_mul,mul_smul,mul_smul,e,inv_smul_smul]
  have hz : (A⁻¹*(g*B)) 1 0 = 0 := by
    have z := smul_infty_eq_self_iff.mp ei
    change (((A⁻¹*(g*B)) 1 0 : ℤ) : ℝ) = 0 at z
    exact_mod_cast z
  have ex := upper_label A _ hz
  rw [mul_inv_cancel_left] at ex
  have cp : point B = point (g*B) := by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simpa using hg
  exact ex.symm.trans (congrArg label cp.symm)

lemma cycle_cusp (i : Fin 192) : cusp (rep i) = cusp (rep (first (cycle i))) := by
  induction i using (measure position).wf.induction with
  | h i ih =>
    by_cases z : position i = 0
    · rw [(position_step i).1 z]
    · have p := ih (back i) ((position_step i).2 (Nat.pos_of_ne_zero z))
      have eq := inverse_steps.2 i
      have cc := cycle_step.1 (back i)
      rw [eq] at cc
      rw [←cc] at p
      have h := cusp_left _ _ (cell_T (back i))
      rw [cusp_T,eq] at h
      exact h.symm.trans p

def cuspRep (j : Fin 16) := cusp (rep (first j))

theorem cuspRep_injective : Function.Injective cuspRep := by
  intro i j h
  have e := label_of_cusp_eq _ _ h
  change label (cell (first i)) = label (cell (first j)) at e
  simpa only [label_cell,cycle_step.2] using e

theorem cuspRep_surjective : Function.Surjective cuspRep := by
  rintro ⟨c,(hc : IsCusp c _)⟩
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z,isCusp_SL2Z_iff'] at hc
  obtain ⟨A,rfl⟩ := hc
  obtain ⟨i,hi⟩ := cell_surjective (point A)
  exact ⟨cycle i,(cycle_cusp i).symm.trans (cusp_left _ _ hi)⟩

theorem cusp_count : Nat.card (CuspOrbits group96) = 16 := by
  rw [←Nat.card_congr (Equiv.ofBijective cuspRep ⟨cuspRep_injective,cuspRep_surjective⟩)]
  simp

theorem elliptic_cosets (x : Space) : move S x ≠ x ∧ move T (move S x) ≠ x := by
  obtain ⟨i,rfl⟩ := cell_surjective x
  rw [cell_S,cell_T]
  exact ⟨fun h => fixed_points.1 i (cell_injective h), fun h => fixed_points.2 i (cell_injective h)⟩
end
end Level96.Cosets
