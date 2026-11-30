import OddDegreeCounts
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4

/-!
# Dyadic slopes under dual maps of arbitrary nonzero degree

This uses the first-layer finiteness hypothesis of the merged weak BSD R1.H3.R4 reduction.
Its quotient and torsion growth theorems are due to Cameron-Lyons and are included in R4 by rautej1.
-/

namespace CoprimeDegree

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The index lost on the quotient by m is bounded by the index of tB in B. -/
theorem quotient_bound (f : A →+ B) (g : B →+ A) {t u m : ℕ} (cop : u.Coprime m)
    (fg : ∀ y, f (g y) = (u*t) • y) [Finite (Mod A m)] [Finite (Mod B t)] :
    Nat.card (Mod B m) ≤ Nat.card (Mod A m) * Nat.card (Mod B t) := by
  classical
  let rep : Mod B t → B := Function.surjInv (QuotientAddGroup.mk'_surjective (mult B t))
  have section_rep := Function.surjInv_eq (QuotientAddGroup.mk'_surjective (mult B t))
  let qm := QuotientAddGroup.mk' (mult B m)
  let qt := QuotientAddGroup.mk' (mult B t)
  let phi : Mod A m × Mod B t → Mod B m := fun z => onMod f m z.1 + qm (rep z.2)
  have hit : Function.Surjective phi := by
    intro y
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (mult B m) y
    have same : qt b = qt (rep (qt b)) := (section_rep (qt b)).symm
    obtain ⟨c, hc⟩ := QuotientAddGroup.eq_iff_sub_mem.mp same
    change t • c = b - rep (qt b) at hc
    refine ⟨(u.gcdA m • onMod g m (qm c), qt b), ?_⟩
    change onMod f m (u.gcdA m • onMod g m (qm c)) + qm (rep (qt b)) = qm b
    rw [map_zsmul, composite g f fg, mul_smul, unscale cop (killed m (t • qm c)),
      ← qm.map_nsmul, hc, map_sub, sub_add_cancel]
  simpa only [Nat.card_prod] using Nat.card_le_card_of_surjective phi hit

private abbrev ann (A : Type*) [AddCommGroup A] (m : ℕ) := (nsmulAddMonoidHom m : A →+ A).ker

/-- The kernel lost on m-torsion injects into the fixed t-torsion subgroup. -/
theorem tors_bound (f : A →+ B) (g : B →+ A) {t u m : ℕ} (cop : u.Coprime m)
    (gf : ∀ x, g (f x) = (u*t) • x) [Finite (Tors B m)] [Finite (Tors A t)] :
    Nat.card (Tors A m) ≤ Nat.card (Tors B m) * Nat.card (Tors A t) := by
  let h : ann A m →+ ann B m := (f.comp (ann A m).subtype).codRestrict _ (fun x => by
    change m • f x.val = 0
    rw [← f.map_nsmul, show m • x.val = 0 from x.property, map_zero])
  have small (x : h.ker) : t • x.val.val = 0 := by
    have hz : f x.val.val = 0 := congrArg Subtype.val (show h x.val = 0 from x.property)
    have hg := gf x.val.val
    rw [hz, map_zero, mul_smul] at hg
    have hm : m • (t • x.val.val) = 0 := by
      rw [smul_comm, show m • x.val.val = 0 from x.val.property, smul_zero]
    rw [← unscale cop hm, ← hg, smul_zero]
  have ker_le : Nat.card h.ker ≤ Nat.card (Tors A t) :=
    Nat.card_le_card_of_injective (fun x : h.ker => (⟨x.val.val, small x⟩ : Tors A t))
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun w : Tors A t => w.val) e)))
  have rng_le : Nat.card h.range ≤ Nat.card (Tors B m) :=
    Nat.card_le_card_of_injective (fun x : h.range => (x.val : Tors B m)) Subtype.val_injective
  calc
    Nat.card (Tors A m) = Nat.card ((ann A m) ⧸ h.ker) * Nat.card h.ker :=
      h.ker.card_eq_card_quotient_mul_card_addSubgroup
    _ = Nat.card h.range * Nat.card h.ker := by rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange h).toEquiv]
    _ ≤ _ := Nat.mul_le_mul rng_le ker_le

end CoprimeDegree


open CategoryTheory ShaTransfer Filter Topology

namespace CoprimeDegree

variable {E E' : WeierstrassCurve.Affine ℚ}

private theorem both_pos {x y : ℕ} (h : 0 < x*y) : 0 < x ∧ 0 < y :=
  ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩

/-- The source's level-v count bounds the loss at every level n for degree u * 2^v. -/
theorem curveCount_le (u v : ℕ) (odd : u.Coprime 2)
    (f : E.Point →+ E'.Point) (g : E'.Point →+ E.Point)
    (gf : ∀ x, g (f x) = (u*2^v) • x)
    (F : E.galoisRepresentation ⟶ E'.galoisRepresentation)
    (G : E'.galoisRepresentation ⟶ E.galoisRepresentation)
    (GF : ∀ x, G.hom (F.hom x) = (u*2^v) • x)
    (n : ℕ) (src : 0 < curveCount E v) (dst : 0 < curveCount E' n) :
    curveCount E n ≤ curveCount E v * curveCount E' n := by
  obtain ⟨qA, tA⟩ := both_pos src
  obtain ⟨qB, tB⟩ := both_pos dst
  let _ : Finite (Mod E.Point (2^v)) := Nat.finite_of_card_ne_zero qA.ne'
  let _ : Finite (Mod E'.Point (2^n)) := Nat.finite_of_card_ne_zero qB.ne'
  let _ : Finite (Tors E.tateShafarevich (2^v)) := Nat.finite_of_card_ne_zero tA.ne'
  let _ : Finite (Tors E'.tateShafarevich (2^n)) := Nat.finite_of_card_ne_zero tB.ne'
  have hq := quotient_bound g f (odd.pow_right n) gf
  have ht := tors_bound (shaMap F) (shaMap G) (odd.pow_right n) (shaMap_degree F G _ GF)
  exact (Nat.mul_le_mul hq ht).trans_eq (by dsimp only [curveCount, Mod, mult, Tors]; ac_rfl)

/-- Fixed multiplicative bounds preserve the logarithmic slope on any cofinal subsequence. -/
theorem slope_transfer {X Y : ℕ → ℕ} {C D : ℕ} (posX : ∀ n, 0 < X n)
    (posY : ∀ n, 0 < Y n) (upper : ∀ n, X n ≤ C * Y n) (lower : ∀ n, Y n ≤ D * X n)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {a : ℝ}
    (hy : Tendsto (fun i => Real.log (Y (s i)) / s i) atTop (𝓝 a)) :
    Tendsto (fun i => Real.log (X (s i)) / s i) atTop (𝓝 a) := by
  have log_le {x y k : ℕ} (hx : 0 < x) (h : x ≤ k*y) :
      Real.log x ≤ Real.log k + Real.log y := by
    obtain ⟨hk, hy'⟩ := both_pos (lt_of_lt_of_le hx h)
    have le := Real.log_le_log (show (0 : ℝ) < x by exact_mod_cast hx)
      (show (x : ℝ) ≤ (k*y : ℕ) by exact_mod_cast h)
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at le
    exact le
  have hC := (tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).comp hs
  have hD := (tendsto_const_div_atTop_nhds_zero_nat (Real.log D)).comp hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hy.sub hD) (by simpa using hC.add hy)
  · intro i
    have h := div_le_div_of_nonneg_right (log_le (posY (s i)) (lower (s i))) (Nat.cast_nonneg (s i) : (0 : ℝ) ≤ _)
    rw [add_div] at h
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using h)
  · intro i
    have h := div_le_div_of_nonneg_right (log_le (posX (s i)) (upper (s i))) (Nat.cast_nonneg (s i) : (0 : ℝ) ≤ _)
    rwa [add_div] at h

end CoprimeDegree


open CategoryTheory Filter Topology OMA.BSDLayerArithmetic
namespace CoprimeDegree

private theorem finite_mod_dvd {A : Type*} [AddCommGroup A] (m r : ℕ)
    [Finite (Mod A (m*r))] : Finite (Mod A m) := by
  let f : Mod A (m*r) →+ Mod A m := QuotientAddGroup.map _ _ (AddMonoidHom.id A)
    (by rintro _ ⟨a, rfl⟩; exact ⟨r • a, (mul_smul m r a).symm⟩)
  apply Finite.of_surjective f
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (mult A m) x
  exact ⟨QuotientAddGroup.mk' _ a, rfl⟩

private theorem finite_tors_dvd {A : Type*} [AddCommGroup A] (m r : ℕ)
    [Finite (Tors A (m*r))] : Finite (Tors A m) := by
  apply Finite.of_injective (fun x : Tors A m =>
    (⟨x.val, by rw [mul_comm m r, mul_smul, x.property, smul_zero]⟩ : Tors A (m*r)))
  exact fun x y h => Subtype.ext (congrArg (fun z : Tors A (m*r) => z.val) h)

theorem all_counts_pos (E : WeierstrassCurve.Affine ℚ)
    (h : Finite (Mod E.Point 2) ∧ Finite (Tors E.tateShafarevich 2)) (n : ℕ) :
    0 < curveCount E n := by
  obtain ⟨_, N, hQ⟩ := quotient_two_pow_growth h.1
  obtain ⟨_, M, hT⟩ := torsion_two_pow_growth h.2
  have qpos := (hQ (n+N) (by omega)).1
  have tpos := (hT (n+M) (by omega)).1
  rw [pow_add] at qpos tpos
  let _ : Finite (Mod E.Point (2^n * 2^N)) := Nat.finite_of_card_ne_zero qpos
  let _ : Finite (Tors E.tateShafarevich (2^n * 2^M)) := Nat.finite_of_card_ne_zero tpos
  let _ := finite_mod_dvd (A := E.Point) (2^n) (2^N)
  let _ := finite_tors_dvd (A := E.tateShafarevich) (2^n) (2^M)
  let _ : Nonempty (Tors E.tateShafarevich (2^n)) := ⟨⟨0, smul_zero _⟩⟩
  exact Nat.mul_pos (Nat.card_pos (α := Mod E.Point (2^n)))
    (Nat.card_pos (α := Tors E.tateShafarevich (2^n)))

/-- The same cofinal sequence carries the same arithmetic limit on both curves. -/
theorem curve_slope_iff {E E' : WeierstrassCurve.Affine ℚ}
    (hE : Finite (Mod E.Point 2) ∧ Finite (Tors E.tateShafarevich 2))
    (hE' : Finite (Mod E'.Point 2) ∧ Finite (Tors E'.tateShafarevich 2))
    (u v : ℕ) (odd : u.Coprime 2)
    (f : E.Point →+ E'.Point) (g : E'.Point →+ E.Point)
    (gf : ∀ x, g (f x) = (u*2^v) • x) (fg : ∀ y, f (g y) = (u*2^v) • y)
    (F : E.galoisRepresentation ⟶ E'.galoisRepresentation)
    (G : E'.galoisRepresentation ⟶ E.galoisRepresentation)
    (GF : ∀ x, G.hom (F.hom x) = (u*2^v) • x) (FG : ∀ y, F.hom (G.hom y) = (u*2^v) • y)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) (a : ℝ) :
    Tendsto (fun i => Real.log (curveCount E (s i)) / s i) atTop (𝓝 a) ↔
    Tendsto (fun i => Real.log (curveCount E' (s i)) / s i) atTop (𝓝 a) := by
  have x := all_counts_pos E hE
  have y := all_counts_pos E' hE'
  have xy := fun n => curveCount_le u v odd f g gf F G GF n (x v) (y n)
  have yx := fun n => curveCount_le u v odd g f fg G F FG n (y v) (x n)
  exact ⟨slope_transfer y x yx xy hs, slope_transfer x y xy yx hs⟩

end CoprimeDegree

#print axioms CoprimeDegree.curveCount_le
#print axioms CoprimeDegree.curve_slope_iff
