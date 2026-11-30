import ShaPointTransfer

/-! Counts of torsion and quotients by multiples are invariant under a pair of maps
whose composites act by multiplication by a degree coprime to the level. -/

namespace CoprimeDegree

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private theorem unscale {d m : ℕ} (cop : d.Coprime m) {x : A} (hx : m • x = 0) :
    d.gcdA m • (d • x) = x := by
  have one := Nat.gcd_eq_gcd_ab d m
  rw [cop.gcd_eq_one] at one
  have he := congrArg (fun k : ℤ => k • x) one
  simp only [Nat.cast_one, one_smul, add_smul, mul_comm (d : ℤ) _, mul_comm (m : ℤ) _,
    mul_smul, natCast_zsmul, hx, smul_zero, add_zero] at he
  exact he.symm

abbrev Tors (A : Type*) [AddCommGroup A] (m : ℕ) := {x : A // m • x = 0}

theorem tors_card (f : A →+ B) (g : B →+ A) {d m : ℕ} (cop : d.Coprime m)
    (gf : ∀ x, g (f x) = d • x) (fg : ∀ y, f (g y) = d • y) :
    Nat.card (Tors A m) = Nat.card (Tors B m) := by
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨f x.val, by rw [← f.map_nsmul, x.property, map_zero]⟩
    invFun := fun y => ⟨d.gcdA m • g y.val, by
      rw [smul_comm, ← g.map_nsmul, y.property, map_zero, smul_zero]⟩
    left_inv := fun x => by
      apply Subtype.ext
      change d.gcdA m • g (f x.val) = x.val
      rw [gf, unscale cop x.property]
    right_inv := fun y => by
      apply Subtype.ext
      change f (d.gcdA m • g y.val) = y.val
      rw [map_zsmul, fg, unscale cop y.property] }

abbrev mult (A : Type*) [AddCommGroup A] (m : ℕ) := (nsmulAddMonoidHom m : A →+ A).range
abbrev Mod (A : Type*) [AddCommGroup A] (m : ℕ) := A ⧸ mult A m

private def onMod (f : A →+ B) (m : ℕ) : Mod A m →+ Mod B m :=
  QuotientAddGroup.map _ _ f (by rintro _ ⟨x, rfl⟩; exact ⟨f x, (f.map_nsmul m x).symm⟩)

private theorem killed (m : ℕ) (x : Mod A m) : m • x = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (mult A m) x
  rw [← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨x, rfl⟩

private theorem composite (f : A →+ B) (g : B →+ A) {d : ℕ} (gf : ∀ x, g (f x) = d • x)
    (m : ℕ) (x : Mod A m) : onMod g m (onMod f m x) = d • x := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (mult A m) x
  rw [← map_nsmul]
  exact congrArg (QuotientAddGroup.mk' (mult A m)) (gf x)

theorem quotient_card (f : A →+ B) (g : B →+ A) {d m : ℕ} (cop : d.Coprime m)
    (gf : ∀ x, g (f x) = d • x) (fg : ∀ y, f (g y) = d • y) :
    Nat.card (Mod A m) = Nat.card (Mod B m) := by
  apply Nat.card_congr
  exact {
    toFun := onMod f m
    invFun := fun y => d.gcdA m • onMod g m y
    left_inv := fun x => by
      change d.gcdA m • onMod g m (onMod f m x) = x
      rw [composite f g gf, unscale cop (killed m x)]
    right_inv := fun y => by
      change onMod f m (d.gcdA m • onMod g m y) = y
      rw [map_zsmul, composite g f fg, unscale cop (killed m y)] }

end CoprimeDegree


open CategoryTheory ShaTransfer

namespace CoprimeDegree

variable {E E' : WeierstrassCurve.Affine ℚ}

/-- The arithmetic count in weak BSD R1.H3.R4.H2. -/
noncomputable def curveCount (W : WeierstrassCurve.Affine ℚ) (n : ℕ) :=
  Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
    Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}

/-- An odd degree acts invertibly at every dyadic level. The hypotheses are degree
identities on rational and geometric points in both directions. -/
theorem curveCount_eq (d : ℕ) (odd : Nat.Coprime d 2)
    (f : E.Point →+ E'.Point) (g : E'.Point →+ E.Point)
    (gf : ∀ x, g (f x) = d • x) (fg : ∀ y, f (g y) = d • y)
    (F : E.galoisRepresentation ⟶ E'.galoisRepresentation)
    (G : E'.galoisRepresentation ⟶ E.galoisRepresentation)
    (GF : ∀ x, G.hom (F.hom x) = d • x) (FG : ∀ y, F.hom (G.hom y) = d • y)
    (n : ℕ) : curveCount E n = curveCount E' n := by
  have cm : Nat.Coprime d (2^n) := odd.pow_right n
  exact congrArg₂ Nat.mul (quotient_card f g cm gf fg)
    (tors_card (shaMap F) (shaMap G) cm (shaMap_degree F G d GF) (shaMap_degree G F d FG))

end CoprimeDegree

#print axioms CoprimeDegree.curveCount_eq
