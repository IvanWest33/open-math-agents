import Mathlib
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.TateShafarevich

/-!
# Transfer of a 2-primary exponent bound on Tate-Shafarevich groups

Over a number field, two Galois-equivariant additive maps of geometric points with composite
multiplication by degree d give the same composite on Sha. A target bound 2^e therefore gives
the source bound 2^(e+v) when d = 2^v * u and u is odd.
-/

namespace TwoPrimaryTransfer

/-- Transfer a uniform exponent bound along homomorphisms whose composite
acts by a degree with given 2-adic valuation. -/
theorem exponent_bound {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (e v u : ℕ) (odd : Nat.Coprime 2 u)
    (comp : ∀ x : A, g (f x) = (2^v * u) • x)
    (bound : ∀ (b : B) (k : ℕ), (2^k : ℕ) • b = 0 → (2^e : ℕ) • b = 0)
    (x : A) (k : ℕ) (hx : (2^k : ℕ) • x = 0) :
    (2^(e+v) : ℕ) • x = 0 := by
  let y := (2^(e+v) : ℕ) • x
  have hb := bound (f x) k (by rw [← f.map_nsmul, hx, map_zero])
  have hg := congrArg g hb
  rw [map_nsmul, map_zero, comp] at hg
  have hu : u • y = 0 := by
    calc
      _ = (2^e : ℕ) • ((2^v * u) • x) := by
        dsimp [y]
        rw [← mul_nsmul, ← mul_nsmul, pow_add]
        ac_rfl
      _ = 0 := hg
  have hk : (2^k : ℕ) • y = 0 := by
    dsimp [y]
    rw [smul_comm, hx, smul_zero]
  have dvd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hu)
  rw [(odd.pow_left k).gcd_eq_one] at dvd
  simpa [y] using addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd

end TwoPrimaryTransfer

open CategoryTheory TopRep ContinuousCohomology

namespace ShaTransfer

universe u v

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Changing coefficients commutes with restricting the Galois group. -/
theorem restrict_coeff {X Y : TopRep ℤ G} (φ : H →ₜ* G) (F : X ⟶ Y) (n : ℕ) :
    map (ContinuousMonoidHom.id G) (X := X) F n ≫
      map φ (X := Y) (Y := res (φ : H →* G) Y) (𝟙 _) n =
    map φ (X := X) (Y := res (φ : H →* G) X) (𝟙 _) n ≫
      map (ContinuousMonoidHom.id H) (X := res (φ : H →* G) X) (Y := res (φ : H →* G) Y)
      ((resFunctor (φ : H →* G)).map F) n := by
  have left := map_comp (ContinuousMonoidHom.id G) φ (X := X) (Y := Y)
    (Z := res (φ : H →* G) Y) F (𝟙 _) n
  have right := map_comp φ (ContinuousMonoidHom.id H) (X := X) (Y := res (φ : H →* G) X)
    (Z := res (φ : H →* G) Y) (𝟙 _) ((resFunctor (φ : H →* G)).map F) n
  exact left.symm.trans right

theorem preserves_local_kernels {K : Type u} [Field K] {V : Type v}
    (L : V → Type u) [∀ v, Field (L v)] [∀ v, Algebra K (L v)]
    {X Y : TopRep ℤ (Field.absoluteGaloisGroup K)} (F : X ⟶ Y) (n : ℕ)
    (x : continuousCohomology n X) (hx : x ∈ tateShafarevich L X n) :
    (map (ContinuousMonoidHom.id _) (X := X) F n).hom x ∈ tateShafarevich L Y n := by
  apply (mem_tateShafarevich L Y n _).mpr
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (L v))
  let ψ : Field.absoluteGaloisGroup (L v) →* Field.absoluteGaloisGroup K := φ
  have commute := congrArg (fun h => TopModuleCat.Hom.hom h x) (restrict_coeff φ F n)
  change (map φ (X := Y) (Y := res ψ Y) (𝟙 _) n).hom
      ((map (ContinuousMonoidHom.id _) (X := X) F n).hom x) = 0
  refine commute.trans ?_
  change (map (ContinuousMonoidHom.id _) (X := res ψ X) ((resFunctor ψ).map F) n).hom
      ((map φ (X := X) (Y := res ψ X) (𝟙 _) n).hom x) = 0
  rw [(mem_tateShafarevich L X n x).mp hx v, map_zero]

variable {K : Type u} [Field K] [NumberField K] {E E' E'' : WeierstrassCurve.Affine K}

/-- The induced map on the project's simultaneous finite and infinite local kernels. -/
noncomputable def shaMap (F : E.galoisRepresentation ⟶ E'.galoisRepresentation) :
    E.tateShafarevich →+ E'.tateShafarevich where
  toFun x := ⟨_, preserves_local_kernels _ F 1 _ x.property.1,
    preserves_local_kernels _ F 1 _ x.property.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem shaMap_comp (F : E.galoisRepresentation ⟶ E'.galoisRepresentation)
    (D : E'.galoisRepresentation ⟶ E''.galoisRepresentation) :
    shaMap (F ≫ D) = (shaMap D).comp (shaMap F) := by
  ext x
  exact congrArg (fun h => TopModuleCat.Hom.hom h x.val)
    (map_comp (ContinuousMonoidHom.id _) (ContinuousMonoidHom.id _)
      (X := E.galoisRepresentation) F D 1)

end ShaTransfer

namespace ShaTransfer

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : TopRep ℤ G}

private theorem resolution_scalar (F : X ⟶ X) (d : ℕ) (hF : ∀ x : X, F.hom x = d • x)
    (i : ℕ) (x : resolutionX X i) :
    (resolutionMap (ContinuousMonoidHom.id G) (X := X) F i).hom x = d • x := by
  induction i with
  | zero => exact hF x
  | succ i ih =>
    apply ContinuousMap.ext
    intro g
    exact ih (x g)

theorem coefficient_scalar (F : X ⟶ X) (d : ℕ) (hF : ∀ x : X, F.hom x = d • x)
    (n : ℕ) : map (ContinuousMonoidHom.id G) (X := X) F n = d • 𝟙 _ := by
  have hc : cochainsMap (ContinuousMonoidHom.id G) (X := X) F = d • 𝟙 _ := by
    ext i : 1
    rw [HomologicalComplex.nsmul_f_apply]
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact resolution_scalar F d hF (i+1) x.val
  change (HomologicalComplex.homologyFunctor _ _ n).map _ = _
  rw [hc, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

end ShaTransfer

open scoped Classical

namespace ShaTransfer

variable {K : Type*} [Field K] [NumberField K] {E E' : WeierstrassCurve.Affine K}

local instance (W : WeierstrassCurve.Affine K) :
    TopologicalSpace (W.baseChange (AlgebraicClosure K)).Point := ⊥

local instance (W : WeierstrassCurve.Affine K) :
    DiscreteTopology (W.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩

/-- An additive map of geometric points commuting with Galois gives a coefficient morphism. -/
noncomputable def ofPointMap
    (f : (E.baseChange (AlgebraicClosure K)).Point →+ (E'.baseChange (AlgebraicClosure K)).Point)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K) P,
      f (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P) =
        WeierstrassCurve.Affine.Point.map (W' := E') σ.toAlgHom (f P)) :
    E.galoisRepresentation ⟶ E'.galoisRepresentation := by
  refine TopRep.ofHom { toContinuousLinearMap := ⟨f.toIntLinearMap, ?_⟩, isIntertwining' := ?_ }
  · exact continuous_of_discreteTopology
  · intro σ
    ext P
    exact hf σ P

/-- A coefficient-level degree identity descends to the actual Sha of the curve. -/
theorem shaMap_degree (F : E.galoisRepresentation ⟶ E'.galoisRepresentation)
    (D : E'.galoisRepresentation ⟶ E.galoisRepresentation) (d : ℕ)
    (hd : ∀ P : E.galoisRepresentation.V, D.hom (F.hom P) = d • P)
    (x : E.tateShafarevich) : shaMap D (shaMap F x) = d • x := by
  have h := coefficient_scalar (F ≫ D) d hd 1
  rw [← AddMonoidHom.comp_apply, ← shaMap_comp]
  apply Subtype.ext
  change (map (ContinuousMonoidHom.id _) (X := E.galoisRepresentation) (F ≫ D) 1).hom x.val = _
  exact congrArg (fun a => TopModuleCat.Hom.hom a x.val) h

/-- Transfer a uniform bound on 2-primary classes using only the degree identity on points. -/
theorem sha_exponent_bound (F : E.galoisRepresentation ⟶ E'.galoisRepresentation)
    (D : E'.galoisRepresentation ⟶ E.galoisRepresentation)
    (e v u : ℕ) (odd : Nat.Coprime 2 u)
    (hd : ∀ P : E.galoisRepresentation.V, D.hom (F.hom P) = (2^v * u) • P)
    (bound : ∀ (b : E'.tateShafarevich) (k : ℕ),
      (2^k : ℕ) • b = 0 → (2^e : ℕ) • b = 0)
    (x : E.tateShafarevich) (k : ℕ) (hx : (2^k : ℕ) • x = 0) :
    (2^(e+v) : ℕ) • x = 0 :=
  TwoPrimaryTransfer.exponent_bound (shaMap F) (shaMap D) e v u odd
    (shaMap_degree F D _ hd) bound x k hx

/-- The point-map formulation needs no homomorphism or identity on Sha as a hypothesis. -/
theorem bound_of_point_maps
    (f : (E.baseChange (AlgebraicClosure K)).Point →+ (E'.baseChange (AlgebraicClosure K)).Point)
    (g : (E'.baseChange (AlgebraicClosure K)).Point →+ (E.baseChange (AlgebraicClosure K)).Point)
    (hf : ∀ (σ : Field.absoluteGaloisGroup K) P,
      f (WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom P) =
        WeierstrassCurve.Affine.Point.map (W' := E') σ.toAlgHom (f P))
    (hg : ∀ (σ : Field.absoluteGaloisGroup K) P,
      g (WeierstrassCurve.Affine.Point.map (W' := E') σ.toAlgHom P) =
        WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom (g P))
    (e v u : ℕ) (odd : Nat.Coprime 2 u) (hd : ∀ P, g (f P) = (2^v * u) • P)
    (bound : ∀ (b : E'.tateShafarevich) (k : ℕ),
      (2^k : ℕ) • b = 0 → (2^e : ℕ) • b = 0)
    (x : E.tateShafarevich) (k : ℕ) (hx : (2^k : ℕ) • x = 0) :
    (2^(e+v) : ℕ) • x = 0 :=
  sha_exponent_bound (ofPointMap f hf) (ofPointMap g hg) e v u odd hd bound x k hx

end ShaTransfer

#print axioms ShaTransfer.ofPointMap
#print axioms ShaTransfer.shaMap_comp
#print axioms ShaTransfer.sha_exponent_bound
#print axioms ShaTransfer.bound_of_point_maps
