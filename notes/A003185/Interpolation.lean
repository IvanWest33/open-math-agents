import OMAReductions.R_oeis_a003185_R2

namespace Level96
open UpperHalfPlane CongruenceSubgroup ModularForm
open OMA.R_oeis_a003185_R2

/-- Successively correct one coefficient while preserving all earlier ones. -/
theorem triangular {V : Type*} [AddCommMonoid V] [Module ℂ V] {N : ℕ}
    (J : V →ₗ[ℂ] (Fin N → ℂ))
    (basis : ∀ i : Fin N, ∃ v : V, J v i = 1 ∧ ∀ j < i, J v j = 0) :
    Function.Surjective J := by
  intro y
  have build (m : ℕ) (hm : m ≤ N) : ∃ x : V, ∀ j : Fin N, j.val < m → J x j = y j := by
    induction m with
    | zero => exact ⟨0, fun j hj => by omega⟩
    | succ m ih =>
      let i : Fin N := ⟨m,by omega⟩
      obtain ⟨x,hx⟩ := ih (by omega)
      obtain ⟨v,one,zero⟩ := basis i
      refine ⟨x + (y i - J x i) • v,fun j hj => ?_⟩
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases earlier : j.val < m
      · rw [zero j earlier,hx j earlier]; ring
      · have he : j = i := Fin.ext (by dsimp [i]; omega)
        subst j
        rw [one]; ring
  obtain ⟨x,hx⟩ := build N le_rfl
  exact ⟨x,funext fun j => hx j j.isLt⟩

theorem level96_interpolation
    (basis : ∀ i : Fin 32, ∃ f : CuspForm (Gamma0 96) 6,
      (qExpansion 1 f).coeff (i.val+1) = 1 ∧
      ∀ j : Fin 32, j < i → (qExpansion 1 f).coeff (j.val+1) = 0) : H2 := by
  let J : CuspForm (Gamma0 96) 6 →ₗ[ℂ] (Fin 32 → ℂ) :=
    { toFun := fun f i => (qExpansion 1 f).coeff (i.val+1)
      map_add' := by
        intro f g
        funext i
        change (qExpansion 1 (⇑f + ⇑g)).coeff _ = _
        rw [ModularForm.qExpansion_add one_pos level_period f g, map_add]
        rfl
      map_smul' := by
        intro a f
        funext i
        change (qExpansion 1 (a • ⇑f)).coeff _ = _
        rw [ModularForm.qExpansion_smul one_pos level_period a f, map_smul]
        rfl }
  exact triangular J basis

#print axioms triangular
#print axioms level96_interpolation
end Level96
