import Division

namespace Level96
open Complex UpperHalfPlane CongruenceSubgroup ModularForm Function Filter
open OMA.R_oeis_a003185_R2 SlashInvariantForm
open scoped Topology ModularForm MatrixGroups Manifold

/-- A modular realization of the displayed eta quotient and a positive lower bound on its other
cusps suffice for the division criterion in every integral weight. -/
theorem division_of_other_cusps (D : ModularForm (Gamma0 96) 2)
    (realize : (⇑D : ℍ → ℂ) = etaProduct divisorRow)
    (other : ∀ γ : SL(2, ℤ), ((γ : GL (Fin 2) ℝ) ∉ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z in atImInfty, ε ≤ ‖((⇑D : ℍ → ℂ) ∣[(2:ℤ)] γ) z‖) : H4 := by
  have nz (z : ℍ) : D z ≠ 0 := by rw [show D z = _ from congrFun realize z]; exact divisor_nonzero z
  refine ⟨D,nz,fun k f => ?_⟩
  let quot : ℍ → ℂ := ⇑f / ⇑D
  have equiv (γ : SL(2, ℤ)) : quot ∣[k] γ = (⇑f ∣[k+2] γ) / (⇑D ∣[(2:ℤ)] γ) := by
    simpa only [add_sub_cancel_right] using div_slash_SL2 (k+2) 2 γ (⇑f) (⇑D)
  have fixed (γ : SL(2, ℤ)) (hg : (γ : GL (Fin 2) ℝ) ∈ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))) :
      quot ∣[k] γ = quot := by
    rw [equiv,SL_slash,SL_slash,slash_action_eqn f _ hg,slash_action_eqn D _ hg]
  constructor
  · intro vanish
    have qi : IsZeroAtImInfty quot := by
      change IsZeroAtImInfty (fun z => f z / D z)
      rw [realize]
      exact divide_zero_at_infty f vanish
    let g : CuspForm (Gamma0 96) k :=
      { toFun := quot
        slash_action_eq' := by
          rintro A ⟨γ,hγ,rfl⟩
          exact fixed γ ⟨_,hγ,rfl⟩
        holo' := f.holo'.div D.holo' nz
        zero_at_cusps' := by
          intro c hc
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
          apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).2
          intro γ _
          by_cases hg : (γ : GL (Fin 2) ℝ) ∈ (Gamma0 96 : Subgroup (GL (Fin 2) ℝ))
          · simpa only [fixed γ hg] using qi
          · obtain ⟨ε,hε,lower⟩ := other γ hg
            rw [equiv]
            have z : Tendsto ((⇑f : ℍ → ℂ) ∣[k+2] γ) atImInfty (𝓝 0) :=
              CuspFormClass.zero_at_infty_slash f γ
            change Tendsto _ atImInfty (𝓝 0)
            have ub : Tendsto (fun t => ‖((⇑f : ℍ → ℂ) ∣[k+2] γ) t‖ / ε) atImInfty (𝓝 0) := by
              simpa only [norm_zero,zero_div] using z.norm.div_const ε
            apply squeeze_zero_norm' ?_ ub
            · filter_upwards [lower] with t ht
              rw [Pi.div_apply,norm_div]
              exact div_le_div_of_nonneg_left (norm_nonneg _) hε ht
 }
    refine ⟨g,?_⟩
    ext z
    exact div_mul_cancel₀ (f z) (nz z)
  · rintro ⟨g,rfl⟩ i
    change (qExpansion 1 (⇑g * ⇑D)).coeff _ = 0
    rw [ModularForm.qExpansion_mul_coe one_pos level_period g D,PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have total : p.1 + p.2 = i.val+1 := by simpa using hp
    by_cases h : p.1 = 0
    · rw [h,CuspFormClass.qExpansion_coeff_zero g one_pos level_period,zero_mul]
    · have small : p.2 < 32 := by have := i.isLt; omega
      have hd : ∀ e ∈ divisorRow, 0 < e.1 := fun e he => (divisor_data.1 e he).1
      rw [realize,eta_coeff hd (m:=32) (by decide +kernel) small.le,if_neg small.ne,mul_zero]

#print axioms division_of_other_cusps
end Level96
