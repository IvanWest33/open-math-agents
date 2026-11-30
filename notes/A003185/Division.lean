import Leading

namespace Level96
open UpperHalfPlane CongruenceSubgroup ModularForm Function Filter
open OMA.R_oeis_a003185_R2
open scoped Topology

noncomputable section
def divisorRow : List (ℕ × ℤ) := [(16,2),(32,-4),(48,-6),(96,12)]

theorem divisor_data :
    (∀ e ∈ divisorRow, 0 < e.1 ∧ e.1 ∣ 96) ∧
    weighted divisorRow (fun _ => 1) = 4 ∧ weighted divisorRow id = 768 ∧
    weighted divisorRow (fun d => 96/d) % 24 = 0 ∧
    weighted divisorRow (padicValNat 2) % 2 = 0 ∧
    weighted divisorRow (padicValNat 3) % 2 = 0 ∧
    ∀ c : Fin 97, c.val ∣ 96 →
      weighted divisorRow (fun d => (96/d)*Nat.gcd c.val d^2) =
        if c.val = 96 then 73728 else 0 := by decide +kernel

theorem divisor_nonzero (z : ℍ) : etaProduct divisorRow z ≠ 0 := by
  have aux (v : List (ℕ × ℤ)) (pos : ∀ e ∈ v, 0 < e.1) : etaProduct v z ≠ 0 := by
    induction v with
    | nil => exact one_ne_zero
    | cons e v ih =>
      have hz : 0 < ((e.1:ℂ)*(z:ℂ)).im := by
        have := pos e List.mem_cons_self
        have := z.im_pos
        simp; positivity
      exact mul_ne_zero (zpow_ne_zero _ (ModularForm.eta_ne_zero hz))
        (ih fun t h => pos t (List.mem_cons_of_mem _ h))
  exact aux _ (fun e he => ((divisor_data.1 e he).1))

private theorem germD :
    unitPart divisorRow 0 = 1 ∧ AnalyticAt ℂ (unitPart divisorRow) 0 ∧
      cuspFunction 1 (etaProduct divisorRow) =ᶠ[𝓝 0] fun q => q^32 * unitPart divisorRow q :=
  eta_germ (fun e he => (divisor_data.1 e he).1) (by decide +kernel)

/-- The condition on the first 32 coefficients is exactly divisibility by qD
in the ring of analytic germs at infinity. The extra factor q forces the quotient to vanish. -/
theorem divide_germ_iff {k : ℤ} (f : CuspForm (Gamma0 96) k) :
    (∀ i : Fin 32, (qExpansion 1 f).coeff (i.val+1) = 0) ↔
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
      cuspFunction 1 f =ᶠ[𝓝 0] fun q => q * b q * cuspFunction 1 (etaProduct divisorRow) q := by
  have af := ModularFormClass.analyticAt_cuspFunction_zero f one_pos level_period
  have atLeast : (∀ i : Fin 32, (qExpansion 1 f).coeff (i.val+1) = 0) ↔
      (33:ℕ) ≤ analyticOrderAt (cuspFunction 1 f) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero af]
    constructor
    · intro vanish n hn
      cases n with
      | zero => simpa using CuspFormClass.cuspFunction_apply_zero f one_pos level_period
      | succ n =>
        have h := vanish ⟨n,by omega⟩
        simpa [qExpansion_coeff,Nat.factorial_ne_zero] using h
    · intro vanish i
      rw [qExpansion_coeff,vanish _ (by omega),mul_zero]
  obtain ⟨u0,au,germ⟩ := germD
  rw [atLeast,natCast_le_analyticOrderAt af]
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨fun q => a q / unitPart divisorRow q,ha.div au (by simp [u0]),?_⟩
    have unitNear := au.continuousAt.eventually_ne (show unitPart divisorRow 0 ≠ 0 by simp [u0])
    filter_upwards [he,germ,unitNear] with q hf hd hu
    rw [hf,hd]
    simp only [sub_zero,smul_eq_mul]
    field_simp
  · rintro ⟨b,hb,he⟩
    refine ⟨fun q => b q * unitPart divisorRow q,hb.mul au,?_⟩
    filter_upwards [he,germ] with q hf hd
    rw [hf,hd]
    simp only [sub_zero,smul_eq_mul]
    ring

/-- In the forward direction the actual pointwise quotient tends to zero at infinity. -/
theorem divide_zero_at_infty {k : ℤ} (f : CuspForm (Gamma0 96) k)
    (vanish : ∀ i : Fin 32, (qExpansion 1 f).coeff (i.val+1) = 0) :
    IsZeroAtImInfty (fun z => f z / etaProduct divisorRow z) := by
  obtain ⟨b,hb,eq⟩ := (divide_germ_iff f).mp vanish
  let Q : ℍ → ℂ := fun z => Periodic.qParam 1 z
  have lim : Tendsto Q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have unitG := lim.eventually germD.2.2
  have fac (z : ℍ) :
      etaProduct divisorRow z = (Q z)^32 * unitPart divisorRow (Q z) := by
    exact eta_value (m:=32) (by decide +kernel) z
  have result : Tendsto (fun z => Q z * b (Q z)) atImInfty (𝓝 0) := by
    simpa only [zero_mul,Function.comp_apply] using lim.mul (hb.continuousAt.tendsto.comp lim)
  apply result.congr'
  filter_upwards [lim.eventually eq,unitG] with z he hd
  rw [SlashInvariantFormClass.eq_cuspFunction f z level_period one_ne_zero] at he
  change cuspFunction 1 (etaProduct divisorRow) (Q z) = _ at hd
  rw [hd,← fac z] at he
  rw [he,mul_div_cancel_right₀ _ (divisor_nonzero z)]

#print axioms divisor_data
#print axioms divisor_nonzero
#print axioms divide_germ_iff
#print axioms divide_zero_at_infty
end
end Level96
