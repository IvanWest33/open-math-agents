import Orders
import Interpolation
import Mathlib.NumberTheory.ModularForms.DedekindEta

namespace Level96
open Complex UpperHalfPlane ModularForm Function Filter
open scoped Topology

noncomputable section
local notation "Q" => Periodic.qParam

def etaProduct (v : List (ℕ × ℤ)) (z : ℍ) : ℂ :=
  (v.map fun (e : ℕ × ℤ) => ModularForm.eta (e.1 * (z:ℂ)) ^ e.2).prod

def euler (q : ℂ) := ∏' n : ℕ, (1 - q^(n+1))
def unitPart (v : List (ℕ × ℤ)) (q : ℂ) : ℂ :=
  (v.map fun e => euler (q^e.1) ^ e.2).prod

private lemma scaledQ (h : ℝ) (d : ℕ) (z : ℂ) : Q h (d*z) = Q h z ^ d := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma q24 (z : ℂ) : Q 24 z ^ 24 = Q 1 z := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma eta_factor (v : List (ℕ × ℤ)) (z : ℍ) :
    etaProduct v z = Q 24 z ^ weighted v id * unitPart v (Q 1 z) := by
  induction v with
  | nil => simp [etaProduct,weighted,unitPart]
  | cons e v ih =>
    rcases e with ⟨d,r⟩
    simp only [etaProduct,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    simp only [ModularForm.eta,eta_q,scaledQ,weighted,List.map_cons,List.sum_cons,id_eq,
      unitPart,List.prod_cons,mul_zpow,zpow_add₀ (Periodic.qParam_ne_zero _),
      zpow_mul, zpow_natCast,euler]
    ring

private lemma euler_zero : euler 0 = 1 := by simp [euler]
private lemma unit_analytic (v : List (ℕ × ℤ)) (hv : ∀ e ∈ v, 0 < e.1) :
    unitPart v 0 = 1 ∧ AnalyticAt ℂ (unitPart v) 0 := by
  induction v with
  | nil => exact ⟨rfl,analyticAt_const⟩
  | cons e v ih =>
    obtain ⟨val,an⟩ := ih (fun e he => hv e (List.mem_cons_of_mem _ he))
    have hd := hv e List.mem_cons_self
    have zero : euler ((0:ℂ)^e.1) = 1 := by simp [zero_pow hd.ne',euler_zero]
    have eu : AnalyticAt ℂ euler (0:ℂ) :=
      differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ one_pos)
    have comp : AnalyticAt ℂ (fun q : ℂ => euler (q^e.1)) 0 := by
      have atPow : AnalyticAt ℂ euler ((0:ℂ)^e.1) := by simpa [zero_pow hd.ne'] using eu
      exact atPow.comp (f:=fun q : ℂ => q^e.1) (by fun_prop)
    change euler ((0:ℂ)^e.1)^e.2 * unitPart v 0 = 1 ∧
      AnalyticAt ℂ (fun q => euler (q^e.1)^e.2 * unitPart v q) 0
    exact ⟨by simp [zero,val], (comp.zpow (by simp [zero])).mul an⟩

private lemma cusp_germ (f : ℍ → ℂ) (g : ℂ → ℂ) (hg : ContinuousAt g 0)
    (rep : ∀ z : ℍ, f z = g (Q 1 z)) : cuspFunction 1 f =ᶠ[𝓝 0] g := by
  have punct : cuspFunction 1 f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q hne hball
    have hq : q ≠ 0 := hne
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa using hball) hq
    simp only [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq,comp_apply,
      ofComplex_apply_of_im_pos him, rep ⟨_,him⟩, Periodic.qParam_right_inv one_ne_zero hq]
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE punct
  change Periodic.cuspFunction 1 _ 0 = _
  rw [Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
  exact ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' punct.symm).limUnder_eq

theorem eta_value {v : List (ℕ × ℤ)} {m : ℕ} (weight : weighted v id = 24 * (m:ℤ)) (z : ℍ) :
    etaProduct v z = (Periodic.qParam 1 z)^m * unitPart v (Periodic.qParam 1 z) := by
  rw [eta_factor,weight,zpow_mul,zpow_natCast]
  norm_cast
  rw [q24]

theorem eta_germ {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, 0 < e.1)
    {m : ℕ} (weight : weighted v id = 24 * (m:ℤ)) :
    unitPart v 0 = 1 ∧ AnalyticAt ℂ (unitPart v) 0 ∧
      cuspFunction 1 (etaProduct v) =ᶠ[𝓝 0] fun q => q^m * unitPart v q := by
  obtain ⟨zero,an⟩ := unit_analytic v hv
  refine ⟨zero,an,cusp_germ _ _ ((show AnalyticAt ℂ (fun q : ℂ => q^m) 0 by fun_prop).mul an).continuousAt ?_⟩
  intro z
  rw [eta_factor,weight,zpow_mul,zpow_natCast]
  norm_cast
  rw [q24]

theorem eta_coeff {v : List (ℕ × ℤ)} (hv : ∀ e ∈ v, 0 < e.1)
    {m n : ℕ} (weight : weighted v id = 24 * (m:ℤ)) (hn : n ≤ m) :
    (qExpansion 1 (etaProduct v)).coeff n = if n = m then 1 else 0 := by
  obtain ⟨u0,au,germ⟩ := eta_germ hv weight
  have p : AnalyticAt ℂ (fun q : ℂ => q^m) 0 := by fun_prop
  rw [qExpansion_coeff, germ.iteratedDeriv_eq n, iteratedDeriv_fun_mul p.contDiffAt au.contDiffAt]
  simp_rw [iteratedDeriv_fun_pow_zero]
  by_cases eq : n = m
  · subst n
    simp [u0,Nat.factorial_ne_zero]
  · have each : ∀ i ∈ Finset.range (n+1), i ≠ m := by
      intro i hi
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_eq_zero (fun i hi => by simp [each i hi])]
    simp [eq]

theorem interpolation_of_eta_forms
    (bundle : ∀ i : Fin 32, ∃ f : CuspForm (CongruenceSubgroup.Gamma0 96) 6,
      (⇑f : ℍ → ℂ) = etaProduct (rows i)) : OMA.R_oeis_a003185_R2.H2 := by
  apply level96_interpolation
  intro i
  obtain ⟨f,eq⟩ := bundle i
  have hd : ∀ e ∈ rows i, 0 < e.1 := fun e he =>
    Nat.pos_of_dvd_of_pos ((certificate i).1 e he) (by decide)
  have weight : weighted (rows i) id = 24 * ((i.val+1:ℕ):ℤ) := by
    exact_mod_cast (certificate i).2.2.1
  refine ⟨f,?_,fun j hj => ?_⟩
  · rw [eq,eta_coeff hd weight le_rfl,if_pos rfl]
  · have lt : j.val + 1 < i.val + 1 := Nat.succ_lt_succ hj
    rw [eq,eta_coeff hd weight lt.le,if_neg lt.ne]

#print axioms eta_coeff
#print axioms interpolation_of_eta_forms
end
end Level96
