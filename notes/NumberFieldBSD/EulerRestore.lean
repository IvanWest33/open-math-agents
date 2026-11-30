import Mathlib
import FormalConjectures.Wikipedia.HasseWeil

/-! Restoring finite Euler factors in a Hasse–Weil continuation. -/

namespace FiniteEuler
open Filter Complex Set
open scoped Topology

variable {ι : Type*}

noncomputable def correction (S : Finset ι) (q : ι → ℝ) (P : ι → Polynomial ℂ) (s : ℂ) : ℂ :=
  ∏ v ∈ S, (P v).eval (Complex.exp (-(Real.log (q v) : ℂ) * s))

lemma correction_entire (S : Finset ι) (q : ι → ℝ) (P : ι → Polynomial ℂ) :
    AnalyticOnNhd ℂ (correction S q P) univ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : correction ∅ q P = fun _ => 1 := by funext z; simp [correction]
    rw [h]; exact analyticOnNhd_const
  | insert v S hv ih =>
    intro s hs
    have ha : AnalyticAt ℂ (fun t : ℂ => Complex.exp (-(Real.log (q v):ℂ)*t)) s := by fun_prop
    have hp := ((AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (P v)) _ (mem_univ _)).comp ha
    have h : correction (insert v S) q P = (fun t : ℂ => (P v).eval (Complex.exp (-(Real.log (q v):ℂ)*t))) * correction S q P := by
      funext t; simp [correction,hv]
    rw [h]; exact hp.mul (ih s hs)

lemma correction_limit (S : Finset ι) (q : ι → ℝ) (P : ι → Polynomial ℂ)
    (hq : ∀ v ∈ S, 1 < q v) (hp : ∀ v ∈ S, (P v).eval 0 = 1) :
    Tendsto (fun t : ℝ => correction S q P t) atTop (𝓝 1) := by
  have each (v : ι) (hv : v ∈ S) :
      Tendsto (fun t : ℝ => (P v).eval (Complex.exp (-(Real.log (q v):ℂ)*t))) atTop (𝓝 1) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (Real.log_pos (hq v hv)))
    have z : Tendsto (fun t : ℝ => Complex.exp (-(Real.log (q v):ℂ)*t)) atTop (𝓝 0) := by
      simpa [Function.comp_def,←Complex.ofReal_exp,←Complex.ofReal_neg,←Complex.ofReal_mul] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp h
    rw [←hp v hv]
    exact (P v).continuous.continuousAt.tendsto.comp z
  simpa only [correction,Finset.prod_const_one] using tendsto_finsetProd S each

/-- A continuation of the incomplete series is equivalent to one of the full series.
The quotient may need its values restored at isolated zeros on the convergence half-plane. -/
theorem continuation_iff {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
    (S : Finset ι) (q : ι → ℝ) (P : ι → Polynomial ℂ)
    (hq : ∀ v ∈ S, 1 < q v) (hp : ∀ v ∈ S, (P v).eval 0 = 1) :
    (∃ L, HasseWeil.HasMeromorphicContinuation E L) ↔
    ∃ F : ℂ → ℂ, Meromorphic F ∧ ∀ s : ℂ, 3/2 < s.re →
      F s = E.LSeries s * correction S q P s := by
  let Q := correction S q P
  have an := correction_entire S q P
  have mq : Meromorphic Q := fun z => (an z (mem_univ _)).meromorphicAt
  constructor
  · rintro ⟨L,hL⟩
    exact ⟨L*Q,hL.1.mul mq,fun s hs => congrArg (· * Q s) (hL.2 s hs)⟩
  · rintro ⟨F,hF,eq⟩
    have nonzero : ∃ s, Q s ≠ 0 := by
      obtain ⟨t,ht⟩ := ((correction_limit S q P hq hp).eventually_ne one_ne_zero).exists
      exact ⟨(t:ℂ),ht⟩
    let L (s : ℂ) := if Q s = 0 ∧ 3/2 < s.re then E.LSeries s else F s / Q s
    refine ⟨L,fun z => (hF z |>.div (mq z)).congr ?_,?_⟩
    · have nz : ∀ᶠ s in 𝓝[≠] z, Q s ≠ 0 := by
        by_contra! hf
        obtain ⟨w,hw⟩ := nonzero
        exact hw (an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
          (mem_univ z) hf (mem_univ w))
      filter_upwards [nz] with s hs
      simp [L,hs]
    · intro s hs
      by_cases hz : Q s = 0
      · simp [L,hz,hs]
      · simp [L,hz,eq s hs, Q] at *

end FiniteEuler
#print axioms FiniteEuler.continuation_iff
