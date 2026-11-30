import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! Simultaneous decimal prefixes and suffixes of powers of three. -/
namespace PowerThreeWindows
open Real Set

theorem log_ratio_irrational : Irrational (log 3 / log 10) := by
  rintro ⟨r,hr⟩
  have l₃ : 0 < log 3 := log_pos (by norm_num)
  have l₁₀ : 0 < log 10 := log_pos (by norm_num)
  have rp : 0 < r := Rat.cast_pos.mp (hr ▸ div_pos l₃ l₁₀ : (0:ℝ) < r)
  obtain ⟨a,ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr rp).le
  have ap : 0 < a := by have h := Rat.num_pos.mpr rp; omega
  rw [Rat.cast_def, ha] at hr
  push_cast at hr
  have dp : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have eq : (r.den:ℝ)*log 3 = (a:ℝ)*log 10 := by
    field_simp [dp.ne', l₁₀.ne'] at hr
    linarith
  rw [← log_pow, ← log_pow] at eq
  have powers : (3:ℕ)^r.den = 10^a := by
    exact_mod_cast log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) eq
  have odd := (show Odd (3:ℕ) by decide).pow (n:=r.den)
  rw [powers] at odd
  have ev := (show Even (10:ℕ) by decide).pow_of_ne_zero ap.ne'
  obtain ⟨u,hu⟩ := odd
  obtain ⟨v,hv⟩ := ev
  omega

private theorem finite_wait {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] {g : G} (dense : DenseRange (fun n : ℕ => n • g))
    {U : Set G} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ J : ℕ, ∀ x : G, ∃ t < J, t • g + x ∈ U := by
  classical
  let V (t : ℕ) := (fun x : G => t • g + x) ⁻¹' U
  have cover : univ ⊆ ⋃ t, V t := by
    intro x _
    have vx : ((fun y : G => y+x) ⁻¹' U).Nonempty := by
      obtain ⟨u,hu⟩ := ne
      exact ⟨u-x, by simpa using hu⟩
    obtain ⟨t,ht⟩ := dense.exists_mem_open (op.preimage (continuous_id.add continuous_const)) vx
    exact mem_iUnion.mpr ⟨t,ht⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V
    (fun _ => op.preimage (continuous_const.add continuous_id)) cover
  refine ⟨s.sup id + 1, fun x => ?_⟩
  obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨t,Nat.lt_succ_of_le (Finset.le_sup (f:=id) ht),hx⟩

private theorem log_windows (P : ℕ) (hp : 0 < P) {l u : ℝ} (h : l < u) :
    ∃ J : ℕ, ∀ B : ℕ, ∃ t < J, ∃ z : ℤ,
      l < ((B+P*t:ℕ):ℝ)*log 3 - z*log 10 ∧ ((B+P*t:ℕ):ℝ)*log 3 - z*log 10 < u := by
  let p : ℝ := log 10
  let a : ℝ := P*log 3
  let : Fact (0 < p) := ⟨log_pos (by norm_num)⟩
  have irr : Irrational (a/p) := by
    simpa only [a,p,mul_div_assoc] using log_ratio_irrational.natCast_mul hp.ne'
  have dense : DenseRange (fun n : ℕ => n • (a : AddCircle p)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr irr)
  let U := Ioo l u
  have op : IsOpen ((fun x : ℝ => (x : AddCircle p)) '' U) :=
    QuotientAddGroup.isOpenMap_coe U isOpen_Ioo
  obtain ⟨J,hJ⟩ := finite_wait dense op ((nonempty_Ioo.mpr h).image _)
  refine ⟨J,fun B => ?_⟩
  obtain ⟨t,ht,x,hx,he⟩ := hJ (↑((B:ℝ)*log 3) : AddCircle p)
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add] at he
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp he.symm)
  rw [zsmul_eq_mul, nsmul_eq_mul] at hz
  change (z:ℝ)*log 10 = (t:ℝ)*((P:ℝ)*log 3)+(B:ℝ)*log 3-x at hz
  obtain ⟨hl,hu⟩ := hx
  refine ⟨t,ht,z,?_⟩
  push_cast
  constructor <;> linarith only [hl,hu,hz]

private theorem prefix_of_logs {A k D : ℕ} (hA : 0 < A) (hbig : (A+1)*10^D < 3^k)
    {z : ℤ} (hl : log (A:ℝ) < (k:ℝ)*log 3 - z*log 10)
    (hu : (k:ℝ)*log 3-z*log 10 < log ((A:ℝ)+1)) :
    ∃ d : ℕ, D ≤ d ∧ A*10^d < 3^k ∧ 3^k < (A+1)*10^d := by
  have hb : (A+1:ℕ) ≤ 3^k := by
    have hpow : 0 < 10^D := pow_pos (by decide) _
    nlinarith
  have hlog := log_le_log (by positivity : 0 < (A:ℝ)+1) (show (A:ℝ)+1 ≤ (3:ℝ)^k by exact_mod_cast hb)
  rw [log_pow] at hlog
  have zpos : 0 ≤ z := by
    by_contra! neg
    have zr : (z:ℝ) < 0 := by exact_mod_cast neg
    have hn := mul_neg_of_neg_of_pos zr (log_pos (by norm_num : (1:ℝ)<10))
    linarith
  lift z to ℕ using zpos
  have hlo : log ((A:ℝ)*10^z) < log ((3:ℝ)^k) := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]; push_cast at hl; linarith
  have hhi : log ((3:ℝ)^k) < log (((A:ℝ)+1)*10^z) := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]; push_cast at hu; linarith
  have L : A*10^z < 3^k := by exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp hlo
  have H : 3^k < (A+1)*10^z := by exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp hhi
  have dz : D ≤ z := by
    by_contra! small
    have hh := Nat.mul_le_mul_left (A+1) (Nat.pow_le_pow_right (by decide : 0<10) small.le)
    omega
  exact ⟨z,dz,L,H⟩

/-- A window length depending only on the prefix and the progression step.
D counts the decimal places required after the prefix. -/
theorem bounded_prefix (A P : ℕ) (hA : 0 < A) (hP : 0 < P) :
    ∃ J : ℕ, ∀ B D : ℕ, (A+1)*10^D ≤ B → ∃ t < J, ∃ d ≥ D,
      A*10^d < 3^(B+P*t) ∧ 3^(B+P*t) < (A+1)*10^d := by
  have gap : log (A:ℝ) < log ((A:ℝ)+1) := log_lt_log (by positivity) (by linarith)
  obtain ⟨J,hJ⟩ := log_windows P hP gap
  refine ⟨J,fun B D hB => ?_⟩
  obtain ⟨t,ht,z,hl,hu⟩ := hJ B
  exact ⟨t,ht,prefix_of_logs hA ((hB.trans (Nat.le_add_right B _)).trans_lt
    (Nat.lt_pow_self (by decide))) hl hu⟩

private theorem keep_suffix (r w t : ℕ) :
    3^(r+(10^w).totient*t) % 10^w = 3^r % 10^w := by
  have cyc := Nat.ModEq.pow_totient ((show Nat.Coprime 3 10 by decide).pow_right w)
  rw [pow_add,pow_mul]
  change 3^r * (3^(10^w).totient)^t ≡ 3^r [MOD 10^w]
  simpa only [one_pow,mul_one] using (cyc.pow t).mul_left (3^r)

/-- Starting anywhere sufficiently far along the orbit of a specified suffix,
a bounded number of further steps suffices to match both ends. -/
theorem bounded_prescribed_ends (A w : ℕ) (hA : 0 < A) :
    let P := (10^w).totient
    ∃ J : ℕ, ∀ r q : ℕ, (A+1)*10^w ≤ r+P*q → ∃ t < J, ∃ d ≥ w,
      let k := r+P*(q+t)
      A*10^d < 3^k ∧ 3^k < (A+1)*10^d ∧ 3^k % 10^w = 3^r % 10^w := by
  dsimp only
  obtain ⟨J,hJ⟩ := bounded_prefix A (10^w).totient hA (Nat.totient_pos.mpr (by positivity))
  refine ⟨J,fun r q hq => ?_⟩
  obtain ⟨t,ht,d,hd,hl,hu⟩ := hJ (r+(10^w).totient*q) w hq
  exact ⟨t,ht,d,hd,by simpa [Nat.mul_add,Nat.add_assoc] using hl,
    by simpa [Nat.mul_add,Nat.add_assoc] using hu,keep_suffix r w (q+t)⟩

/-- The trailing block is any block actually attained by a power of three.
Leading and trailing blocks can be required to be disjoint. -/
theorem prescribed_ends (A r w K : ℕ) (hA : 0 < A) :
    ∃ k d : ℕ, K ≤ k ∧ w ≤ d ∧ A*10^d < 3^k ∧ 3^k < (A+1)*10^d ∧
      3^k % 10^w = 3^r % 10^w := by
  let P := (10^w).totient
  let q := K + (A+1)*10^w
  have hp : 0 < P := Nat.totient_pos.mpr (by positivity)
  have hq : q ≤ r+P*q := by have hh := Nat.mul_le_mul_right q hp; omega
  obtain ⟨J,hJ⟩ := bounded_prescribed_ends A w hA
  obtain ⟨t,ht,d,hd,hl,hu,hs⟩ := hJ r q ((Nat.le_add_left _ K).trans hq)
  refine ⟨r+P*(q+t),d,?_,hd,hl,hu,hs⟩
  rw [Nat.mul_add]; dsimp [q] at hq ⊢; omega

/-- A one followed by any fixed number of zeros at the front, and a one
preceded by any fixed number of zeros at the back, in the very same power. -/
theorem six_free_ends (a b K : ℕ) : ∃ k d : ℕ, K ≤ k ∧ b+1 ≤ d ∧
    10^a*10^d < 3^k ∧ 3^k < (10^a+1)*10^d ∧ 3^k % 10^(b+1) = 1 := by
  have modone : 1 % 10^(b+1) = 1 := Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))
  simpa only [pow_zero,modone] using prescribed_ends (10^a) 0 (b+1) K (by positivity)

#print axioms bounded_prescribed_ends
#print axioms prescribed_ends
#print axioms six_free_ends
end PowerThreeWindows
