import Suffix

/-! Enumerating reachable decimal suffixes with no digit 1, 2, 4, or 8.
A carry c and odd multiplier m describe the next divisibility condition.
Each appended digit b must make c + m*b even. -/
namespace SixteenSuffix

def allowed : Finset ℕ := {0,3,5,6,7,9}
private def choices (c m : ℕ) := allowed.filter (fun b => (c+m*b)%2=0)
private def arity (c : ℕ) := if c%2=0 then 2 else 4

private def tails : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => {0}
  | t+1, c, m => (choices c m).biUnion fun b =>
    (tails t ((c+m*b)/2) (5*m)).image (fun y => b+10*y)

private theorem small {b c m : ℕ} (hb : b ∈ choices c m) : b < 10 := by
  have h := (Finset.mem_filter.mp hb).1
  simp [allowed] at h
  omega

private theorem split_dvd (n c m b y : ℕ) :
    2^(n+1) ∣ c + m*(b+10*y) ↔ (c+m*b)%2=0 ∧ 2^n ∣ (c+m*b)/2+(5*m)*y := by
  have eq : c + m*(b+10*y) = (c+m*b)+2*((5*m)*y) := by ring
  rw [eq,pow_succ']
  by_cases h : (c+m*b)%2=0
  · rw [show c+m*b + 2*(5*m*y) = 2*((c+m*b)/2 + 5*m*y) by omega,
      Nat.mul_dvd_mul_iff_left (by decide)]
    simp [h]
  · constructor
    · intro hd
      have even := dvd_trans (dvd_mul_right 2 (2^n)) hd
      omega
    · rintro ⟨e,_⟩; contradiction

private def clean (t x : ℕ) := ∀ i < t, x/10^i%10 ∈ allowed

private theorem clean_step (t x : ℕ) :
    clean (t+1) x ↔ x%10 ∈ allowed ∧ clean t (x/10) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega),fun i hi => ?_⟩
    simpa only [Nat.div_div_eq_div_mul,pow_succ'] using h (i+1) (by omega)
  · rintro ⟨hd,ht⟩ (_|i) hi
    · simpa using hd
    · simpa only [Nat.div_div_eq_div_mul,pow_succ'] using ht i (by omega)

private theorem mem_tails (t c m x : ℕ) :
    x ∈ tails t c m ↔ x < 10^t ∧ clean t x ∧ 2^t ∣ c+m*x := by
  induction t generalizing c m x with
  | zero => simp [tails,clean]
  | succ t ih =>
    rw [tails,Finset.mem_biUnion,clean_step]
    constructor
    · rintro ⟨b,hb,hx⟩
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ub,cl,dv⟩ := (ih _ _ _).mp hy
      have bl := small hb
      have hmod : (b+10*y)%10=b := by omega
      have hdiv : (b+10*y)/10=y := by omega
      have bd := Finset.mem_filter.mp hb
      rw [pow_succ',hmod,hdiv]
      exact ⟨by omega,⟨bd.1,cl⟩,(split_dvd _ _ _ _ _).2 ⟨bd.2,dv⟩⟩
    · rintro ⟨ub,⟨hd,hc⟩,dv⟩
      have e := Nat.mod_add_div x 10
      have v := (split_dvd t c m (x%10) (x/10)).1 (by rwa [e])
      refine ⟨x%10,Finset.mem_filter.mpr ⟨hd,v.1⟩,Finset.mem_image.mpr ⟨x/10,?_,e⟩⟩
      apply (ih _ _ _).2
      rw [pow_succ'] at ub
      exact ⟨by omega,hc,v.2⟩

private theorem card_step (t c m : ℕ) : (tails (t+1) c m).card =
    ∑ b ∈ choices c m, (tails t ((c+m*b)/2) (5*m)).card := by
  rw [tails,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro b hb
    apply Finset.card_image_of_injective
    intro i j he
    dsimp at he
    omega
  · intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp hy
    have := small hi
    have := small hj
    exact hne (by omega)

private theorem choice_stats (c m : ℕ) (hm : m%2=1) :
    (choices c m).card = arity c ∧
    (∑ b ∈ choices c m, arity ((c+m*b)/2)) = 3*arity c := by
  have test : ∀ x y : Fin 4, y.val%2=1 →
      (choices x y).card = arity x ∧
      (∑ b ∈ choices x y, arity ((x.val+y.val*b)/2)) = 3*arity x := by decide +kernel
  have vals := test ⟨c%4,Nat.mod_lt _ (by decide)⟩ ⟨m%4,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  dsimp only at vals
  have red (b : ℕ) : (c+m*b)%4 = (c%4+m%4*b)%4 := by simp [Nat.add_mod,Nat.mul_mod]
  have same : choices c m = choices (c%4) (m%4) := by
    ext b
    have h := congrArg (fun z : ℕ => z%2) (red b)
    simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at h
    simp only [choices,Finset.mem_filter,h]
  have weights (b : ℕ) : arity ((c+m*b)/2) = arity ((c%4+m%4*b)/2) := by
    unfold arity; have := red b; split_ifs <;> omega
  have initial : arity c = arity (c%4) := by unfold arity; split_ifs <;> omega
  simpa only [same,weights,initial] using vals

private theorem card_tails (t c m : ℕ) (hm : m%2=1) :
    (tails (t+1) c m).card = arity c*3^t := by
  induction t generalizing c m with
  | zero => rw [card_step]; simpa [tails] using (choice_stats c m hm).1
  | succ t ih =>
    rw [card_step]
    have h5 : (5*m)%2=1 := by omega
    simp only [ih _ _ h5, ← Finset.sum_mul, (choice_stats c m hm).2, pow_succ]
    ring

/-- Candidate suffixes of width t+1. The units digit is six, so its carry
after removing the factor two is three. -/
def badSuffixes (t : ℕ) := (tails t 3 5).image (fun u => 6+10*u)

theorem mem_badSuffixes (t s : ℕ) :
    s ∈ badSuffixes t ↔ (∀ K : ℕ, ∃ n ≥ K, 16^n % 10^(t+1) = s) ∧
    ∀ i < t+1, s/10^i%10 ∈ allowed := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨sz,cl,dv⟩ := (mem_tails _ _ _ _).mp hu
    have bound : 6+10*u < 10^(t+1) := by rw [pow_succ']; omega
    refine ⟨(suffix_criterion _ _ (by omega) bound).2 ⟨?_,by omega⟩,?_⟩
    · rw [pow_succ',show 6+10*u=2*(3+5*u) by ring]
      exact Nat.mul_dvd_mul_left _ dv
    · apply (clean_step t _).2
      rw [show (6+10*u)%10=6 by omega,show (6+10*u)/10=u by omega]
      exact ⟨by decide,cl⟩
  · rintro ⟨hits,cl⟩
    obtain ⟨n,_,hn⟩ := hits 0
    have bound : s < 10^(t+1) := hn ▸ Nat.mod_lt _ (by positivity)
    obtain ⟨dv,md⟩ := (suffix_criterion _ _ (by omega) bound).1 hits
    have h2 : 2 ∣ s := dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) dv
    have units : s%10=6 := by omega
    obtain ⟨_,more⟩ := (clean_step t s).1 cl
    have form : 6+10*(s/10)=s := by omega
    refine Finset.mem_image.mpr ⟨s/10,(mem_tails _ _ _ _).2 ⟨?_,more,?_⟩,form⟩
    · rw [pow_succ'] at bound; omega
    · rw [← form,pow_succ',show 6+10*(s/10)=2*(3+5*(s/10)) by ring] at dv
      exact (Nat.mul_dvd_mul_iff_left (by decide)).1 dv

/-- Exactly 4 * 3^d recurring suffixes of width d+2 lack all four digits. -/
theorem bad_suffix_count (d : ℕ) : (badSuffixes (d+1)).card = 4*3^d := by
  unfold badSuffixes
  rw [Finset.card_image_of_injective _ (by intro i j h; dsimp at h; omega),
    card_tails _ _ _ (by decide)]
  rfl

#print axioms mem_badSuffixes
#print axioms bad_suffix_count
end SixteenSuffix
