import Shared286166
import Shared685062
import Shared1608331
import Shared3677792

namespace A247824Forward

/-- The forward map in the merged R2.H2 statement. -/
def step (k a : ℕ) : ℕ :=
  max a (min 1748116320732 (Nat.primeCounting' (k*(a+1322164)-20868473)+1))

private theorem evaluated {k a t r b : ℕ}
    (cut : k*(a+1322164)-20868473 = t+1) (count : Nat.primeCounting t = r)
    (val : max a (min 1748116320732 (r+1)) = b) : step k a = b := by
  change Nat.primeCounting' (t+1) = r at count
  unfold step
  rw [cut,count,val]

theorem start16 : step 16 1 = 24932 :=
  evaluated (k:=16) (a:=1) (t:=286166) (r:=24931) (b:=24932) (by decide) A247824Rank286166.rank (by decide)

theorem start17 : step 17 1 = 121734 :=
  evaluated (k:=17) (a:=1) (t:=1608331) (r:=121733) (b:=121734) (by decide) A247824Rank1608331.rank (by decide)

private theorem twice {f : ℕ → ℕ} {a b c : ℕ} (first : f a = b) (second : f b = c) :
    f^[2] a = c := (congrArg f first).trans second

theorem two16 : (step 16)^[2] 1 = 55439 := by
  have next : step 16 24932 = 55439 := evaluated (k:=16) (a:=24932) (t:=685062) (r:=55438) (b:=55439) (by decide) A247824Rank685062.rank (by decide)
  exact twice (f:=step 16) (a:=1) (b:=24932) (c:=55439) start16 next

theorem two17 : (step 17)^[2] 1 = 261914 := by
  have next : step 17 121734 = 261914 := evaluated (k:=17) (a:=121734) (t:=3677792) (r:=261913) (b:=261914) (by decide) A247824Rank3677792.rank (by decide)
  exact twice (f:=step 17) (a:=1) (b:=121734) (c:=261914) start17 next

/-- Resume the slope-17 lower-bound check at the certified second value. -/
theorem resume17 {t : ℕ} : (step 17)^[t+2] 1 = (step 17)^[t] 261914 := by
  exact (Function.iterate_add_apply (step 17) t 2 1).trans (congrArg ((step 17)^[t]) two17)

private theorem step_le {i k a b : ℕ} (ik : i ≤ k) (ab : a ≤ b) :
    step i a ≤ step k b :=
  max_le_max ab (min_le_min_left _ (Nat.succ_le_succ (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul ik (Nat.add_le_add_right ab _)) _))))

private theorem compare_iters {f g : ℕ → ℕ} (h : ∀ a b, a ≤ b → f a ≤ g b)
    (j x : ℕ) : f^[j] x ≤ g^[j] x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

theorem slope_mono {i k : ℕ} (h : i ≤ k) (j : ℕ) :
    (step i)^[j] 1 ≤ (step k)^[j] 1 :=
  compare_iters (f:=step i) (g:=step k) (fun _ _ ab => step_le h ab) j 1

theorem time_mono (k : ℕ) : Monotone (fun j : ℕ => (step k)^[j] 1) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [Function.iterate_succ_apply']
  exact le_max_left _ _

theorem lower_from17 {k j : ℕ} (hk : 17 ≤ k) (hj : 2 ≤ j) :
    261914 ≤ (step k)^[j] 1 := by
  calc
    261914 = (step 17)^[2] 1 := two17.symm
    _ ≤ (step k)^[2] 1 := slope_mono hk 2
    _ ≤ _ := time_mono k hj

end A247824Forward
