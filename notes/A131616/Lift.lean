import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

/-! Decimal suffixes of powers of three, starting at four decimal places. -/
namespace PowerThreeSix

def place (j : ℕ) := 10000 * 10^j
def period (j : ℕ) := 500 * 10^j

private theorem binomial_tail (z t : ℕ) : ∃ u, (1+z)^t = 1+t*z+z^2*u := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨u+t+z*u, by rw [pow_succ, hu]; ring⟩

theorem lift (j : ℕ) : ∃ w : ℕ, 3^(period j) = 1+place j*(1+10*w) := by
  induction j with
  | zero => exact ⟨3^500/100000, by decide +kernel⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨u, hu⟩ := binomial_tail (place j*(1+10*w)) 10
    refine ⟨w + 100*10^j*(1+10*w)^2*u, ?_⟩
    rw [show period (j+1) = period j*10 by simp [period,pow_succ,Nat.mul_assoc],
        pow_mul, hw, hu]
    simp only [place, pow_succ]
    ring

theorem jump (j k t : ℕ) : ∃ z : ℕ, 3^(k+period j*t) =
    3^k + place j*(3^k*t + 10*z) := by
  obtain ⟨w, hw⟩ := lift j
  obtain ⟨u, hu⟩ := binomial_tail (place j*(1+10*w)) t
  refine ⟨3^k*(w*t + 1000*10^j*(1+10*w)^2*u), ?_⟩
  rw [pow_add, pow_mul, hw, hu]
  unfold place
  ring

def clear : ℕ → ℕ → Bool
  | 0, _ => true
  | d+1, x => clear d x && x / 10^d % 10 != 6

private theorem place_eq (j : ℕ) : place j = 10^(4+j) := by rw [pow_add]; rfl

private theorem clear_congr (d : ℕ) {x y : ℕ} (e : x ≡ y [MOD 10^d]) :
    clear d x = clear d y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ] at e
    have low := e.of_dvd (dvd_mul_right _ _)
    have digit : x / 10^d % 10 = y / 10^d % 10 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
      exact congrArg (fun z => z/10^d) e
    simp only [clear, ih low, digit]

theorem suffix_period (j k t : ℕ) :
    clear (4+j) (3^(k+period j*t)) = clear (4+j) (3^k) := by
  apply clear_congr
  obtain ⟨z,h⟩ := jump j k t
  rw [← place_eq, h]
  exact Nat.add_mul_mod_self_left _ _ _

theorem suffix_jump (j k t : ℕ) :
    clear (4+j+1) (3^(k+period j*t)) =
      (clear (4+j) (3^k) && ((3^k/place j + 3^k*t) % 10 != 6)) := by
  obtain ⟨z,h⟩ := jump j k t
  have ep : 3^(k+period j*t) ≡ 3^k [MOD 10^(4+j)] := by
    rw [← place_eq, h]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [clear, clear_congr _ ep, ← place_eq, h, Nat.add_mul_div_left _ _ (by unfold place; positivity)]
  congr 2
  omega

end PowerThreeSix
