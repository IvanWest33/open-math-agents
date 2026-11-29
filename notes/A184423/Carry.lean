import Mathlib

namespace A184423

/-- Contribution of one included part at one digit boundary. -/
def charge (q a : ℕ) : ℕ :=
  if a % q = 0 then 3 else if q ≤ 2 * (a % q) then 2 else 1

private theorem small_sum (q : ℕ) (hq : 0 < q) (xs : List ℕ)
    (h : (xs.map (charge q)).sum < 3) :
    (xs.map (· % q)).sum < q ∧
    (xs ≠ [] → 0 < (xs.map (· % q)).sum) := by
  cases xs with
  | nil => simp [hq]
  | cons a xs =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have ha := Nat.mod_lt a hq
    have hpos : 0 < charge q a := by unfold charge; split_ifs <;> omega
    have haz : a % q ≠ 0 := by intro haz; simp [charge, haz] at h
    cases xs with
    | nil => simp_all <;> omega
    | cons b ys =>
      have hb := Nat.mod_lt b hq
      simp only [List.map_cons, List.sum_cons] at h ⊢
      have bpos : 0 < charge q b := by unfold charge; split_ifs <;> omega
      have tail : ys = [] := by
        cases ys with
        | nil => rfl
        | cons c zs =>
          simp only [List.map_cons, List.sum_cons] at h
          have cpos : 0 < charge q c := by unfold charge; split_ifs <;> omega
          omega
      subst ys
      have low (k : ℕ) (hk : charge q k = 1) : 2 * (k % q) < q := by
        unfold charge at hk
        split_ifs at hk <;> omega
      have la := low a (by omega)
      have lb := low b (by omega)
      simp only [List.map_nil, List.sum_nil, add_zero]
      omega

private theorem sum_residues (q : ℕ) (xs : List ℕ) :
    (xs.map (· % q)).sum % q = xs.sum % q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]

/-- Any nonempty multiset of parts with total degree zero modulo q
contributes at least three units at this digit boundary. -/
theorem three_per_digit {q : ℕ} (hq : 0 < q) {xs : List ℕ}
    (hne : xs ≠ []) (hd : q ∣ xs.sum) : 3 ≤ (xs.map (charge q)).sum := by
  by_contra! h
  obtain ⟨hlt, hpos⟩ := small_sum q hq xs h
  have z := sum_residues q xs
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_zero_of_dvd hd] at z
  exact (Nat.ne_of_gt (hpos hne)) z

end A184423

#print axioms A184423.three_per_digit
