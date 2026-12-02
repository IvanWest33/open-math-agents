import OMAStatements.S_mo_360297

open OMA.S_mo_360297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360297.main) := by
  intro ⟨c, hc, hmain⟩
  let f : Fin (2 ^ 1) → Bool := fun _ => false
  have hnum : walshNumerator f = 2 := by
    decide
  have hwn : walshNorm f = 1 := by
    simp [walshNorm, hnum]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hwn_eq : walshNorm f = (1 / Real.sqrt 2) * Real.sqrt ((2 ^ 1 : ℕ) : ℝ) := by
    rw [hwn]
    have h2 : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2, one_div_mul_cancel (ne_of_gt hsqrt_pos)]
  have hε : (1 / 4 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by
    have hle : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hinv : 1 / Real.sqrt 2 ≤ 3 / 4 := by
      rw [div_le_iff₀ hsqrt_pos]
      linarith
    linarith
  obtain ⟨g, hham, hgain⟩ := hmain 1 f (1 / Real.sqrt 2) (1 / 4) hwn_eq (by norm_num) hε
  have hham0 : hamming f g = 0 := by
    have hlt : (hamming f g : ℝ) < 1 := by
      have h2 : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
      linarith
    have hlt' : hamming f g < 1 := by exact_mod_cast hlt
    omega
  have hgf : g = f := by
    funext x
    by_contra hne
    have hmem : x ∈ Finset.univ.filter (fun y => f y ≠ g y) := by
      simp [Ne.symm hne]
    have hpos : 0 < hamming f g := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  rw [hgf] at hgain
  have hpos : 0 < c * (1 / 4 : ℝ) * Real.sqrt ((2 ^ 1 : ℕ) : ℝ) := by
    have h2 : ((2 ^ 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2]
    positivity
  linarith
