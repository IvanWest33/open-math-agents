import OMAStatements.S_mo_163659

open OMA.S_mo_163659

private lemma entrySquares_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ entrySquares A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma minorSquares_nonneg {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    0 ≤ minorSquares A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma entrySquares_inv_eq_minorSquares {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hdet : A.det = 1) :
    entrySquares A⁻¹ = minorSquares A := by
  have hinv : A⁻¹ = A.adjugate := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  rw [hinv]
  unfold entrySquares minorSquares
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ j]
  have hsum :
      (∑ k : Fin (n + 1), (-1 : ℝ) ^ ((j : ℕ) + (k : ℕ)) *
        A.updateRow j (Pi.single i (1 : ℝ)) j k *
        ((A.updateRow j (Pi.single i (1 : ℝ))).submatrix j.succAbove k.succAbove).det) =
      (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) * (A.submatrix j.succAbove i.succAbove).det := by
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
      congr 1
      congr 1
      ext r c
      simp [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne j r)]
    · intro k _ hki
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  have hsign : ((-1 : ℝ) ^ ((j : ℕ) + (i : ℕ))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc
    ((-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) * (A.submatrix j.succAbove i.succAbove).det) ^ 2
        = ((-1 : ℝ) ^ ((j : ℕ) + (i : ℕ))) ^ 2 * (A.submatrix j.succAbove i.succAbove).det ^ 2 := by ring
    _ = (A.submatrix j.succAbove i.succAbove).det ^ 2 := by rw [hsign, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_163659.main := by
  intro n A hdet x C
  have hinv_eq : entrySquares A⁻¹ = minorSquares A := entrySquares_inv_eq_minorSquares A hdet
  have hA_nn : 0 ≤ entrySquares A := entrySquares_nonneg A
  have hfn_inv : frobeniusNorm A⁻¹ = Real.sqrt (minorSquares A) := by
    unfold frobeniusNorm; rw [hinv_eq]
  constructor
  · rw [hfn_inv, frobeniusNorm]
    constructor
    · rintro ⟨h1, h2⟩
      have hx : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
      refine ⟨hx, max_lt ((Real.sqrt_lt' hx).mp h1) ((Real.sqrt_lt' hx).mp h2)⟩
    · rintro ⟨hx, hmax⟩
      exact ⟨(Real.sqrt_lt' hx).mpr (lt_of_le_of_lt (le_max_left _ _) hmax),
             (Real.sqrt_lt' hx).mpr (lt_of_le_of_lt (le_max_right _ _) hmax)⟩
  · rw [hfn_inv, frobeniusNorm]
    constructor
    · intro h
      have hnn : 0 ≤ C * Real.sqrt (entrySquares A) := le_trans (Real.sqrt_nonneg _) h
      refine ⟨hnn, ?_⟩
      have hsq := (Real.sqrt_le_left hnn).mp h
      calc
        minorSquares A ≤ (C * Real.sqrt (entrySquares A)) ^ 2 := hsq
        _ = C ^ 2 * (Real.sqrt (entrySquares A)) ^ 2 := by ring
        _ = C ^ 2 * entrySquares A := by rw [Real.sq_sqrt hA_nn]
    · rintro ⟨hnn, hle⟩
      refine (Real.sqrt_le_left hnn).mpr ?_
      calc
        minorSquares A ≤ C ^ 2 * entrySquares A := hle
        _ = C ^ 2 * (Real.sqrt (entrySquares A)) ^ 2 := by rw [Real.sq_sqrt hA_nn]
        _ = (C * Real.sqrt (entrySquares A)) ^ 2 := by ring
