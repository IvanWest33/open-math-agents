import OMAStatements.S_mo_237041

theorem OMA.solution : type_of% @OMA.S_mo_237041.main := by
  intro n m t
  let A : Matrix (Fin n) (Fin m) ℚ := fun i j => t ^ (i.val + j.val)
  let u : Fin n → ℚ := fun i => t ^ i.val
  let v : Fin m → ℚ := fun j => t ^ j.val
  have hrange : LinearMap.range A.mulVecLin ≤ Submodule.span ℚ ({u} : Set (Fin n → ℚ)) := by
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨∑ j : Fin m, v j * w j, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, A, u, v]
    change (∑ j : Fin m, t ^ j.val * w j) * t ^ i.val = ∑ j : Fin m, t ^ (i.val + j.val) * w j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  have hspan : Module.finrank ℚ (Submodule.span ℚ ({u} : Set (Fin n → ℚ))) ≤ 1 := by
    by_cases hu : u = 0
    · rw [hu, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hu]
  calc
    A.rank = Module.finrank ℚ (LinearMap.range A.mulVecLin) := rfl
    _ ≤ Module.finrank ℚ (Submodule.span ℚ ({u} : Set (Fin n → ℚ))) := Submodule.finrank_mono hrange
    _ ≤ 1 := hspan
