import OMAStatements.S_mo_262980

theorem OMA.solution : type_of% @OMA.S_mo_262980.main := by
  intro a b
  let f1 : ℝ := if 0 ≤ a * 1 + b then 1 else 0
  let fm1 : ℝ := if 0 ≤ a * (-1) + b then 1 else 0
  refine ⟨(f1 - fm1) / 2, (f1 + fm1) / 2, ?_⟩
  intro x hx
  rcases hx with rfl | rfl
  · dsimp only [f1, fm1]; ring
  · dsimp only [f1, fm1]; ring
