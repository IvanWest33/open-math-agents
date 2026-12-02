import OMAStatements.S_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have hmul : f (2, 0) = f (1, 0) + f (1, 0) := by
    rw [← map_add]
    rfl
  have hne : f (2, 0) ≠ (0, 0) := by
    intro h0
    have h1 : f (2, 0) = f (0, 0) := h0.trans (map_zero f).symm
    have h2 : ((2 : ZMod 4), (0 : ZMod 2)) = (0, 0) := f.injective h1
    exact absurd h2 (by decide)
  have hdbl : ∀ x : ZMod 4 × ZMod 2, x + x = (0, 0) ∨ x + x = (2, 0) := by decide
  rcases hdbl (f (1, 0)) with h0 | h2
  · exact absurd (hmul.trans h0) hne
  · exact hmul.trans h2
