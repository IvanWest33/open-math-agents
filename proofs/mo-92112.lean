import OMAStatements.S_mo_92112

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst hmul
  haveI : Fact p.Prime := ⟨hp⟩
  subst hst
  have h0 : s * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact hmul
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hs : s = 0 := (mul_eq_zero.mp h0).resolve_right hsub
  exact ⟨hs, hs⟩
