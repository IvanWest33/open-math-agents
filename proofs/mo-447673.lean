import OMAStatements.S_mo_447673

theorem OMA.solution : type_of% @OMA.S_mo_447673.main := by
  intro a k x hk hax
  constructor
  · intro h
    have hsq : Real.sqrt (x - a) = 0 := (mul_eq_zero.mp h).resolve_left hk
    have hx : x - a ≤ 0 := Real.sqrt_eq_zero'.mp hsq
    linarith
  · intro h
    subst h
    simp
