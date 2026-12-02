import OMAStatements.S_mo_401078

theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hnx hxp hxq hdvd
  have hpos : 0 < n ^ 2 + 1 := Nat.succ_pos _
  have hle : p * q ≤ n ^ 2 + 1 := Nat.le_of_dvd hpos hdvd
  have hp : x + 1 ≤ p := hxp
  have hq : x + 1 ≤ q := hxq
  have h1 : (x + 1) * (x + 1) ≤ p * q := Nat.mul_le_mul hp hq
  nlinarith
