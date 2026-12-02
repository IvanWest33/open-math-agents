import OMAStatements.S_mo_48669

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hsub : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      rcases hp_odd with ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      push_cast
      ring
    have hdvd_eval : ((p : ℤ) - 1) ∣ f.eval (p : ℤ) - f.eval 1 := Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f
    have h2_diff : (2 : ℤ) ∣ f.eval (p : ℤ) - f.eval 1 := dvd_trans hsub hdvd_eval
    have h2_q : (2 : ℤ) ∣ (q : ℤ) := by
      have := dvd_add h2_diff he
      rw [sub_add_cancel, h] at this
      exact this
    have h2_q_nat : 2 ∣ q := Int.ofNat_dvd.mp h2_q
    exact ((Nat.dvd_prime hq).mp h2_q_nat).resolve_left (by norm_num) |>.symm
