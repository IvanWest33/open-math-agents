import FormalConjectures.OptimizationConstants.«14»

/-! State padding and stopping conventions for two-symbol Busy Beaver machines. -/

namespace C14StatePadding

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- Embed a machine by keeping its active states and assigning no instruction to unused states. -/
def pad (h : n ≤ m) (M : Machine (Fin 2) (Fin n)) : Machine (Fin 2) (Fin m) :=
  fun q a => if hq : q.val < n then
    (M ⟨q.val, hq⟩ a).map (fun v => (v.1.map (Fin.castLE h), v.2))
  else none

def liftCfg (h : n ≤ m) (c : Cfg (Fin 2) (Fin n)) : Cfg (Fin 2) (Fin m) :=
  ⟨c.q.map (Fin.castLE h), c.tape⟩

theorem step_lift (h : n ≤ m) (M : Machine (Fin 2) (Fin n)) (c : Cfg (Fin 2) (Fin n)) :
    (pad h M).step (liftCfg h c) = (M.step c).map (liftCfg h) := by
  rcases c with ⟨(_ | q), t⟩
  · rfl
  · simp only [Machine.step, liftCfg, Option.map_some, pad, Fin.val_castLE, dif_pos q.isLt]
    cases ht : M q t.head with
    | none => rfl
    | some v => rcases v with ⟨s, ⟨b,d⟩⟩; rfl

theorem run_lift (h : n ≤ m) (M : Machine (Fin 2) (Fin n))
    (c : Cfg (Fin 2) (Fin n)) (k : ℕ) :
    (pad h M).multiStep (liftCfg h c) k = (M.multiStep c k).map (liftCfg h) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases ht : M.multiStep c k with
    | none => rfl
    | some u => exact step_lift h M u

theorem haltsAfter_iff (h : n ≤ m) (M : Machine (Fin 2) (Fin n))
    (c : Cfg (Fin 2) (Fin n)) (k : ℕ) :
    (pad h M).HaltsAfter (liftCfg h c) k ↔ M.HaltsAfter c k := by
  simp only [Machine.HaltsAfter, run_lift, Option.map_eq_none_iff]

theorem blank_halts_iff (h : n ≤ m) (M : Machine (Fin 2) (Fin n)) :
    (pad h M).IsHalting ↔ M.IsHalting := by
  rw [Machine.isHalting_iff_exists_haltsAt, Machine.isHalting_iff_exists_haltsAt]
  apply exists_congr
  intro k
  exact haltsAfter_iff h M (Machine.init []) k

/-- A successful run cannot enter any newly allocated active state. -/
theorem active_state_lt (h : n ≤ m) (M : Machine (Fin 2) (Fin n))
    (c : Cfg (Fin 2) (Fin n)) (k : ℕ) (q : Fin m) (t : Tape (Fin 2))
    (run : (pad h M).multiStep (liftCfg h c) k = some ⟨some q, t⟩) : q.val < n := by
  rw [run_lift] at run
  cases hc : M.multiStep c k with
  | none => simp [hc] at run
  | some v =>
    rcases v with ⟨(_ | s), tape⟩
    · simp [hc, liftCfg] at run
    · have eq : Fin.castLE h s = q := by simpa [hc, liftCfg] using (congrArg (Option.map Cfg.q) run)
      exact eq ▸ s.isLt

/-- Active rows keep the write symbol and head direction. Exactly the halt sentinel is rebased. -/
theorem lookup_code (h : n ≤ m) (M : Machine (Fin 2) (Fin n)) (q : Fin n) (a : Fin 2) :
    Constant14.transitionCode (pad h M) (Fin.castLE h q) a =
      let v := Constant14.transitionCode M q a
      (if v.1 = n then m else v.1, v.2) := by
  obtain missing | ⟨⟨next, instr⟩, found⟩ := Option.eq_none_or_eq_some (M q a)
  · simp [Constant14.transitionCode, pad, q.isLt, missing]
  · cases next with
    | none => simp [Constant14.transitionCode, pad, q.isLt, found, Constant14.stateCode]
    | some s =>
      simp [Constant14.transitionCode, pad, q.isLt, found, Constant14.stateCode, Nat.ne_of_lt s.isLt]

/-- Project the absorbing orbit used in the set-theoretic encoding onto control and tape. -/
def totalStep (M : Machine (Fin 2) (Fin n)) (c : Cfg (Fin 2) (Fin n)) : Cfg (Fin 2) (Fin n) :=
  (M.step c).getD ⟨none, c.tape⟩

/-- Before a missing step the two runs agree on the entire configuration.
Afterwards the totalized orbit remains at the halt sentinel. -/
theorem total_run (M : Machine (Fin 2) (Fin n)) (c : Cfg (Fin 2) (Fin n)) (k : ℕ) :
    match M.multiStep c k with
    | none => ((totalStep M)^[k] c).q = none
    | some v => (totalStep M)^[k] c = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Function.iterate_succ_apply']
    cases h : M.multiStep c k with
    | none =>
      simp only [h] at ih
      cases hc : (totalStep M)^[k] c with
      | mk q t =>
        rw [hc] at ih
        dsimp only at ih
        subst q
        rfl
    | some v =>
      simp only [h] at ih
      rw [ih]
      simp only [Option.bind_some]
      cases hs : M.step v <;> simp [totalStep, hs]

theorem sentinel_implies_haltsAfter (M : Machine (Fin 2) (Fin n)) (c : Cfg (Fin 2) (Fin n))
    (k : ℕ) (hs : ((totalStep M)^[k] c).q = none) : M.HaltsAfter c k := by
  have rel := total_run M c k
  unfold Machine.HaltsAfter
  rw [Machine.multiStep_succ]
  cases h : M.multiStep c k with
  | none => rfl
  | some v =>
    simp only [h] at rel
    rw [rel] at hs
    rcases v with ⟨q,t⟩
    dsimp only at hs
    subst q
    rfl

theorem haltsAfter_implies_next_sentinel (M : Machine (Fin 2) (Fin n))
    (c : Cfg (Fin 2) (Fin n)) (k : ℕ) (hk : M.HaltsAfter c k) :
    ((totalStep M)^[k+1] c).q = none := by
  have h := total_run M c (k+1)
  simpa only [show M.multiStep c (k+1) = none from hk] using h

/-- For machines that only stop on missing instructions, the shift is exactly one step. -/
theorem sentinel_succ_iff (M : Machine (Fin 2) (Fin n))
    (hactive : ∀ q a (s : Stmt (Fin 2)), M q a ≠ some (none, s))
    (c : Cfg (Fin 2) (Fin n)) (k : ℕ) :
    ((totalStep M)^[k+1] c).q = none ↔ M.HaltsAfter c k := by
  refine ⟨?_, haltsAfter_implies_next_sentinel M c k⟩
  intro hs
  have rel := total_run M c (k+1)
  unfold Machine.HaltsAfter
  cases h : M.multiStep c (k+1) with
  | none => rfl
  | some u =>
    simp only [h] at rel
    rw [rel] at hs
    rw [Machine.multiStep_succ] at h
    cases old : M.multiStep c k with
    | none => simp [old] at h
    | some v =>
      simp only [old, Option.bind_some] at h
      rcases v with ⟨(_ | q), tape⟩
      · simp [Machine.step] at h
      · obtain empty | ⟨⟨next, instr⟩, act⟩ := Option.eq_none_or_eq_some (M q tape.head)
        · simp [Machine.step, empty] at h
        · cases next with
          | none => exact (hactive q tape.head instr act).elim
          | some q' =>
            simp [Machine.step, act] at h
            rw [← h] at hs
            contradiction

/-- A total instruction table halts by entering the explicit final state.
For that convention the sentinel and the bounded halting predicate agree at the same index. -/
theorem sentinel_iff_of_full_table (M : Machine (Fin 2) (Fin n))
    (full : ∀ q a, M q a ≠ none) (c : Cfg (Fin 2) (Fin n)) (k : ℕ) :
    ((totalStep M)^[k] c).q = none ↔ M.HaltsAfter c k := by
  refine ⟨sentinel_implies_haltsAfter M c k, ?_⟩
  intro hk
  have rel := total_run M c k
  unfold Machine.HaltsAfter at hk
  rw [Machine.multiStep_succ] at hk
  cases h : M.multiStep c k with
  | none => simpa only [h] using rel
  | some v =>
    simp only [h] at rel
    rw [rel]
    simp only [h, Option.bind_some] at hk
    rcases v with ⟨(_ | q), tape⟩
    · rfl
    · obtain missing | ⟨v, act⟩ := Option.eq_none_or_eq_some (M q tape.head)
      · exact (full q tape.head missing).elim
      · simp [Machine.step, act] at hk

/-- The numeric next-state field in the upstream sentence agrees with the totalized run. -/
theorem totalStep_code (M : Machine (Fin 2) (Fin n)) (q : Fin n) (t : Tape (Fin 2)) :
    Constant14.stateCode (totalStep M ⟨some q,t⟩).q =
      (Constant14.transitionCode M q t.head).1 := by
  obtain missing | ⟨⟨next,instr⟩, act⟩ := Option.eq_none_or_eq_some (M q t.head)
  · simp [totalStep, Machine.step, Constant14.transitionCode, Constant14.stateCode, missing]
  · simp [totalStep, Machine.step, Constant14.transitionCode, act]

omit [NeZero m] in
/-- A proved independent machine may be used at its own state count. This avoids
having to transport an object-language ZFC derivation across two encodings. -/
theorem bound_of_smaller (h : n ≤ m) (M : Machine (Fin 2) (Fin n))
    (hp : 𝗭𝗙𝗖 ⊬ Constant14.halts M) (hn : 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M) :
    Constant14.C14 ≤ m := by
  apply le_trans (b := n) _ h
  unfold Constant14.C14
  exact Nat.sInf_le ⟨inferInstance, M, hp, hn⟩

theorem halts_380_iff_748 (M : Machine (Fin 2) (Fin 380)) :
    (pad (m := 748) (by decide) M).IsHalting ↔ M.IsHalting :=
  blank_halts_iff _ _


end C14StatePadding
