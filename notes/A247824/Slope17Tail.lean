import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

/-! OEIS A247824, reduction R2.H2, slope 17. Local differences are counted on half-open intervals. The absolute anchor is RankWheel94.first_anchor from the merged R2.H4.R1.H1.R1.H1 proof:
https://github.com/lefttosolve2/open-math-agents/pull/46917.
Apply orbit_of_anchor or endpoint_of_lower to that theorem when assembling the slope-17 row. -/

namespace A247824Slope17

/-- A zero names a prime in the supplied list. A positive entry gives a proper divisor. -/
private def valid (ps : List ℕ) (a : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    (if d = 0 then decide (a ∈ ps) else decide (1 < d ∧ d < a ∧ a % d = 0)) &&
      valid ps (a+1) ds

private theorem count_valid (ps : List ℕ) (prime : ∀ p ∈ ps, Nat.Prime p)
    (ds : List ℕ) (a : ℕ) (ok : valid ps a ds = true) :
    Nat.primeCounting' (a+ds.length) = Nat.primeCounting' a + ds.count 0 := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
    simp only [valid, Bool.and_eq_true] at ok
    have tail := ih (a+1) ok.2
    rw [show a+(d::ds).length = (a+1)+ds.length by simp; omega, tail]
    have step := Nat.count_succ Nat.Prime a
    change Nat.primeCounting' (a+1) = Nat.primeCounting' a + _ at step
    rw [step]
    by_cases hd : d = 0
    · subst d
      have mem : a ∈ ps := by simpa using ok.1
      simp [prime a mem]; omega
    · have div : 1 < d ∧ d < a ∧ a % d = 0 := by simpa [hd] using ok.1
      have composite := Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero div.2.2) div.1 div.2.1
      simp [composite, hd]


private theorem certified (a b c : ℕ) (ps ds : List ℕ) (prime : ∀ p ∈ ps, Nat.Prime p)
    (ok : valid ps a ds = true) (hb : a+ds.length = b) (hc : ds.count 0 = c) :
    Nat.primeCounting' b = Nat.primeCounting' a + c := by
  rw [← hb, ← hc]
  exact count_valid ps prime ds a ok

private theorem prime_1033 : Nat.Prime 1033 := by
  apply lucas_primality 1033 (5 : ZMod 1033)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1033 - 1 = (2*2*2*3*43 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1039 : Nat.Prime 1039 := by
  apply lucas_primality 1039 (3 : ZMod 1039)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1039 - 1 = (2*3*173 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1049 : Nat.Prime 1049 := by
  apply lucas_primality 1049 (3 : ZMod 1049)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1049 - 1 = (2*2*2*131 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1051 : Nat.Prime 1051 := by
  apply lucas_primality 1051 (7 : ZMod 1051)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1051 - 1 = (2*3*5*5*7 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1153 : Nat.Prime 1153 := by
  apply lucas_primality 1153 (5 : ZMod 1153)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1153 - 1 = (2*2*2*2*2*2*2*3*3 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1163 : Nat.Prime 1163 := by
  apply lucas_primality 1163 (5 : ZMod 1163)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1163 - 1 = (2*7*83 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1201 : Nat.Prime 1201 := by
  apply lucas_primality 1201 (11 : ZMod 1201)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1201 - 1 = (2*2*2*2*3*5*5 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1259 : Nat.Prime 1259 := by
  apply lucas_primality 1259 (2 : ZMod 1259)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1259 - 1 = (2*17*37 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1277 : Nat.Prime 1277 := by
  apply lucas_primality 1277 (2 : ZMod 1277)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1277 - 1 = (2*2*11*29 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1283 : Nat.Prime 1283 := by
  apply lucas_primality 1283 (2 : ZMod 1283)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1283 - 1 = (2*641 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1289 : Nat.Prime 1289 := by
  apply lucas_primality 1289 (6 : ZMod 1289)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1289 - 1 = (2*2*2*7*23 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1361 : Nat.Prime 1361 := by
  apply lucas_primality 1361 (3 : ZMod 1361)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1361 - 1 = (2*2*2*2*5*17 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1367 : Nat.Prime 1367 := by
  apply lucas_primality 1367 (5 : ZMod 1367)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1367 - 1 = (2*683 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1439 : Nat.Prime 1439 := by
  apply lucas_primality 1439 (7 : ZMod 1439)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1439 - 1 = (2*719 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1453 : Nat.Prime 1453 := by
  apply lucas_primality 1453 (2 : ZMod 1453)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1453 - 1 = (2*2*3*11*11 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1471 : Nat.Prime 1471 := by
  apply lucas_primality 1471 (6 : ZMod 1471)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1471 - 1 = (2*3*5*7*7 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1523 : Nat.Prime 1523 := by
  apply lucas_primality 1523 (2 : ZMod 1523)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1523 - 1 = (2*761 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1571 : Nat.Prime 1571 := by
  apply lucas_primality 1571 (2 : ZMod 1571)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1571 - 1 = (2*5*157 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1619 : Nat.Prime 1619 := by
  apply lucas_primality 1619 (2 : ZMod 1619)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1619 - 1 = (2*809 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1721 : Nat.Prime 1721 := by
  apply lucas_primality 1721 (3 : ZMod 1721)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1721 - 1 = (2*2*2*5*43 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1873 : Nat.Prime 1873 := by
  apply lucas_primality 1873 (10 : ZMod 1873)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1873 - 1 = (2*2*2*2*3*3*13 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2029 : Nat.Prime 2029 := by
  apply lucas_primality 2029 (2 : ZMod 2029)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2029 - 1 = (2*2*3*13*13 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2579 : Nat.Prime 2579 := by
  apply lucas_primality 2579 (2 : ZMod 2579)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2579 - 1 = (2*1289 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_1289 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2591 : Nat.Prime 2591 := by
  apply lucas_primality 2591 (7 : ZMod 2591)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2591 - 1 = (2*5*7*37 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2693 : Nat.Prime 2693 := by
  apply lucas_primality 2693 (2 : ZMod 2693)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2693 - 1 = (2*2*673 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2777 : Nat.Prime 2777 := by
  apply lucas_primality 2777 (3 : ZMod 2777)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2777 - 1 = (2*2*2*347 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2879 : Nat.Prime 2879 := by
  apply lucas_primality 2879 (7 : ZMod 2879)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2879 - 1 = (2*1439 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_1439 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2927 : Nat.Prime 2927 := by
  apply lucas_primality 2927 (5 : ZMod 2927)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2927 - 1 = (2*7*11*19 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_3191 : Nat.Prime 3191 := by
  apply lucas_primality 3191 (11 : ZMod 3191)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 3191 - 1 = (2*5*11*29 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_3719 : Nat.Prime 3719 := by
  apply lucas_primality 3719 (7 : ZMod 3719)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 3719 - 1 = (2*11*13*13 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_3761 : Nat.Prime 3761 := by
  apply lucas_primality 3761 (3 : ZMod 3761)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 3761 - 1 = (2*2*2*2*5*47 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_3833 : Nat.Prime 3833 := by
  apply lucas_primality 3833 (3 : ZMod 3833)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 3833 - 1 = (2*2*2*479 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_3889 : Nat.Prime 3889 := by
  apply lucas_primality 3889 (11 : ZMod 3889)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 3889 - 1 = (2*2*2*2*3*3*3*3*3 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_4021 : Nat.Prime 4021 := by
  apply lucas_primality 4021 (2 : ZMod 4021)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 4021 - 1 = (2*2*3*5*67 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_4091 : Nat.Prime 4091 := by
  apply lucas_primality 4091 (2 : ZMod 4091)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 4091 - 1 = (2*5*409 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_4201 : Nat.Prime 4201 := by
  apply lucas_primality 4201 (11 : ZMod 4201)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 4201 - 1 = (2*2*2*3*5*5*7 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_4357 : Nat.Prime 4357 := by
  apply lucas_primality 4357 (2 : ZMod 4357)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 4357 - 1 = (2*2*3*3*11*11 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_4447 : Nat.Prime 4447 := by
  apply lucas_primality 4447 (3 : ZMod 4447)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 4447 - 1 = (2*3*3*13*19 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_4561 : Nat.Prime 4561 := by
  apply lucas_primality 4561 (11 : ZMod 4561)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 4561 - 1 = (2*2*2*2*3*5*19 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_5477 : Nat.Prime 5477 := by
  apply lucas_primality 5477 (2 : ZMod 5477)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 5477 - 1 = (2*2*37*37 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_5479 : Nat.Prime 5479 := by
  apply lucas_primality 5479 (3 : ZMod 5479)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 5479 - 1 = (2*3*11*83 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_5849 : Nat.Prime 5849 := by
  apply lucas_primality 5849 (3 : ZMod 5849)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 5849 - 1 = (2*2*2*17*43 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_6131 : Nat.Prime 6131 := by
  apply lucas_primality 6131 (2 : ZMod 6131)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 6131 - 1 = (2*5*613 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_6803 : Nat.Prime 6803 := by
  apply lucas_primality 6803 (2 : ZMod 6803)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 6803 - 1 = (2*19*179 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_7307 : Nat.Prime 7307 := by
  apply lucas_primality 7307 (2 : ZMod 7307)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 7307 - 1 = (2*13*281 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_8167 : Nat.Prime 8167 := by
  apply lucas_primality 8167 (3 : ZMod 8167)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 8167 - 1 = (2*3*1361 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_1361 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_8363 : Nat.Prime 8363 := by
  apply lucas_primality 8363 (2 : ZMod 8363)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 8363 - 1 = (2*37*113 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_8969 : Nat.Prime 8969 := by
  apply lucas_primality 8969 (3 : ZMod 8969)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 8969 - 1 = (2*2*2*19*59 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_9431 : Nat.Prime 9431 := by
  apply lucas_primality 9431 (7 : ZMod 9431)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 9431 - 1 = (2*5*23*41 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_10169 : Nat.Prime 10169 := by
  apply lucas_primality 10169 (3 : ZMod 10169)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 10169 - 1 = (2*2*2*31*41 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_11471 : Nat.Prime 11471 := by
  apply lucas_primality 11471 (11 : ZMod 11471)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 11471 - 1 = (2*5*31*37 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_11621 : Nat.Prime 11621 := by
  apply lucas_primality 11621 (2 : ZMod 11621)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 11621 - 1 = (2*2*5*7*83 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_11699 : Nat.Prime 11699 := by
  apply lucas_primality 11699 (2 : ZMod 11699)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 11699 - 1 = (2*5849 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_5849 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_11831 : Nat.Prime 11831 := by
  apply lucas_primality 11831 (7 : ZMod 11831)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 11831 - 1 = (2*5*7*13*13 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_11909 : Nat.Prime 11909 := by
  apply lucas_primality 11909 (2 : ZMod 11909)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 11909 - 1 = (2*2*13*229 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_12241 : Nat.Prime 12241 := by
  apply lucas_primality 12241 (7 : ZMod 12241)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 12241 - 1 = (2*2*2*2*3*3*5*17 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_12263 : Nat.Prime 12263 := by
  apply lucas_primality 12263 (5 : ZMod 12263)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 12263 - 1 = (2*6131 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_6131 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_12289 : Nat.Prime 12289 := by
  apply lucas_primality 12289 (11 : ZMod 12289)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 12289 - 1 = (2*2*2*2*2*2*2*2*2*2*2*2*3 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_12409 : Nat.Prime 12409 := by
  apply lucas_primality 12409 (7 : ZMod 12409)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 12409 - 1 = (2*2*2*3*11*47 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_13711 : Nat.Prime 13711 := by
  apply lucas_primality 13711 (6 : ZMod 13711)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 13711 - 1 = (2*3*5*457 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_14281 : Nat.Prime 14281 := by
  apply lucas_primality 14281 (19 : ZMod 14281)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 14281 - 1 = (2*2*2*3*5*7*17 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_15313 : Nat.Prime 15313 := by
  apply lucas_primality 15313 (5 : ZMod 15313)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 15313 - 1 = (2*2*2*2*3*11*29 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_16759 : Nat.Prime 16759 := by
  apply lucas_primality 16759 (3 : ZMod 16759)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 16759 - 1 = (2*3*3*7*7*19 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_16831 : Nat.Prime 16831 := by
  apply lucas_primality 16831 (6 : ZMod 16831)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 16831 - 1 = (2*3*3*5*11*17 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_18149 : Nat.Prime 18149 := by
  apply lucas_primality 18149 (2 : ZMod 18149)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 18149 - 1 = (2*2*13*349 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_18233 : Nat.Prime 18233 := by
  apply lucas_primality 18233 (3 : ZMod 18233)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 18233 - 1 = (2*2*2*43*53 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_18757 : Nat.Prime 18757 := by
  apply lucas_primality 18757 (2 : ZMod 18757)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 18757 - 1 = (2*2*3*3*521 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_18787 : Nat.Prime 18787 := by
  apply lucas_primality 18787 (2 : ZMod 18787)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 18787 - 1 = (2*3*31*101 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_21001 : Nat.Prime 21001 := by
  apply lucas_primality 21001 (11 : ZMod 21001)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 21001 - 1 = (2*2*2*3*5*5*5*7 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_23663 : Nat.Prime 23663 := by
  apply lucas_primality 23663 (5 : ZMod 23663)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 23663 - 1 = (2*11831 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_11831 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_23819 : Nat.Prime 23819 := by
  apply lucas_primality 23819 (2 : ZMod 23819)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 23819 - 1 = (2*11909 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_11909 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_24527 : Nat.Prime 24527 := by
  apply lucas_primality 24527 (5 : ZMod 24527)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 24527 - 1 = (2*12263 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_12263 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_26683 : Nat.Prime 26683 := by
  apply lucas_primality 26683 (2 : ZMod 26683)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 26683 - 1 = (2*3*4447 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_4447 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_28493 : Nat.Prime 28493 := by
  apply lucas_primality 28493 (2 : ZMod 28493)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 28493 - 1 = (2*2*17*419 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_29201 : Nat.Prime 29201 := by
  apply lucas_primality 29201 (3 : ZMod 29201)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 29201 - 1 = (2*2*2*2*5*5*73 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_31051 : Nat.Prime 31051 := by
  apply lucas_primality 31051 (11 : ZMod 31051)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 31051 - 1 = (2*3*3*3*5*5*23 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_32309 : Nat.Prime 32309 := by
  apply lucas_primality 32309 (2 : ZMod 32309)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 32309 - 1 = (2*2*41*197 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_35317 : Nat.Prime 35317 := by
  apply lucas_primality 35317 (5 : ZMod 35317)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 35317 - 1 = (2*2*3*3*3*3*109 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_36467 : Nat.Prime 36467 := by
  apply lucas_primality 36467 (2 : ZMod 36467)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 36467 - 1 = (2*18233 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_18233 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_36523 : Nat.Prime 36523 := by
  apply lucas_primality 36523 (2 : ZMod 36523)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 36523 - 1 = (2*3*3*2029 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_2029 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_37217 : Nat.Prime 37217 := by
  apply lucas_primality 37217 (3 : ZMod 37217)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 37217 - 1 = (2*2*2*2*2*1163 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1163 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_43237 : Nat.Prime 43237 := by
  apply lucas_primality 43237 (2 : ZMod 43237)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 43237 - 1 = (2*2*3*3*1201 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1201 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_48397 : Nat.Prime 48397 := by
  apply lucas_primality 48397 (5 : ZMod 48397)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 48397 - 1 = (2*2*3*37*109 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_56473 : Nat.Prime 56473 := by
  apply lucas_primality 56473 (5 : ZMod 56473)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 56473 - 1 = (2*2*2*3*13*181 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_61253 : Nat.Prime 61253 := by
  apply lucas_primality 61253 (2 : ZMod 61253)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 61253 - 1 = (2*2*15313 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_15313 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_70003 : Nat.Prime 70003 := by
  apply lucas_primality 70003 (2 : ZMod 70003)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 70003 - 1 = (2*3*3*3889 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_3889 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_74317 : Nat.Prime 74317 := by
  apply lucas_primality 74317 (2 : ZMod 74317)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 74317 - 1 = (2*2*3*11*563 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_75389 : Nat.Prime 75389 := by
  apply lucas_primality 75389 (2 : ZMod 75389)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 75389 - 1 = (2*2*47*401 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_76243 : Nat.Prime 76243 := by
  apply lucas_primality 76243 (3 : ZMod 76243)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 76243 - 1 = (2*3*97*131 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_82529 : Nat.Prime 82529 := by
  apply lucas_primality 82529 (3 : ZMod 82529)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 82529 - 1 = (2*2*2*2*2*2579 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_2579 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_93337 : Nat.Prime 93337 := by
  apply lucas_primality 93337 (5 : ZMod 93337)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 93337 - 1 = (2*2*2*3*3889 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_3889 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94463 : Nat.Prime 94463 := by
  apply lucas_primality 94463 (5 : ZMod 94463)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94463 - 1 = (2*73*647 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_97397 : Nat.Prime 97397 := by
  apply lucas_primality 97397 (2 : ZMod 97397)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 97397 - 1 = (2*2*13*1873 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1873 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_108893 : Nat.Prime 108893 := by
  apply lucas_primality 108893 (3 : ZMod 108893)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 108893 - 1 = (2*2*7*3889 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_3889 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_117899 : Nat.Prime 117899 := by
  apply lucas_primality 117899 (2 : ZMod 117899)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 117899 - 1 = (2*11*23*233 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_118493 : Nat.Prime 118493 := by
  apply lucas_primality 118493 (2 : ZMod 118493)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 118493 - 1 = (2*2*11*2693 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_2693 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_124121 : Nat.Prime 124121 := by
  apply lucas_primality 124121 (3 : ZMod 124121)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 124121 - 1 = (2*2*2*5*29*107 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_142553 : Nat.Prime 142553 := by
  apply lucas_primality 142553 (3 : ZMod 142553)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 142553 - 1 = (2*2*2*103*173 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_146093 : Nat.Prime 146093 := by
  apply lucas_primality 146093 (2 : ZMod 146093)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 146093 - 1 = (2*2*36523 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_36523 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_165059 : Nat.Prime 165059 := by
  apply lucas_primality 165059 (2 : ZMod 165059)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 165059 - 1 = (2*82529 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_82529 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_174877 : Nat.Prime 174877 := by
  apply lucas_primality 174877 (5 : ZMod 174877)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 174877 - 1 = (2*2*3*13*19*59 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_180239 : Nat.Prime 180239 := by
  apply lucas_primality 180239 (11 : ZMod 180239)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 180239 - 1 = (2*227*397 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_201037 : Nat.Prime 201037 := by
  apply lucas_primality 201037 (5 : ZMod 201037)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 201037 - 1 = (2*2*3*11*1523 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1523 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_210011 : Nat.Prime 210011 := by
  apply lucas_primality 210011 (2 : ZMod 210011)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 210011 - 1 = (2*5*21001 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_21001 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_227257 : Nat.Prime 227257 := by
  apply lucas_primality 227257 (10 : ZMod 227257)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 227257 - 1 = (2*2*2*3*17*557 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_276721 : Nat.Prime 276721 := by
  apply lucas_primality 276721 (31 : ZMod 276721)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 276721 - 1 = (2*2*2*2*3*5*1153 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1153 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_290383 : Nat.Prime 290383 := by
  apply lucas_primality 290383 (3 : ZMod 290383)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 290383 - 1 = (2*3*48397 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_48397 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_313613 : Nat.Prime 313613 := by
  apply lucas_primality 313613 (2 : ZMod 313613)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 313613 - 1 = (2*2*13*37*163 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_313619 : Nat.Prime 313619 := by
  apply lucas_primality 313619 (2 : ZMod 313619)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 313619 - 1 = (2*233*673 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_326681 : Nat.Prime 326681 := by
  apply lucas_primality 326681 (3 : ZMod 326681)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 326681 - 1 = (2*2*2*5*8167 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_8167 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_331283 : Nat.Prime 331283 := by
  apply lucas_primality 331283 (2 : ZMod 331283)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 331283 - 1 = (2*7*23663 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_23663 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_333631 : Nat.Prime 333631 := by
  apply lucas_primality 333631 (6 : ZMod 333631)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 333631 - 1 = (2*3*3*5*11*337 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_373349 : Nat.Prime 373349 := by
  apply lucas_primality 373349 (2 : ZMod 373349)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 373349 - 1 = (2*2*93337 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_93337 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_405541 : Nat.Prime 405541 := by
  apply lucas_primality 405541 (2 : ZMod 405541)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 405541 - 1 = (2*2*3*3*3*5*751 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_435577 : Nat.Prime 435577 := by
  apply lucas_primality 435577 (5 : ZMod 435577)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 435577 - 1 = (2*2*2*3*18149 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_18149 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_448027 : Nat.Prime 448027 := by
  apply lucas_primality 448027 (3 : ZMod 448027)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 448027 - 1 = (2*3*89*839 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_495181 : Nat.Prime 495181 := by
  apply lucas_primality 495181 (10 : ZMod 495181)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 495181 - 1 = (2*2*3*3*3*5*7*131 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_580763 : Nat.Prime 580763 := by
  apply lucas_primality 580763 (2 : ZMod 580763)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 580763 - 1 = (2*7*13*3191 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_3191 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_603101 : Nat.Prime 603101 := by
  apply lucas_primality 603101 (2 : ZMod 603101)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 603101 - 1 = (2*2*5*5*37*163 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_618979 : Nat.Prime 618979 := by
  apply lucas_primality 618979 (3 : ZMod 618979)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 618979 - 1 = (2*3*71*1453 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1453 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_627227 : Nat.Prime 627227 := by
  apply lucas_primality 627227 (2 : ZMod 627227)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 627227 - 1 = (2*313613 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_313613 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_653363 : Nat.Prime 653363 := by
  apply lucas_primality 653363 (2 : ZMod 653363)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 653363 - 1 = (2*326681 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_326681 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_735043 : Nat.Prime 735043 := by
  apply lucas_primality 735043 (7 : ZMod 735043)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 735043 - 1 = (2*3*7*11*37*43 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_855317 : Nat.Prime 855317 := by
  apply lucas_primality 855317 (2 : ZMod 855317)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 855317 - 1 = (2*2*7*11*2777 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_2777 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1045397 : Nat.Prime 1045397 := by
  apply lucas_primality 1045397 (2 : ZMod 1045397)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1045397 - 1 = (2*2*11*23*1033 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1033 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1206199 : Nat.Prime 1206199 := by
  apply lucas_primality 1206199 (3 : ZMod 1206199)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1206199 - 1 = (2*3*3*3*7*3191 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_3191 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1306733 : Nat.Prime 1306733 := by
  apply lucas_primality 1306733 (2 : ZMod 1306733)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1306733 - 1 = (2*2*7*7*59*113 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1622149 : Nat.Prime 1622149 := by
  apply lucas_primality 1622149 (2 : ZMod 1622149)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1622149 - 1 = (2*2*3*11*12289 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_12289 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1742303 : Nat.Prime 1742303 := by
  apply lucas_primality 1742303 (5 : ZMod 1742303)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1742303 - 1 = (2*191*4561 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_4561 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1742309 : Nat.Prime 1742309 := by
  apply lucas_primality 1742309 (2 : ZMod 1742309)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1742309 - 1 = (2*2*435577 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_435577 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_1809331 : Nat.Prime 1809331 := by
  apply lucas_primality 1809331 (2 : ZMod 1809331)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1809331 - 1 = (2*3*5*41*1471 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1471 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2045317 : Nat.Prime 2045317 := by
  apply lucas_primality 2045317 (2 : ZMod 2045317)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2045317 - 1 = (2*2*3*7*13*1873 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1873 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2240089 : Nat.Prime 2240089 := by
  apply lucas_primality 2240089 (7 : ZMod 2240089)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2240089 - 1 = (2*2*2*3*93337 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_93337 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2475917 : Nat.Prime 2475917 := by
  apply lucas_primality 2475917 (2 : ZMod 2475917)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2475917 - 1 = (2*2*618979 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_618979 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2767189 : Nat.Prime 2767189 := by
  apply lucas_primality 2767189 (7 : ZMod 2767189)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2767189 - 1 = (2*2*3*89*2591 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_2591 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2940127 : Nat.Prime 2940127 := by
  apply lucas_primality 2940127 (3 : ZMod 2940127)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2940127 - 1 = (2*3*7*70003 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_70003 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_3136163 : Nat.Prime 3136163 := by
  apply lucas_primality 3136163 (2 : ZMod 3136163)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 3136163 - 1 = (2*43*36467 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_36467 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_3920179 : Nat.Prime 3920179 := by
  apply lucas_primality 3920179 (2 : ZMod 3920179)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 3920179 - 1 = (2*3*653363 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_653363 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_4704181 : Nat.Prime 4704181 := by
  apply lucas_primality 4704181 (2 : ZMod 4704181)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 4704181 - 1 = (2*2*3*5*13*37*163 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_5226847 : Nat.Prime 5226847 := by
  apply lucas_primality 5226847 (3 : ZMod 5226847)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 5226847 - 1 = (2*3*61*14281 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_14281 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_5226929 : Nat.Prime 5226929 := by
  apply lucas_primality 5226929 (3 : ZMod 5226929)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 5226929 - 1 = (2*2*2*2*7*7*59*113 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_5880271 : Nat.Prime 5880271 := by
  apply lucas_primality 5880271 (3 : ZMod 5880271)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 5880271 - 1 = (2*3*5*11*103*173 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_6720353 : Nat.Prime 6720353 := by
  apply lucas_primality 6720353 (3 : ZMod 6720353)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 6720353 - 1 = (2*2*2*2*2*210011 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_210011 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_7840289 : Nat.Prime 7840289 := by
  apply lucas_primality 7840289 (3 : ZMod 7840289)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 7840289 - 1 = (2*2*2*2*2*491*499 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_7840351 : Nat.Prime 7840351 := by
  apply lucas_primality 7840351 (15 : ZMod 7840351)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 7840351 - 1 = (2*3*3*5*5*7*19*131 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_9408571 : Nat.Prime 9408571 := by
  apply lucas_primality 9408571 (2 : ZMod 9408571)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 9408571 - 1 = (2*3*5*313619 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_313619 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_11760509 : Nat.Prime 11760509 := by
  apply lucas_primality 11760509 (2 : ZMod 11760509)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 11760509 - 1 = (2*2*2940127 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_2940127 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_15680713 : Nat.Prime 15680713 := by
  apply lucas_primality 15680713 (5 : ZMod 15680713)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 15680713 - 1 = (2*2*2*3*653363 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_653363 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_23521039 : Nat.Prime 23521039 := by
  apply lucas_primality 23521039 (3 : ZMod 23521039)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 23521039 - 1 = (2*3*73*83*647 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_23521369 : Nat.Prime 23521369 := by
  apply lucas_primality 23521369 (19 : ZMod 23521369)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 23521369 - 1 = (2*2*2*3*13*75389 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_75389 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_47041811 : Nat.Prime 47041811 := by
  apply lucas_primality 47041811 (6 : ZMod 47041811)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 47041811 - 1 = (2*5*4704181 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_4704181 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_47041829 : Nat.Prime 47041829 := by
  apply lucas_primality 47041829 (2 : ZMod 47041829)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 47041829 - 1 = (2*2*29*43*9431 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_9431 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_47042753 : Nat.Prime 47042753 := by
  apply lucas_primality 47042753 (3 : ZMod 47042753)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 47042753 - 1 = (2*2*2*2*2*2*735043 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_735043 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_47042861 : Nat.Prime 47042861 := by
  apply lucas_primality 47042861 (2 : ZMod 47042861)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 47042861 - 1 = (2*2*5*19*43*2879 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_2879 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083247 : Nat.Prime 94083247 := by
  apply lucas_primality 94083247 (3 : ZMod 94083247)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083247 - 1 = (2*3*3*5226847 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_5226847 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083263 : Nat.Prime 94083263 := by
  apply lucas_primality 94083263 (5 : ZMod 94083263)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083263 - 1 = (2*7*13*139*3719 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_3719 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083277 : Nat.Prime 94083277 := by
  apply lucas_primality 94083277 (2 : ZMod 94083277)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083277 - 1 = (2*2*3*7*67*73*229 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083329 : Nat.Prime 94083329 := by
  apply lucas_primality 94083329 (3 : ZMod 94083329)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083329 - 1 = (2*2*2*2*2*2*2*2*227*1619 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1619 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083359 : Nat.Prime 94083359 := by
  apply lucas_primality 94083359 (13 : ZMod 94083359)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083359 - 1 = (2*4021*11699 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_4021 | exact prime_11699 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083403 : Nat.Prime 94083403 := by
  apply lucas_primality 94083403 (3 : ZMod 94083403)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083403 - 1 = (2*3*7*19*117899 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_117899 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083443 : Nat.Prime 94083443 := by
  apply lucas_primality 94083443 (2 : ZMod 94083443)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083443 - 1 = (2*397*118493 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_118493 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083469 : Nat.Prime 94083469 := by
  apply lucas_primality 94083469 (6 : ZMod 94083469)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083469 - 1 = (2*2*3*7840289 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_7840289 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083523 : Nat.Prime 94083523 := by
  apply lucas_primality 94083523 (2 : ZMod 94083523)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083523 - 1 = (2*3*13*1206199 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1206199 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083529 : Nat.Prime 94083529 := by
  apply lucas_primality 94083529 (19 : ZMod 94083529)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083529 - 1 = (2*2*2*3*7*7*7*11*1039 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1039 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083541 : Nat.Prime 94083541 := by
  apply lucas_primality 94083541 (6 : ZMod 94083541)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083541 - 1 = (2*2*3*5*29*139*389 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083553 : Nat.Prime 94083553 := by
  apply lucas_primality 94083553 (5 : ZMod 94083553)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083553 - 1 = (2*2*2*2*2*3*3*3*108893 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_108893 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083589 : Nat.Prime 94083589 := by
  apply lucas_primality 94083589 (2 : ZMod 94083589)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083589 - 1 = (2*2*3*3*257*10169 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_10169 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083607 : Nat.Prime 94083607 := by
  apply lucas_primality 94083607 (3 : ZMod 94083607)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083607 - 1 = (2*3*3*3*3*580763 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_580763 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083617 : Nat.Prime 94083617 := by
  apply lucas_primality 94083617 (3 : ZMod 94083617)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083617 - 1 = (2*2*2*2*2*11*23*11621 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_11621 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083623 : Nat.Prime 94083623 := by
  apply lucas_primality 94083623 (5 : ZMod 94083623)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083623 - 1 = (2*47041811 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_47041811 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083629 : Nat.Prime 94083629 := by
  apply lucas_primality 94083629 (2 : ZMod 94083629)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083629 - 1 = (2*2*79*173*1721 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1721 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083631 : Nat.Prime 94083631 := by
  apply lucas_primality 94083631 (15 : ZMod 94083631)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083631 - 1 = (2*3*5*19*165059 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_165059 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083659 : Nat.Prime 94083659 := by
  apply lucas_primality 94083659 (2 : ZMod 94083659)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083659 - 1 = (2*47041829 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_47041829 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083697 : Nat.Prime 94083697 := by
  apply lucas_primality 94083697 (10 : ZMod 94083697)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083697 - 1 = (2*2*2*2*3*3*7*93337 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_93337 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083713 : Nat.Prime 94083713 := by
  apply lucas_primality 94083713 (3 : ZMod 94083713)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083713 - 1 = (2*2*2*2*2*2*2*17*43237 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_43237 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083719 : Nat.Prime 94083719 := by
  apply lucas_primality 94083719 (7 : ZMod 94083719)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083719 - 1 = (2*379*124121 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_124121 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083739 : Nat.Prime 94083739 := by
  apply lucas_primality 94083739 (2 : ZMod 94083739)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083739 - 1 = (2*3*7*2240089 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_2240089 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083751 : Nat.Prime 94083751 := by
  apply lucas_primality 94083751 (12 : ZMod 94083751)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083751 - 1 = (2*3*3*5*5*5*5*8363 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_8363 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083757 : Nat.Prime 94083757 := by
  apply lucas_primality 94083757 (2 : ZMod 94083757)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083757 - 1 = (2*2*3*13*603101 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_603101 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083809 : Nat.Prime 94083809 := by
  apply lucas_primality 94083809 (3 : ZMod 94083809)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083809 - 1 = (2*2*2*2*2*7*13*32309 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_32309 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083827 : Nat.Prime 94083827 := by
  apply lucas_primality 94083827 (2 : ZMod 94083827)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083827 - 1 = (2*269*174877 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_174877 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083841 : Nat.Prime 94083841 := by
  apply lucas_primality 94083841 (7 : ZMod 94083841)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083841 - 1 = (2*2*2*2*2*2*2*2*3*3*5*8167 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_8167 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083863 : Nat.Prime 94083863 := by
  apply lucas_primality 94083863 (5 : ZMod 94083863)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083863 - 1 = (2*617*76243 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_76243 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083887 : Nat.Prime 94083887 := by
  apply lucas_primality 94083887 (5 : ZMod 94083887)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083887 - 1 = (2*13*127*28493 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_28493 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083893 : Nat.Prime 94083893 := by
  apply lucas_primality 94083893 (3 : ZMod 94083893)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083893 - 1 = (2*2*7*23*146093 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_146093 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083901 : Nat.Prime 94083901 := by
  apply lucas_primality 94083901 (2 : ZMod 94083901)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083901 - 1 = (2*2*3*5*5*313613 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_313613 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083907 : Nat.Prime 94083907 := by
  apply lucas_primality 94083907 (5 : ZMod 94083907)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083907 - 1 = (2*3*7*409*5477 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_5477 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083943 : Nat.Prime 94083943 := by
  apply lucas_primality 94083943 (3 : ZMod 94083943)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083943 - 1 = (2*3*47*333631 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_333631 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083949 : Nat.Prime 94083949 := by
  apply lucas_primality 94083949 (6 : ZMod 94083949)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083949 - 1 = (2*2*3*3*7*373349 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_373349 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94083973 : Nat.Prime 94083973 := by
  apply lucas_primality 94083973 (2 : ZMod 94083973)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94083973 - 1 = (2*2*3*19*433*953 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084019 : Nat.Prime 94084019 := by
  apply lucas_primality 94084019 (2 : ZMod 94084019)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084019 - 1 = (2*7*7*17*56473 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_56473 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084027 : Nat.Prime 94084027 := by
  apply lucas_primality 94084027 (2 : ZMod 94084027)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084027 - 1 = (2*3*113*193*719 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084049 : Nat.Prime 94084049 := by
  apply lucas_primality 94084049 (3 : ZMod 94084049)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084049 - 1 = (2*2*2*2*19*197*1571 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1571 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084051 : Nat.Prime 94084051 := by
  apply lucas_primality 94084051 (2 : ZMod 94084051)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084051 - 1 = (2*3*5*5*627227 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_627227 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084073 : Nat.Prime 94084073 := by
  apply lucas_primality 94084073 (3 : ZMod 94084073)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084073 - 1 = (2*2*2*11760509 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_11760509 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084093 : Nat.Prime 94084093 := by
  apply lucas_primality 94084093 (2 : ZMod 94084093)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084093 - 1 = (2*2*3*3*3*3*290383 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_290383 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084121 : Nat.Prime 94084121 := by
  apply lucas_primality 94084121 (3 : ZMod 94084121)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084121 - 1 = (2*2*2*5*13*17*29*367 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084153 : Nat.Prime 94084153 := by
  apply lucas_primality 94084153 (10 : ZMod 94084153)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084153 - 1 = (2*2*2*3*73*83*647 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084157 : Nat.Prime 94084157 := by
  apply lucas_primality 94084157 (2 : ZMod 94084157)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084157 - 1 = (2*2*23521039 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_23521039 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084201 : Nat.Prime 94084201 := by
  apply lucas_primality 94084201 (11 : ZMod 94084201)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084201 - 1 = (2*2*2*3*3*3*5*5*7*19*131 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084213 : Nat.Prime 94084213 := by
  apply lucas_primality 94084213 (2 : ZMod 94084213)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084213 - 1 = (2*2*3*7840351 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_7840351 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084223 : Nat.Prime 94084223 := by
  apply lucas_primality 94084223 (7 : ZMod 94084223)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084223 - 1 = (2*17*53*109*479 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084253 : Nat.Prime 94084253 := by
  apply lucas_primality 94084253 (2 : ZMod 94084253)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084253 - 1 = (2*2*113*163*1277 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1277 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084259 : Nat.Prime 94084259 := by
  apply lucas_primality 94084259 (2 : ZMod 94084259)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084259 - 1 = (2*41*43*26683 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_26683 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084261 : Nat.Prime 94084261 := by
  apply lucas_primality 94084261 (2 : ZMod 94084261)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084261 - 1 = (2*2*3*5*23*79*863 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084279 : Nat.Prime 94084279 := by
  apply lucas_primality 94084279 (3 : ZMod 94084279)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084279 - 1 = (2*3*15680713 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_15680713 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084297 : Nat.Prime 94084297 := by
  apply lucas_primality 94084297 (5 : ZMod 94084297)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084297 - 1 = (2*2*2*3*3920179 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_3920179 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084321 : Nat.Prime 94084321 := by
  apply lucas_primality 94084321 (31 : ZMod 94084321)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084321 - 1 = (2*2*2*2*2*3*5*11*103*173 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084327 : Nat.Prime 94084327 := by
  apply lucas_primality 94084327 (7 : ZMod 94084327)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084327 - 1 = (2*3*3*7*61*12241 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_12241 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084337 : Nat.Prime 94084337 := by
  apply lucas_primality 94084337 (3 : ZMod 94084337)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084337 - 1 = (2*2*2*2*5880271 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_5880271 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084363 : Nat.Prime 94084363 := by
  apply lucas_primality 94084363 (2 : ZMod 94084363)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084363 - 1 = (2*3*3*3*1742303 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1742303 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084373 : Nat.Prime 94084373 := by
  apply lucas_primality 94084373 (2 : ZMod 94084373)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084373 - 1 = (2*2*71*331283 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_331283 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084391 : Nat.Prime 94084391 := by
  apply lucas_primality 94084391 (7 : ZMod 94084391)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084391 - 1 = (2*5*19*495181 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_495181 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084399 : Nat.Prime 94084399 := by
  apply lucas_primality 94084399 (3 : ZMod 94084399)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084399 - 1 = (2*3*3*23*227257 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_227257 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084427 : Nat.Prime 94084427 := by
  apply lucas_primality 94084427 (2 : ZMod 94084427)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084427 - 1 = (2*17*2767189 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_2767189 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084489 : Nat.Prime 94084489 := by
  apply lucas_primality 94084489 (13 : ZMod 94084489)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084489 - 1 = (2*2*2*3*3*37*35317 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_35317 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084531 : Nat.Prime 94084531 := by
  apply lucas_primality 94084531 (2 : ZMod 94084531)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084531 - 1 = (2*3*5*101*31051 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_31051 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084577 : Nat.Prime 94084577 := by
  apply lucas_primality 94084577 (3 : ZMod 94084577)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084577 - 1 = (2*2*2*2*2*79*37217 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_37217 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084583 : Nat.Prime 94084583 := by
  apply lucas_primality 94084583 (5 : ZMod 94084583)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084583 - 1 = (2*23*2045317 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_2045317 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084609 : Nat.Prime 94084609 := by
  apply lucas_primality 94084609 (7 : ZMod 94084609)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084609 - 1 = (2*2*2*2*2*2*2*2*2*3*61253 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_61253 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084643 : Nat.Prime 94084643 := by
  apply lucas_primality 94084643 (2 : ZMod 94084643)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084643 - 1 = (2*29*1622149 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_1622149 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084687 : Nat.Prime 94084687 := by
  apply lucas_primality 94084687 (3 : ZMod 94084687)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084687 - 1 = (2*3*3*3*1742309 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1742309 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084691 : Nat.Prime 94084691 := by
  apply lucas_primality 94084691 (2 : ZMod 94084691)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084691 - 1 = (2*5*7*31*191*227 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084723 : Nat.Prime 94084723 := by
  apply lucas_primality 94084723 (2 : ZMod 94084723)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084723 - 1 = (2*3*3*5226929 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_5226929 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084759 : Nat.Prime 94084759 := by
  apply lucas_primality 94084759 (3 : ZMod 94084759)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084759 - 1 = (2*3*3*29*180239 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_180239 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084777 : Nat.Prime 94084777 := by
  apply lucas_primality 94084777 (5 : ZMod 94084777)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084777 - 1 = (2*2*2*3*3*1306733 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1306733 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084801 : Nat.Prime 94084801 := by
  apply lucas_primality 94084801 (7 : ZMod 94084801)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084801 - 1 = (2*2*2*2*2*2*3*5*5*17*1153 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1153 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084811 : Nat.Prime 94084811 := by
  apply lucas_primality 94084811 (2 : ZMod 94084811)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084811 - 1 = (2*5*1049*8969 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1049 | exact prime_8969 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084819 : Nat.Prime 94084819 := by
  apply lucas_primality 94084819 (2 : ZMod 94084819)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084819 - 1 = (2*3*3833*4091 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_3833 | exact prime_4091 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084847 : Nat.Prime 94084847 := by
  apply lucas_primality 94084847 (5 : ZMod 94084847)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084847 - 1 = (2*19*2475917 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_2475917 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084849 : Nat.Prime 94084849 := by
  apply lucas_primality 94084849 (7 : ZMod 94084849)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084849 - 1 = (2*2*2*2*3*3*3*11*13*1523 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1523 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084871 : Nat.Prime 94084871 := by
  apply lucas_primality 94084871 (17 : ZMod 94084871)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084871 - 1 = (2*5*11*855317 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_855317 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084883 : Nat.Prime 94084883 := by
  apply lucas_primality 94084883 (2 : ZMod 94084883)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084883 - 1 = (2*47*73*13711 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_13711 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084891 : Nat.Prime 94084891 := by
  apply lucas_primality 94084891 (2 : ZMod 94084891)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084891 - 1 = (2*3*5*3136163 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_3136163 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084901 : Nat.Prime 94084901 := by
  apply lucas_primality 94084901 (2 : ZMod 94084901)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084901 - 1 = (2*2*5*5*7*7*7*13*211 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084931 : Nat.Prime 94084931 := by
  apply lucas_primality 94084931 (2 : ZMod 94084931)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084931 - 1 = (2*5*113*139*599 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084933 : Nat.Prime 94084933 := by
  apply lucas_primality 94084933 (2 : ZMod 94084933)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084933 - 1 = (2*2*3*29*37*7307 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_7307 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084943 : Nat.Prime 94084943 := by
  apply lucas_primality 94084943 (5 : ZMod 94084943)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084943 - 1 = (2*7*6720353 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_6720353 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084957 : Nat.Prime 94084957 := by
  apply lucas_primality 94084957 (2 : ZMod 94084957)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084957 - 1 = (2*2*3*3*3*7*97*1283 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1283 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94084981 : Nat.Prime 94084981 := by
  apply lucas_primality 94084981 (6 : ZMod 94084981)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94084981 - 1 = (2*2*3*5*11*142553 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_142553 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085027 : Nat.Prime 94085027 := by
  apply lucas_primality 94085027 (5 : ZMod 94085027)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085027 - 1 = (2*7*401*16759 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_16759 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085039 : Nat.Prime 94085039 := by
  apply lucas_primality 94085039 (22 : ZMod 94085039)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085039 - 1 = (2*17*223*12409 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_12409 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085051 : Nat.Prime 94085051 := by
  apply lucas_primality 94085051 (2 : ZMod 94085051)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085051 - 1 = (2*5*5*79*23819 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_23819 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085059 : Nat.Prime 94085059 := by
  apply lucas_primality 94085059 (2 : ZMod 94085059)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085059 - 1 = (2*3*59*61*4357 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_4357 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085071 : Nat.Prime 94085071 := by
  apply lucas_primality 94085071 (3 : ZMod 94085071)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085071 - 1 = (2*3*5*47*53*1259 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1259 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085081 : Nat.Prime 94085081 := by
  apply lucas_primality 94085081 (3 : ZMod 94085081)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085081 - 1 = (2*2*2*5*37*151*421 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085083 : Nat.Prime 94085083 := by
  apply lucas_primality 94085083 (2 : ZMod 94085083)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085083 - 1 = (2*3*3*7*13*71*809 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085113 : Nat.Prime 94085113 := by
  apply lucas_primality 94085113 (5 : ZMod 94085113)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085113 - 1 = (2*2*2*3*11*19*18757 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_18757 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085141 : Nat.Prime 94085141 := by
  apply lucas_primality 94085141 (3 : ZMod 94085141)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085141 - 1 = (2*2*5*17*276721 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_276721 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085143 : Nat.Prime 94085143 := by
  apply lucas_primality 94085143 (3 : ZMod 94085143)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085143 - 1 = (2*3*1367*11471 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1367 | exact prime_11471 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085149 : Nat.Prime 94085149 := by
  apply lucas_primality 94085149 (2 : ZMod 94085149)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085149 - 1 = (2*2*3*83*94463 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_94463 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085177 : Nat.Prime 94085177 := by
  apply lucas_primality 94085177 (3 : ZMod 94085177)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085177 - 1 = (2*2*2*53*59*3761 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_3761 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085209 : Nat.Prime 94085209 := by
  apply lucas_primality 94085209 (31 : ZMod 94085209)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085209 - 1 = (2*2*2*3*3*7*17*79*139 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085213 : Nat.Prime 94085213 := by
  apply lucas_primality 94085213 (2 : ZMod 94085213)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085213 - 1 = (2*2*13*1809331 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1809331 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085281 : Nat.Prime 94085281 := by
  apply lucas_primality 94085281 (17 : ZMod 94085281)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085281 - 1 = (2*2*2*2*2*3*3*3*5*29*751 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085291 : Nat.Prime 94085291 := by
  apply lucas_primality 94085291 (6 : ZMod 94085291)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085291 - 1 = (2*5*13*43*16831 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_16831 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085297 : Nat.Prime 94085297 := by
  apply lucas_primality 94085297 (3 : ZMod 94085297)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085297 - 1 = (2*2*2*2*313*18787 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_18787 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085311 : Nat.Prime 94085311 := by
  apply lucas_primality 94085311 (13 : ZMod 94085311)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085311 - 1 = (2*3*5*11*17*31*541 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((((h|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085317 : Nat.Prime 94085317 := by
  apply lucas_primality 94085317 (2 : ZMod 94085317)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085317 - 1 = (2*2*3*3*13*201037 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_201037 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085323 : Nat.Prime 94085323 := by
  apply lucas_primality 94085323 (3 : ZMod 94085323)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085323 - 1 = (2*3*211*74317 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_74317 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085389 : Nat.Prime 94085389 := by
  apply lucas_primality 94085389 (2 : ZMod 94085389)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085389 - 1 = (2*2*3*3*3*3*53*5479 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_5479 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085401 : Nat.Prime 94085401 := by
  apply lucas_primality 94085401 (13 : ZMod 94085401)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085401 - 1 = (2*2*2*3*5*5*233*673 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085417 : Nat.Prime 94085417 := by
  apply lucas_primality 94085417 (3 : ZMod 94085417)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085417 - 1 = (2*2*2*19*701*883 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085461 : Nat.Prime 94085461 := by
  apply lucas_primality 94085461 (2 : ZMod 94085461)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085461 - 1 = (2*2*3*3*5*7*89*839 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085477 : Nat.Prime 94085477 := by
  apply lucas_primality 94085477 (2 : ZMod 94085477)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085477 - 1 = (2*2*23521369 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_23521369 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085489 : Nat.Prime 94085489 := by
  apply lucas_primality 94085489 (3 : ZMod 94085489)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085489 - 1 = (2*2*2*2*7*7*41*2927 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_2927 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085491 : Nat.Prime 94085491 := by
  apply lucas_primality 94085491 (2 : ZMod 94085491)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085491 - 1 = (2*3*5*461*6803 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_6803 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085503 : Nat.Prime 94085503 := by
  apply lucas_primality 94085503 (3 : ZMod 94085503)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085503 - 1 = (2*3*7*23*97397 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_97397 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085507 : Nat.Prime 94085507 := by
  apply lucas_primality 94085507 (2 : ZMod 94085507)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085507 - 1 = (2*47042753 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_47042753 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085513 : Nat.Prime 94085513 := by
  apply lucas_primality 94085513 (3 : ZMod 94085513)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085513 - 1 = (2*2*2*29*405541 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_405541 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085521 : Nat.Prime 94085521 := by
  apply lucas_primality 94085521 (11 : ZMod 94085521)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085521 - 1 = (2*2*2*2*3*5*373*1051 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1051 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085573 : Nat.Prime 94085573 := by
  apply lucas_primality 94085573 (2 : ZMod 94085573)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085573 - 1 = (2*2*7*137*24527 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_24527 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085597 : Nat.Prime 94085597 := by
  apply lucas_primality 94085597 (2 : ZMod 94085597)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085597 - 1 = (2*2*11*509*4201 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_4201 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085623 : Nat.Prime 94085623 := by
  apply lucas_primality 94085623 (3 : ZMod 94085623)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085623 - 1 = (2*3*3*179*29201 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_29201 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085671 : Nat.Prime 94085671 := by
  apply lucas_primality 94085671 (6 : ZMod 94085671)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085671 - 1 = (2*3*5*7*448027 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_448027 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085683 : Nat.Prime 94085683 := by
  apply lucas_primality 94085683 (2 : ZMod 94085683)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085683 - 1 = (2*3*19*31*79*337 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085711 : Nat.Prime 94085711 := by
  apply lucas_primality 94085711 (11 : ZMod 94085711)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085711 - 1 = (2*5*9408571 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_9408571 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085723 : Nat.Prime 94085723 := by
  apply lucas_primality 94085723 (2 : ZMod 94085723)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085723 - 1 = (2*47042861 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_47042861 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_94085731 : Nat.Prime 94085731 := by
  apply lucas_primality 94085731 (2 : ZMod 94085731)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 94085731 - 1 = (2*3*3*5*1045397 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1045397 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

set_option maxRecDepth 5000 in
theorem count17_0 : Nat.primeCounting' 94083589 = Nat.primeCounting' 94083215 + 12 := by
  let ps : List ℕ := [94083247, 94083263, 94083277, 94083329, 94083359, 94083403, 94083443, 94083469, 94083523, 94083529, 94083541, 94083553]
  let ds : List ℕ := [5, 2, 101, 2, 3, 2, 29, 2, 13, 2, 3, 2, 7, 2, 59, 2, 3, 2, 31, 2, 5, 2, 3, 2, 83, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 127, 2, 11, 2, 3, 2, 181, 2, 1439, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 0, 2, 3, 2, 107, 2, 7, 2, 3, 2, 17, 2, 61, 2, 3, 2, 7177, 2, 5, 2, 3, 2, 811, 2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 701, 2, 3, 2, 23, 2, 11, 2, 3, 2, 337, 2, 5, 2, 3, 2, 0, 2, 47, 2, 3, 2, 5, 2, 29, 2, 3, 2, 11, 2, 67, 2, 3, 2, 59, 2, 73, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 5521, 2, 3, 2, 5, 2, 7, 2, 3, 2, 2543, 2, 3229, 2, 3, 2, 1697, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 17, 2, 79, 2, 3, 2, 5, 2, 41, 2, 3, 2, 139, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 89, 2, 5, 2, 3, 2, 31, 2, 19, 2, 3, 2, 5, 2, 53, 2, 3, 2, 13, 2, 3919, 2, 3, 2, 7, 2, 9619, 2, 3, 2, 0, 2, 5, 2, 3, 2, 71, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 113, 2, 2441, 2, 3, 2, 6043, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 1481, 2, 3, 2, 17, 2, 7, 2, 3, 2, 19, 2, 5651, 2, 3, 2, 947, 2, 5, 2, 3, 2, 13, 2, 29, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 0, 2, 3, 2, 43, 2, 0, 2, 3, 2, 53, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 23, 2, 3, 2, 1993, 2, 0, 2, 3, 2, 269, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 29, 2, 83, 2, 3, 2, 5, 2, 7, 2, 3, 2, 569, 2, 11, 2, 3, 2, 13, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_94083247
    · exact prime_94083263
    · exact prime_94083277
    · exact prime_94083329
    · exact prime_94083359
    · exact prime_94083403
    · exact prime_94083443
    · exact prime_94083469
    · exact prime_94083523
    · exact prime_94083529
    · exact prime_94083541
    · exact prime_94083553
  exact certified 94083215 94083589 12 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_1 : Nat.primeCounting' 94083793 = Nat.primeCounting' 94083589 + 13 := by
  let ps : List ℕ := [94083589, 94083607, 94083617, 94083623, 94083629, 94083631, 94083659, 94083697, 94083713, 94083719, 94083739, 94083751, 94083757]
  let ds : List ℕ := [0, 2, 3, 2, 17, 2, 5, 2, 3, 2, 103, 2, 593, 2, 3, 2, 5, 2, 0, 2, 3, 2, 19, 2, 13, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 37, 2, 3, 2, 73, 2, 41, 2, 3, 2, 7, 2, 11, 2, 3, 2, 179, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 11, 2, 1283, 2, 3, 2, 109, 2, 139, 2, 3, 2, 877, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 0, 2, 3, 2, 59, 2, 7, 2, 3, 2, 47, 2, 107, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 151, 2, 3, 2, 5, 2, 6883, 2, 3, 2, 7, 2, 71, 2, 3, 2, 11, 2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 241, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 1049, 2, 17, 2, 3, 2, 2617, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 263, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_94083589
    · exact prime_94083607
    · exact prime_94083617
    · exact prime_94083623
    · exact prime_94083629
    · exact prime_94083631
    · exact prime_94083659
    · exact prime_94083697
    · exact prime_94083713
    · exact prime_94083719
    · exact prime_94083739
    · exact prime_94083751
    · exact prime_94083757
  exact certified 94083589 94083793 13 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_2 : Nat.primeCounting' 94084014 = Nat.primeCounting' 94083793 + 11 := by
  let ps : List ℕ := [94083809, 94083827, 94083841, 94083863, 94083887, 94083893, 94083901, 94083907, 94083943, 94083949, 94083973]
  let ds : List ℕ := [1117, 2, 3, 2, 17, 2, 2459, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 1259, 2, 3, 2, 5, 2, 199, 2, 3, 2, 13, 2, 23, 2, 3, 2, 0, 2, 7, 2, 3, 2, 193, 2, 5, 2, 3, 2, 19, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 31, 2, 3, 2, 7, 2, 29, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 277, 2, 271, 2, 3, 2, 0, 2, 41, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 3083, 2, 7, 2, 3, 2, 29, 2, 1213, 2, 3, 2, 107, 2, 5, 2, 3, 2, 389, 2, 1429, 2, 3, 2, 5, 2, 59, 2, 3, 2, 7, 2, 0, 2, 3, 2, 89, 2, 0, 2, 3, 2, 19, 2, 5, 2, 3, 2, 167, 2, 23, 2, 3, 2, 5, 2, 17, 2, 3, 2, 41, 2, 0, 2, 3, 2, 13, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3, 2, 23, 2, 227, 2, 3, 2, 67]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_94083809
    · exact prime_94083827
    · exact prime_94083841
    · exact prime_94083863
    · exact prime_94083887
    · exact prime_94083893
    · exact prime_94083901
    · exact prime_94083907
    · exact prime_94083943
    · exact prime_94083949
    · exact prime_94083973
  exact certified 94083793 94084014 11 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_3 : Nat.primeCounting' 94084201 = Nat.primeCounting' 94084014 + 9 := by
  let ps : List ℕ := [94084019, 94084027, 94084049, 94084051, 94084073, 94084093, 94084121, 94084153, 94084157]
  let ds : List ℕ := [2, 5, 2, 3, 2, 0, 2, 61, 2, 3, 2, 5, 2, 0, 2, 3, 2, 311, 2, 29, 2, 3, 2, 2377, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 641, 2, 3, 2, 1597, 2, 53, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 73, 2, 7, 2, 3, 2, 5, 2, 251, 2, 3, 2, 29, 2, 0, 2, 3, 2, 379, 2, 23, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 191, 2, 3, 2, 0, 2, 7, 2, 3, 2, 2713, 2, 43, 2, 3, 2, 11, 2, 5, 2, 3, 2, 113, 2, 307, 2, 3, 2, 5, 2, 67, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 31, 2, 5, 2, 3, 2, 53, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, 7951, 2, 3, 2, 4973, 2, 2347, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_94084019
    · exact prime_94084027
    · exact prime_94084049
    · exact prime_94084051
    · exact prime_94084073
    · exact prime_94084093
    · exact prime_94084121
    · exact prime_94084153
    · exact prime_94084157
  exact certified 94084014 94084201 9 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_4 : Nat.primeCounting' 94084354 = Nat.primeCounting' 94084201 + 11 := by
  let ps : List ℕ := [94084201, 94084213, 94084223, 94084253, 94084259, 94084261, 94084279, 94084297, 94084321, 94084327, 94084337]
  let ds : List ℕ := [0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 41, 2, 19, 2, 3, 2, 0, 2, 5, 2, 3, 2, 37, 2, 241, 2, 3, 2, 5, 2, 13, 2, 3, 2, 571, 2, 11, 2, 3, 2, 1567, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 127, 2, 3, 2, 47, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 23, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 43, 2, 37, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5113, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 79, 2, 3, 2, 181, 2, 5, 2, 3, 2, 31, 2, 107, 2, 3]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_94084201
    · exact prime_94084213
    · exact prime_94084223
    · exact prime_94084253
    · exact prime_94084259
    · exact prime_94084261
    · exact prime_94084279
    · exact prime_94084297
    · exact prime_94084321
    · exact prime_94084327
    · exact prime_94084337
  exact certified 94084201 94084354 11 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_5 : Nat.primeCounting' 94084541 = Nat.primeCounting' 94084354 + 7 := by
  let ps : List ℕ := [94084363, 94084373, 94084391, 94084399, 94084427, 94084489, 94084531]
  let ds : List ℕ := [2, 5, 2, 313, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 179, 2, 3, 2, 0, 2, 5, 2, 3, 2, 8761, 2, 29, 2, 3, 2, 5, 2, 43, 2, 3, 2, 0, 2, 13, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 103, 2, 3, 2, 0, 2, 101, 2, 3, 2, 331, 2, 5, 2, 3, 2, 29, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 2411, 2, 3, 2, 3739, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 1051, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 89, 2, 3821, 2, 3, 2, 7, 2, 0, 2, 3, 2, 173, 2, 5, 2, 3, 2, 191, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 23, 2, 3, 2, 73, 2, 1279, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 823, 2, 3, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_94084363
    · exact prime_94084373
    · exact prime_94084391
    · exact prime_94084399
    · exact prime_94084427
    · exact prime_94084489
    · exact prime_94084531
  exact certified 94084354 94084541 7 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_6 : Nat.primeCounting' 94084660 = Nat.primeCounting' 94084541 + 4 := by
  let ps : List ℕ := [94084577, 94084583, 94084609, 94084643]
  let ds : List ℕ := [557, 2, 7, 2, 3, 2, 547, 2, 13, 2, 3, 2, 47, 2, 5, 2, 3, 2, 23, 2, 19, 2, 3, 2, 5, 2, 83, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 251, 2, 113, 2, 3, 2, 5, 2, 31, 2, 3, 2, 13, 2, 6871, 2, 3, 2, 1033, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 563, 2, 839, 2, 3, 2, 5, 2, 7, 2, 3, 2, 61, 2, 269, 2, 3, 2, 19, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 317, 2, 23, 2, 3, 2, 5, 2, 8669, 2, 3]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact prime_94084577
    · exact prime_94084583
    · exact prime_94084609
    · exact prime_94084643
  exact certified 94084541 94084660 4 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_7 : Nat.primeCounting' 94084728 = Nat.primeCounting' 94084660 + 3 := by
  let ps : List ℕ := [94084687, 94084691, 94084723]
  let ds : List ℕ := [2, 11, 2, 73, 2, 3, 2, 5647, 2, 7, 2, 3, 2, 37, 2, 5, 2, 3, 2, 13, 2, 17, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 6869, 2, 3, 2, 7, 2, 53, 2, 3, 2, 2447, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 3011, 2, 3, 2, 31, 2, 0, 2, 3, 2, 11]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact prime_94084687
    · exact prime_94084691
    · exact prime_94084723
  exact certified 94084660 94084728 3 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_8 : Nat.primeCounting' 94084779 = Nat.primeCounting' 94084728 + 2 := by
  let ps : List ℕ := [94084759, 94084777]
  let ds : List ℕ := [2, 29, 2, 3, 2, 83, 2, 5, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5, 2, 37, 2, 3, 2, 19, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 59, 2, 5, 2, 3, 2, 541, 2, 11, 2, 3, 2, 5, 2, 0, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact prime_94084759
    · exact prime_94084777
  exact certified 94084728 94084779 2 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_9 : Nat.primeCounting' 94084813 = Nat.primeCounting' 94084779 + 2 := by
  let ps : List ℕ := [94084801, 94084811]
  let ds : List ℕ := [3, 2, 7, 2, 13, 2, 3, 2, 29, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2, 647, 2, 0, 2, 3, 2, 5, 2, 449, 2, 3, 2, 0, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact prime_94084801
    · exact prime_94084811
  exact certified 94084779 94084813 2 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_10 : Nat.primeCounting' 94084847 = Nat.primeCounting' 94084813 + 1 := by
  let ps : List ℕ := [94084819]
  let ds : List ℕ := [79, 2, 3, 2, 17, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3023, 2, 263, 2, 3, 2, 5, 2, 7, 2, 3, 2, 463, 2, 769, 2, 3, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_94084819
  exact certified 94084813 94084847 1 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_11 : Nat.primeCounting' 94084864 = Nat.primeCounting' 94084847 + 2 := by
  let ps : List ℕ := [94084847, 94084849]
  let ds : List ℕ := [0, 2, 0, 2, 3, 2, 6427, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact prime_94084847
    · exact prime_94084849
  exact certified 94084847 94084864 2 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_12 : Nat.primeCounting' 94084898 = Nat.primeCounting' 94084864 + 3 := by
  let ps : List ℕ := [94084871, 94084883, 94084891]
  let ds : List ℕ := [2, 5, 2, 6863, 2, 3, 2, 0, 2, 41, 2, 3, 2, 5081, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7793, 2, 0, 2, 3, 2, 5, 2, 6857]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact prime_94084871
    · exact prime_94084883
    · exact prime_94084891
  exact certified 94084864 94084898 3 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_13 : Nat.primeCounting' 94084949 = Nat.primeCounting' 94084898 + 4 := by
  let ps : List ℕ := [94084901, 94084931, 94084933, 94084943]
  let ds : List ℕ := [2, 3, 2, 0, 2, 11, 2, 3, 2, 7, 2, 1933, 2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 0, 2, 0, 2, 3, 2, 293, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact prime_94084901
    · exact prime_94084931
    · exact prime_94084933
    · exact prime_94084943
  exact certified 94084898 94084949 4 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_14 : Nat.primeCounting' 94085017 = Nat.primeCounting' 94084949 + 2 := by
  let ps : List ℕ := [94084957, 94084981]
  let ds : List ℕ := [7, 2, 67, 2, 3, 2, 5, 2, 0, 2, 3, 2, 29, 2, 7, 2, 3, 2, 271, 2, 11, 2, 3, 2, 23, 2, 5, 2, 3, 2, 19, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 107, 2, 3, 2, 61, 2, 59, 2, 3, 2, 3079, 2, 5, 2, 3, 2, 709, 2, 71, 2, 3, 2, 5, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact prime_94084957
    · exact prime_94084981
  exact certified 94084949 94085017 2 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_15 : Nat.primeCounting' 94085051 = Nat.primeCounting' 94085017 + 2 := by
  let ps : List ℕ := [94085027, 94085039]
  let ds : List ℕ := [13, 2, 3, 2, 17, 2, 47, 2, 3, 2, 0, 2, 127, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact prime_94085027
    · exact prime_94085039
  exact certified 94085017 94085051 2 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_16 : Nat.primeCounting' 94085085 = Nat.primeCounting' 94085051 + 5 := by
  let ps : List ℕ := [94085051, 94085059, 94085071, 94085081, 94085083]
  let ds : List ℕ := [0, 2, 97, 2, 3, 2, 11, 2, 0, 2, 3, 2, 787, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 29, 2, 3, 2, 0, 2, 0, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact prime_94085051
    · exact prime_94085059
    · exact prime_94085071
    · exact prime_94085081
    · exact prime_94085083
  exact certified 94085051 94085085 5 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_17 : Nat.primeCounting' 94085170 = Nat.primeCounting' 94085085 + 4 := by
  let ps : List ℕ := [94085113, 94085141, 94085143, 94085149]
  let ds : List ℕ := [3, 2, 509, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 383, 2, 11, 2, 3, 2, 5, 2, 937, 2, 3, 2, 23, 2, 0, 2, 3, 2, 7, 2, 41, 2, 3, 2, 11, 2, 5, 2, 3, 2, 79, 2, 7, 2, 3, 2, 5, 2, 3571, 2, 3, 2, 0, 2, 0, 2, 3, 2, 13, 2, 0, 2, 3, 2, 71, 2, 5, 2, 3, 2, 7, 2, 43, 2, 3, 2, 5, 2, 11, 2, 3]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact prime_94085113
    · exact prime_94085141
    · exact prime_94085143
    · exact prime_94085149
  exact certified 94085085 94085170 4 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_18 : Nat.primeCounting' 94085238 = Nat.primeCounting' 94085170 + 3 := by
  let ps : List ℕ := [94085177, 94085209, 94085213]
  let ds : List ℕ := [2, 269, 2, 7, 2, 3, 2, 0, 2, 4447, 2, 3, 2, 6113, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 4801, 2, 3, 2, 7, 2, 23, 2, 3, 2, 19, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 67, 2, 367, 2, 3, 2, 5, 2, 7219, 2, 3, 2, 83, 2, 11, 2, 3, 2, 101]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact prime_94085177
    · exact prime_94085209
    · exact prime_94085213
  exact certified 94085170 94085238 3 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_19 : Nat.primeCounting' 94085289 = Nat.primeCounting' 94085238 + 1 := by
  let ps : List ℕ := [94085281]
  let ds : List ℕ := [2, 9631, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 223, 2, 191, 2, 3, 2, 2503, 2, 113, 2, 3, 2, 6047, 2, 5, 2, 3, 2, 31, 2, 0, 2, 3, 2, 5, 2, 79, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_94085281
  exact certified 94085238 94085289 1 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_20 : Nat.primeCounting' 94085306 = Nat.primeCounting' 94085289 + 2 := by
  let ps : List ℕ := [94085291, 94085297]
  let ds : List ℕ := [3, 2, 0, 2, 17, 2, 3, 2, 0, 2, 7, 2, 3, 2, 13, 2, 5]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact prime_94085291
    · exact prime_94085297
  exact certified 94085289 94085306 2 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_21 : Nat.primeCounting' 94085340 = Nat.primeCounting' 94085306 + 3 := by
  let ps : List ℕ := [94085311, 94085317, 94085323]
  let ds : List ℕ := [2, 3, 2, 29, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 13, 2, 3, 2, 43, 2, 5, 2, 3, 2, 37]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact prime_94085311
    · exact prime_94085317
    · exact prime_94085323
  exact certified 94085306 94085340 3 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_22 : Nat.primeCounting' 94085391 = Nat.primeCounting' 94085340 + 1 := by
  let ps : List ℕ := [94085389]
  let ds : List ℕ := [2, 7, 2, 3, 2, 5, 2, 139, 2, 3, 2, 4663, 2, 59, 2, 3, 2, 263, 2, 19, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 89, 2, 3, 2, 5, 2, 193, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 0, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_94085389
  exact certified 94085340 94085391 1 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_23 : Nat.primeCounting' 94085408 = Nat.primeCounting' 94085391 + 1 := by
  let ps : List ℕ := [94085401]
  let ds : List ℕ := [3, 2, 73, 2, 5, 2, 3, 2, 47, 2, 0, 2, 3, 2, 5, 2, 13]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_94085401
  exact certified 94085391 94085408 1 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_24 : Nat.primeCounting' 94085425 = Nat.primeCounting' 94085408 + 1 := by
  let ps : List ℕ := [94085417]
  let ds : List ℕ := [2, 3, 2, 7, 2, 37, 2, 3, 2, 0, 2, 43, 2, 3, 2, 1889, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_94085417
  exact certified 94085408 94085425 1 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_25 : Nat.primeCounting' 94085442 = Nat.primeCounting' 94085425 + 0 := by
  let ps : List ℕ := []
  let ds : List ℕ := [5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 71, 2, 3, 2, 53]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.not_mem_nil] at hv
  exact certified 94085425 94085442 0 ps ds primes (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
theorem count17_26 : Nat.primeCounting' 94085732 = Nat.primeCounting' 94085442 + 16 := by
  let ps : List ℕ := [94085461, 94085477, 94085489, 94085491, 94085503, 94085507, 94085513, 94085521, 94085573, 94085597, 94085623, 94085671, 94085683, 94085711, 94085723, 94085731]
  let ds : List ℕ := [2, 179, 2, 3, 2, 41, 2, 7351, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 19, 2, 3, 2, 0, 2, 23, 2, 3, 2, 29, 2, 5, 2, 3, 2, 0, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 421, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 31, 2, 3, 2, 17, 2, 151, 2, 3, 2, 7, 2, 73, 2, 3, 2, 277, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 2719, 2, 3, 2, 37, 2, 11, 2, 3, 2, 5557, 2, 4259, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2, 2393, 2, 3, 2, 5, 2, 19, 2, 3, 2, 43, 2, 7, 2, 3, 2, 0, 2, 17, 2, 3, 2, 79, 2, 5, 2, 3, 2, 313, 2, 41, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 0, 2, 3, 2, 1327, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 109, 2, 13, 2, 3, 2, 5, 2, 503, 2, 3, 2, 11, 2, 53, 2, 3, 2, 29, 2, 103, 2, 3, 2, 7, 2, 5, 2, 3, 2, 443, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 47, 2, 0, 2, 3, 2, 3623, 2, 643, 2, 3, 2, 13, 2, 5, 2, 3, 2, 2137, 2, 17, 2, 3, 2, 5, 2, 59, 2, 3, 2, 0, 2, 31, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 61, 2, 0]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_94085461
    · exact prime_94085477
    · exact prime_94085489
    · exact prime_94085491
    · exact prime_94085503
    · exact prime_94085507
    · exact prime_94085513
    · exact prime_94085521
    · exact prime_94085573
    · exact prime_94085597
    · exact prime_94085623
    · exact prime_94085671
    · exact prime_94085683
    · exact prime_94085711
    · exact prime_94085723
    · exact prime_94085731
  exact certified 94085442 94085732 16 ps ds primes (by decide) (by decide) (by decide)


/-- The forward update in the slope-17 row of R2.H2. -/
def step (a : ℕ) : ℕ :=
  max a (min 1748116320732 (Nat.primeCounting' (17*(a+1322164)-20868473)+1))

theorem jump {a t r b : ℕ} (cut : 17*(a+1322164)-20868473 = t)
    (rank : Nat.primeCounting' t = r) (val : max a (min 1748116320732 (r+1)) = b) :
    step a = b := by
  unfold step
  rw [cut, rank, val]

theorem step_mono : Monotone step := by
  intro a b h
  exact max_le_max h (min_le_min_left _ (Nat.succ_le_succ (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)) _))))


private theorem previous_rank {u v c r s : ℕ} (interval : u = v + c) (anchor : u = r)
    (val : s + c = r) : v = s := by omega

private theorem advance {f : ℕ → ℕ} {t a b c : ℕ} (run : f^[t] a = b)
    (jump : f b = c) : f^[t+1] a = c := by
  rw [Function.iterate_succ_apply', run, jump]

/-- Twenty-six genuine jumps followed by a fixed point. -/
theorem orbit_of_anchor (anchor : Nat.primeCounting 94085731 = 5439846) :
    step^[26] 5439700 = 5439831 ∧ step 5439831 = 5439831 := by
  have ending : Nat.primeCounting' 94085732 = 5439846 := anchor
  have rank26 : Nat.primeCounting' 94085442 = 5439830 := by
    exact previous_rank count17_26 ending (by decide)
  have rank25 : Nat.primeCounting' 94085425 = 5439830 := by
    exact previous_rank count17_25 rank26 (by decide)
  have rank24 : Nat.primeCounting' 94085408 = 5439829 := by
    exact previous_rank count17_24 rank25 (by decide)
  have rank23 : Nat.primeCounting' 94085391 = 5439828 := by
    exact previous_rank count17_23 rank24 (by decide)
  have rank22 : Nat.primeCounting' 94085340 = 5439827 := by
    exact previous_rank count17_22 rank23 (by decide)
  have rank21 : Nat.primeCounting' 94085306 = 5439824 := by
    exact previous_rank count17_21 rank22 (by decide)
  have rank20 : Nat.primeCounting' 94085289 = 5439822 := by
    exact previous_rank count17_20 rank21 (by decide)
  have rank19 : Nat.primeCounting' 94085238 = 5439821 := by
    exact previous_rank count17_19 rank20 (by decide)
  have rank18 : Nat.primeCounting' 94085170 = 5439818 := by
    exact previous_rank count17_18 rank19 (by decide)
  have rank17 : Nat.primeCounting' 94085085 = 5439814 := by
    exact previous_rank count17_17 rank18 (by decide)
  have rank16 : Nat.primeCounting' 94085051 = 5439809 := by
    exact previous_rank count17_16 rank17 (by decide)
  have rank15 : Nat.primeCounting' 94085017 = 5439807 := by
    exact previous_rank count17_15 rank16 (by decide)
  have rank14 : Nat.primeCounting' 94084949 = 5439805 := by
    exact previous_rank count17_14 rank15 (by decide)
  have rank13 : Nat.primeCounting' 94084898 = 5439801 := by
    exact previous_rank count17_13 rank14 (by decide)
  have rank12 : Nat.primeCounting' 94084864 = 5439798 := by
    exact previous_rank count17_12 rank13 (by decide)
  have rank11 : Nat.primeCounting' 94084847 = 5439796 := by
    exact previous_rank count17_11 rank12 (by decide)
  have rank10 : Nat.primeCounting' 94084813 = 5439795 := by
    exact previous_rank count17_10 rank11 (by decide)
  have rank9 : Nat.primeCounting' 94084779 = 5439793 := by
    exact previous_rank count17_9 rank10 (by decide)
  have rank8 : Nat.primeCounting' 94084728 = 5439791 := by
    exact previous_rank count17_8 rank9 (by decide)
  have rank7 : Nat.primeCounting' 94084660 = 5439788 := by
    exact previous_rank count17_7 rank8 (by decide)
  have rank6 : Nat.primeCounting' 94084541 = 5439784 := by
    exact previous_rank count17_6 rank7 (by decide)
  have rank5 : Nat.primeCounting' 94084354 = 5439777 := by
    exact previous_rank count17_5 rank6 (by decide)
  have rank4 : Nat.primeCounting' 94084201 = 5439766 := by
    exact previous_rank count17_4 rank5 (by decide)
  have rank3 : Nat.primeCounting' 94084014 = 5439757 := by
    exact previous_rank count17_3 rank4 (by decide)
  have rank2 : Nat.primeCounting' 94083793 = 5439746 := by
    exact previous_rank count17_2 rank3 (by decide)
  have rank1 : Nat.primeCounting' 94083589 = 5439733 := by
    exact previous_rank count17_1 rank2 (by decide)
  have rank0 : Nat.primeCounting' 94083215 = 5439721 := by
    exact previous_rank count17_0 rank1 (by decide)
  have jump0 : step 5439700 = 5439722 := jump (by decide) rank0 (by decide)
  have jump1 : step 5439722 = 5439734 := jump (by decide) rank1 (by decide)
  have jump2 : step 5439734 = 5439747 := jump (by decide) rank2 (by decide)
  have jump3 : step 5439747 = 5439758 := jump (by decide) rank3 (by decide)
  have jump4 : step 5439758 = 5439767 := jump (by decide) rank4 (by decide)
  have jump5 : step 5439767 = 5439778 := jump (by decide) rank5 (by decide)
  have jump6 : step 5439778 = 5439785 := jump (by decide) rank6 (by decide)
  have jump7 : step 5439785 = 5439789 := jump (by decide) rank7 (by decide)
  have jump8 : step 5439789 = 5439792 := jump (by decide) rank8 (by decide)
  have jump9 : step 5439792 = 5439794 := jump (by decide) rank9 (by decide)
  have jump10 : step 5439794 = 5439796 := jump (by decide) rank10 (by decide)
  have jump11 : step 5439796 = 5439797 := jump (by decide) rank11 (by decide)
  have jump12 : step 5439797 = 5439799 := jump (by decide) rank12 (by decide)
  have jump13 : step 5439799 = 5439802 := jump (by decide) rank13 (by decide)
  have jump14 : step 5439802 = 5439806 := jump (by decide) rank14 (by decide)
  have jump15 : step 5439806 = 5439808 := jump (by decide) rank15 (by decide)
  have jump16 : step 5439808 = 5439810 := jump (by decide) rank16 (by decide)
  have jump17 : step 5439810 = 5439815 := jump (by decide) rank17 (by decide)
  have jump18 : step 5439815 = 5439819 := jump (by decide) rank18 (by decide)
  have jump19 : step 5439819 = 5439822 := jump (by decide) rank19 (by decide)
  have jump20 : step 5439822 = 5439823 := jump (by decide) rank20 (by decide)
  have jump21 : step 5439823 = 5439825 := jump (by decide) rank21 (by decide)
  have jump22 : step 5439825 = 5439828 := jump (by decide) rank22 (by decide)
  have jump23 : step 5439828 = 5439829 := jump (by decide) rank23 (by decide)
  have jump24 : step 5439829 = 5439830 := jump (by decide) rank24 (by decide)
  have jump25 : step 5439830 = 5439831 := jump (by decide) rank25 (by decide)
  have jump26 : step 5439831 = 5439831 := jump (by decide) rank26 (by decide)
  have run0 : step^[0] 5439700 = 5439700 := rfl
  have run1 : step^[1] 5439700 = 5439722 := advance run0 jump0
  have run2 : step^[2] 5439700 = 5439734 := advance run1 jump1
  have run3 : step^[3] 5439700 = 5439747 := advance run2 jump2
  have run4 : step^[4] 5439700 = 5439758 := advance run3 jump3
  have run5 : step^[5] 5439700 = 5439767 := advance run4 jump4
  have run6 : step^[6] 5439700 = 5439778 := advance run5 jump5
  have run7 : step^[7] 5439700 = 5439785 := advance run6 jump6
  have run8 : step^[8] 5439700 = 5439789 := advance run7 jump7
  have run9 : step^[9] 5439700 = 5439792 := advance run8 jump8
  have run10 : step^[10] 5439700 = 5439794 := advance run9 jump9
  have run11 : step^[11] 5439700 = 5439796 := advance run10 jump10
  have run12 : step^[12] 5439700 = 5439797 := advance run11 jump11
  have run13 : step^[13] 5439700 = 5439799 := advance run12 jump12
  have run14 : step^[14] 5439700 = 5439802 := advance run13 jump13
  have run15 : step^[15] 5439700 = 5439806 := advance run14 jump14
  have run16 : step^[16] 5439700 = 5439808 := advance run15 jump15
  have run17 : step^[17] 5439700 = 5439810 := advance run16 jump16
  have run18 : step^[18] 5439700 = 5439815 := advance run17 jump17
  have run19 : step^[19] 5439700 = 5439819 := advance run18 jump18
  have run20 : step^[20] 5439700 = 5439822 := advance run19 jump19
  have run21 : step^[21] 5439700 = 5439823 := advance run20 jump20
  have run22 : step^[22] 5439700 = 5439825 := advance run21 jump21
  have run23 : step^[23] 5439700 = 5439828 := advance run22 jump22
  have run24 : step^[24] 5439700 = 5439829 := advance run23 jump23
  have run25 : step^[25] 5439700 = 5439830 := advance run24 jump24
  have run26 : step^[26] 5439700 = 5439831 := advance run25 jump25
  exact ⟨run26, jump26⟩

/-- A single lower bound reached by step 824 suffices. -/
theorem endpoint_of_lower (anchor : Nat.primeCounting 94085731 = 5439846)
    {j : ℕ} (time : j ≤ 824) (lower : 5439700 ≤ step^[j] 1) :
    step^[850] 1 = 5439831 := by
  obtain ⟨last, fixed⟩ := orbit_of_anchor anchor
  have cmp := (step_mono.iterate 26) lower
  rw [last] at cmp
  have upper : step^[j] 1 ≤ 5439831 := by
    simpa only [Function.iterate_fixed fixed] using
      ((step_mono.iterate j) (show 1 ≤ 5439831 by decide))
  have cap := (step_mono.iterate 26) upper
  rw [Function.iterate_fixed fixed] at cap
  have hit := Nat.le_antisymm cap cmp
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 26 + j ≤ 850 by omega)
  rw [show 850 = d + (26 + j) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, hit, Function.iterate_fixed fixed]

end A247824Slope17
