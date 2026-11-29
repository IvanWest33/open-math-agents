import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

/-! Exact prime counts on the last five intervals of two forward iterations for OEIS A247824. -/

namespace A247824JumpEnds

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

private theorem prime_7621 : Nat.Prime 7621 := by
  apply lucas_primality 7621 (2 : ZMod 7621)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 7621 - 1 = (2*2*3*5*127 : ℕ) := by norm_num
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

private theorem prime_14537 : Nat.Prime 14537 := by
  apply lucas_primality 14537 (3 : ZMod 14537)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 14537 - 1 = (2*2*2*23*79 : ℕ) := by norm_num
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

private theorem prime_21313 : Nat.Prime 21313 := by
  apply lucas_primality 21313 (5 : ZMod 21313)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 21313 - 1 = (2*2*2*2*2*2*3*3*37 : ℕ) := by norm_num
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

private theorem prime_59879 : Nat.Prime 59879 := by
  apply lucas_primality 59879 (14 : ZMod 59879)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 59879 - 1 = (2*7*7*13*47 : ℕ) := by norm_num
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

private theorem prime_87223 : Nat.Prime 87223 := by
  apply lucas_primality 87223 (3 : ZMod 87223)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 87223 - 1 = (2*3*14537 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_14537 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_101957 : Nat.Prime 101957 := by
  apply lucas_primality 101957 (2 : ZMod 101957)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 101957 - 1 = (2*2*71*359 : ℕ) := by norm_num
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

private theorem prime_119759 : Nat.Prime 119759 := by
  apply lucas_primality 119759 (17 : ZMod 119759)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 119759 - 1 = (2*59879 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (h|h)
  all_goals
    have e := eq (by first | exact prime_59879 | norm_num1) h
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

private theorem prime_1676621 : Nat.Prime 1676621 := by
  apply lucas_primality 1676621 (3 : ZMod 1676621)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 1676621 - 1 = (2*2*5*11*7621 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_7621 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_2514931 : Nat.Prime 2514931 := by
  apply lucas_primality 2514931 (11 : ZMod 2514931)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 2514931 - 1 = (2*3*5*11*7621 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_7621 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_30179159 : Nat.Prime 30179159 := by
  apply lucas_primality 30179159 (17 : ZMod 30179159)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 30179159 - 1 = (2*173*87223 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((h|h)|h)
  all_goals
    have e := eq (by first | exact prime_87223 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_30179173 : Nat.Prime 30179173 := by
  apply lucas_primality 30179173 (7 : ZMod 30179173)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 30179173 - 1 = (2*2*3*2514931 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_2514931 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_30179179 : Nat.Prime 30179179 := by
  apply lucas_primality 30179179 (3 : ZMod 30179179)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 30179179 - 1 = (2*3*3*1676621 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((h|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_1676621 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_30179209 : Nat.Prime 30179209 := by
  apply lucas_primality 30179209 (13 : ZMod 30179209)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 30179209 - 1 = (2*2*2*3*59*21313 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_21313 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_30179269 : Nat.Prime 30179269 := by
  apply lucas_primality 30179269 (6 : ZMod 30179269)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 30179269 - 1 = (2*2*3*3*7*119759 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with (((((h|h)|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_119759 | norm_num1) h
    subst r
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

private theorem prime_30179273 : Nat.Prime 30179273 := by
  apply lucas_primality 30179273 (3 : ZMod 30179273)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro r hr hd
  have fac : 30179273 - 1 = (2*2*2*37*101957 : ℕ) := by norm_num
  rw [fac] at hd
  simp only [hr.dvd_mul] at hd
  have eq {d : ℕ} (p : d.Prime) (h : r ∣ d) : r = d :=
    ((Nat.dvd_prime p).mp h).resolve_left hr.ne_one
  rcases hd with ((((h|h)|h)|h)|h)
  all_goals
    have e := eq (by first | exact prime_101957 | norm_num1) h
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

theorem count16_0 : Nat.primeCounting' 30179207 = Nat.primeCounting' 30179159 + 3 := by
  let ps : List ℕ := [30179159, 30179173, 30179179]
  let ds : List ℕ := [0, 2, 37, 2, 3, 2, 5, 2, 1549, 2, 3, 2, 11, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 1103, 2, 5, 2, 3, 2, 71, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 13, 2, 1511, 2, 3, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact prime_30179159
    · exact prime_30179173
    · exact prime_30179179
  exact certified 30179159 30179207 3 ps ds primes (by decide) (by decide) (by decide)

theorem count16_1 : Nat.primeCounting' 30179255 = Nat.primeCounting' 30179207 + 1 := by
  let ps : List ℕ := [30179209]
  let ds : List ℕ := [53, 2, 0, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 179, 2, 3, 2, 5, 2, 13, 2, 3, 2, 1709, 2, 7, 2, 3, 2, 11, 2, 19, 2, 3, 2, 23, 2, 5, 2, 3, 2, 43, 2, 383, 2, 3, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_30179209
  exact certified 30179207 30179255 1 ps ds primes (by decide) (by decide) (by decide)

theorem count16_2 : Nat.primeCounting' 30179271 = Nat.primeCounting' 30179255 + 1 := by
  let ps : List ℕ := [30179269]
  let ds : List ℕ := [5, 2, 4831, 2, 3, 2, 7, 2, 139, 2, 3, 2, 17, 2, 0, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_30179269
  exact certified 30179255 30179271 1 ps ds primes (by decide) (by decide) (by decide)

theorem count16_3 : Nat.primeCounting' 30179287 = Nat.primeCounting' 30179271 + 1 := by
  let ps : List ℕ := [30179273]
  let ds : List ℕ := [3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_30179273
  exact certified 30179271 30179287 1 ps ds primes (by decide) (by decide) (by decide)

theorem count16_4 : Nat.primeCounting' 30179303 = Nat.primeCounting' 30179287 + 0 := by
  let ps : List ℕ := []
  let ds : List ℕ := [163, 2, 3, 2, 3671, 2, 293, 2, 3, 2, 1301, 2, 1129, 2, 3, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.not_mem_nil] at hv
  exact certified 30179287 30179303 0 ps ds primes (by decide) (by decide) (by decide)

theorem count17_0 : Nat.primeCounting' 94085340 = Nat.primeCounting' 94085306 + 3 := by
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

theorem count17_1 : Nat.primeCounting' 94085391 = Nat.primeCounting' 94085340 + 1 := by
  let ps : List ℕ := [94085389]
  let ds : List ℕ := [2, 7, 2, 3, 2, 5, 2, 139, 2, 3, 2, 4663, 2, 59, 2, 3, 2, 263, 2, 19, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 89, 2, 3, 2, 5, 2, 193, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 0, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_94085389
  exact certified 94085340 94085391 1 ps ds primes (by decide) (by decide) (by decide)

theorem count17_2 : Nat.primeCounting' 94085408 = Nat.primeCounting' 94085391 + 1 := by
  let ps : List ℕ := [94085401]
  let ds : List ℕ := [3, 2, 73, 2, 5, 2, 3, 2, 47, 2, 0, 2, 3, 2, 5, 2, 13]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_94085401
  exact certified 94085391 94085408 1 ps ds primes (by decide) (by decide) (by decide)

theorem count17_3 : Nat.primeCounting' 94085425 = Nat.primeCounting' 94085408 + 1 := by
  let ps : List ℕ := [94085417]
  let ds : List ℕ := [2, 3, 2, 7, 2, 37, 2, 3, 2, 0, 2, 43, 2, 3, 2, 1889, 2]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst v
    exact prime_94085417
  exact certified 94085408 94085425 1 ps ds primes (by decide) (by decide) (by decide)

theorem count17_4 : Nat.primeCounting' 94085442 = Nat.primeCounting' 94085425 + 0 := by
  let ps : List ℕ := []
  let ds : List ℕ := [5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 71, 2, 3, 2, 53]
  have primes : ∀ v ∈ ps, Nat.Prime v := by
    intro v hv
    simp only [ps, List.not_mem_nil] at hv
  exact certified 94085425 94085442 0 ps ds primes (by decide) (by decide) (by decide)


/-- The forward map in OeisA247824.conjecture_2.R2.H2. -/
def forward (k a : ℕ) : ℕ :=
  max a (min 1748116320732 (Nat.primeCounting' (k*(a+1322164)-20868473)+1))

private theorem forward_of_rank (k a x v b : ℕ)
    (hx : k*(a+1322164)-20868473 = x) (h : Nat.primeCounting' x = v)
    (hb : max a (min 1748116320732 (v+1)) = b) : forward k a = b := by
  unfold forward
  rw [hx, h, hb]

private theorem finish {f : ℕ → ℕ} {l a b : ℕ}
    (initialRun : f^[l] 1 = a) (lastFive : f^[5] a = b) (fixed : f b = b) (hl : l+5 ≤ 850) :
    f^[850] 1 = b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hl
  rw [show 850 = d + (5 + l) by omega, Function.iterate_add_apply, Function.iterate_add_apply,
    initialRun, lastFive, Function.iterate_fixed fixed]

private theorem five {f : ℕ → ℕ} {a b c d e z : ℕ} (ab : f a = b) (bc : f b = c)
    (cd : f c = d) (de : f d = e) (ez : f e = z) : f^[5] a = z := by
  change f (f (f (f (f a)))) = z
  rw [ab, bc, cd, de, ez]

/-- The remaining inputs are one prefix value and one absolute strict prime count. -/
theorem finish16 (prefixRun : (forward 16)^[178] 1 = 1868313)
    (rank0 : Nat.primeCounting' 30179159 = 1868315) :
    (forward 16)^[850] 1 = 1868322 := by
  have rank1 : Nat.primeCounting' 30179207 = 1868318 := by rw [count16_0, rank0]
  have rank2 : Nat.primeCounting' 30179255 = 1868319 := by rw [count16_1, rank1]
  have rank3 : Nat.primeCounting' 30179271 = 1868320 := by rw [count16_2, rank2]
  have rank4 : Nat.primeCounting' 30179287 = 1868321 := by rw [count16_3, rank3]
  have rank5 : Nat.primeCounting' 30179303 = 1868321 := by rw [count16_4, rank4]
  have jump0 := forward_of_rank 16 1868313 30179159 1868315 1868316 (by decide) rank0 (by decide)
  have jump1 := forward_of_rank 16 1868316 30179207 1868318 1868319 (by decide) rank1 (by decide)
  have jump2 := forward_of_rank 16 1868319 30179255 1868319 1868320 (by decide) rank2 (by decide)
  have jump3 := forward_of_rank 16 1868320 30179271 1868320 1868321 (by decide) rank3 (by decide)
  have jump4 := forward_of_rank 16 1868321 30179287 1868321 1868322 (by decide) rank4 (by decide)
  have jump5 := forward_of_rank 16 1868322 30179303 1868321 1868322 (by decide) rank5 (by decide)
  exact finish prefixRun (five jump0 jump1 jump2 jump3 jump4) jump5 (by decide)

/-- The remaining inputs are one prefix value and one absolute strict prime count. -/
theorem finish17 (prefixRun : (forward 17)^[164] 1 = 5439823)
    (rank0 : Nat.primeCounting' 94085306 = 5439824) :
    (forward 17)^[850] 1 = 5439831 := by
  have rank1 : Nat.primeCounting' 94085340 = 5439827 := by rw [count17_0, rank0]
  have rank2 : Nat.primeCounting' 94085391 = 5439828 := by rw [count17_1, rank1]
  have rank3 : Nat.primeCounting' 94085408 = 5439829 := by rw [count17_2, rank2]
  have rank4 : Nat.primeCounting' 94085425 = 5439830 := by rw [count17_3, rank3]
  have rank5 : Nat.primeCounting' 94085442 = 5439830 := by rw [count17_4, rank4]
  have jump0 := forward_of_rank 17 5439823 94085306 5439824 5439825 (by decide) rank0 (by decide)
  have jump1 := forward_of_rank 17 5439825 94085340 5439827 5439828 (by decide) rank1 (by decide)
  have jump2 := forward_of_rank 17 5439828 94085391 5439828 5439829 (by decide) rank2 (by decide)
  have jump3 := forward_of_rank 17 5439829 94085408 5439829 5439830 (by decide) rank3 (by decide)
  have jump4 := forward_of_rank 17 5439830 94085425 5439830 5439831 (by decide) rank4 (by decide)
  have jump5 := forward_of_rank 17 5439831 94085442 5439830 5439831 (by decide) rank5 (by decide)
  exact finish prefixRun (five jump0 jump1 jump2 jump3 jump4) jump5 (by decide)

end A247824JumpEnds
