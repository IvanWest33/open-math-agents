import QuickLists

/-! Extend the verified table ending at 1917 to 4000. On this interval
primality is equivalent to coprimality with 64!, since 65 squared exceeds 4000. -/
namespace A247824Primes4000
open A247824PrimeLists

private def test (x : ℕ) : Bool := x.gcd (Nat.factorial 64) == 1
private theorem test_spec {x : ℕ} (lo : 64 < x) (hi : x ≤ 4000) :
    test x = true ↔ x.Prime := by
  rw [test, beq_iff_eq]
  constructor
  · intro cop
    by_contra bad
    have pr := Nat.minFac_prime (n:=x) (by omega)
    have sq := Nat.minFac_sq_le_self (n:=x) (by omega) bad
    have ub : x.minFac ≤ 64 := by
      by_contra! large
      nlinarith [Nat.mul_le_mul large large]
    have dv := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial pr.pos ub)
    rw [cop] at dv
    exact pr.not_dvd_one dv
  · intro pr
    exact pr.coprime_factorial_of_lt lo

private def segment (a k : ℕ) := ((List.range' a k).filter test).reverse

private theorem extend {a k : ℕ} {prev add : List ℕ} (lo : 64 < a) (hi : a+k ≤ 4001)
    (old : ((List.range a).filter (fun x => decide x.Prime)).reverse = prev)
    (extra : segment a k = add) :
    ((List.range (a+k)).filter (fun x => decide x.Prime)).reverse = add ++ prev := by
  have h : (List.range' a k).filter (fun x => decide x.Prime) = (List.range' a k).filter test := by
    apply List.filter_congr
    intro x hx
    obtain ⟨left,right⟩ := List.mem_range'.mp hx
    have iff := test_spec (x:=x) (by omega) (by omega)
    by_cases hp : x.Prime
    · simp [hp,iff.mpr hp]
    · have no : test x = false := Bool.eq_false_iff.mpr (fun t => hp (iff.mp t))
      simp [hp,no]
  rw [List.range_eq_range', ← List.range'_append_1, List.filter_append, List.reverse_append]
  simpa only [Nat.zero_add, ← List.range_eq_range', h, segment, old] using
    congrArg (fun l => l ++ prev) extra

def full301 : List ℕ := [1993, 1987, 1979, 1973, 1951, 1949, 1933, 1931] ++ ps293
theorem listTo301 : ((List.range 1997).filter (fun x => decide x.Prime)).reverse = full301 :=
  extend (a:=1918) (k:=79) (add:=[1993, 1987, 1979, 1973, 1951, 1949, 1933, 1931]) (by decide) (by decide) list1917 (by decide +kernel)

def full309 : List ℕ := [2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997] ++ full301
theorem listTo309 : ((List.range 2053).filter (fun x => decide x.Prime)).reverse = full309 :=
  extend (a:=1997) (k:=56) (add:=[2039, 2029, 2027, 2017, 2011, 2003, 1999, 1997]) (by decide) (by decide) listTo301 (by decide +kernel)

def full317 : List ℕ := [2099, 2089, 2087, 2083, 2081, 2069, 2063, 2053] ++ full309
theorem listTo317 : ((List.range 2111).filter (fun x => decide x.Prime)).reverse = full317 :=
  extend (a:=2053) (k:=58) (add:=[2099, 2089, 2087, 2083, 2081, 2069, 2063, 2053]) (by decide) (by decide) listTo309 (by decide +kernel)

def full325 : List ℕ := [2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111] ++ full317
theorem listTo325 : ((List.range 2161).filter (fun x => decide x.Prime)).reverse = full325 :=
  extend (a:=2111) (k:=50) (add:=[2153, 2143, 2141, 2137, 2131, 2129, 2113, 2111]) (by decide) (by decide) listTo317 (by decide +kernel)

def full333 : List ℕ := [2239, 2237, 2221, 2213, 2207, 2203, 2179, 2161] ++ full325
theorem listTo333 : ((List.range 2243).filter (fun x => decide x.Prime)).reverse = full333 :=
  extend (a:=2161) (k:=82) (add:=[2239, 2237, 2221, 2213, 2207, 2203, 2179, 2161]) (by decide) (by decide) listTo325 (by decide +kernel)

def full341 : List ℕ := [2293, 2287, 2281, 2273, 2269, 2267, 2251, 2243] ++ full333
theorem listTo341 : ((List.range 2297).filter (fun x => decide x.Prime)).reverse = full341 :=
  extend (a:=2243) (k:=54) (add:=[2293, 2287, 2281, 2273, 2269, 2267, 2251, 2243]) (by decide) (by decide) listTo333 (by decide +kernel)

def full349 : List ℕ := [2351, 2347, 2341, 2339, 2333, 2311, 2309, 2297] ++ full341
theorem listTo349 : ((List.range 2357).filter (fun x => decide x.Prime)).reverse = full349 :=
  extend (a:=2297) (k:=60) (add:=[2351, 2347, 2341, 2339, 2333, 2311, 2309, 2297]) (by decide) (by decide) listTo341 (by decide +kernel)

def full357 : List ℕ := [2399, 2393, 2389, 2383, 2381, 2377, 2371, 2357] ++ full349
theorem listTo357 : ((List.range 2411).filter (fun x => decide x.Prime)).reverse = full357 :=
  extend (a:=2357) (k:=54) (add:=[2399, 2393, 2389, 2383, 2381, 2377, 2371, 2357]) (by decide) (by decide) listTo349 (by decide +kernel)

def full365 : List ℕ := [2467, 2459, 2447, 2441, 2437, 2423, 2417, 2411] ++ full357
theorem listTo365 : ((List.range 2473).filter (fun x => decide x.Prime)).reverse = full365 :=
  extend (a:=2411) (k:=62) (add:=[2467, 2459, 2447, 2441, 2437, 2423, 2417, 2411]) (by decide) (by decide) listTo357 (by decide +kernel)

def full373 : List ℕ := [2549, 2543, 2539, 2531, 2521, 2503, 2477, 2473] ++ full365
theorem listTo373 : ((List.range 2551).filter (fun x => decide x.Prime)).reverse = full373 :=
  extend (a:=2473) (k:=78) (add:=[2549, 2543, 2539, 2531, 2521, 2503, 2477, 2473]) (by decide) (by decide) listTo365 (by decide +kernel)

def full381 : List ℕ := [2621, 2617, 2609, 2593, 2591, 2579, 2557, 2551] ++ full373
theorem listTo381 : ((List.range 2633).filter (fun x => decide x.Prime)).reverse = full381 :=
  extend (a:=2551) (k:=82) (add:=[2621, 2617, 2609, 2593, 2591, 2579, 2557, 2551]) (by decide) (by decide) listTo373 (by decide +kernel)

def full389 : List ℕ := [2683, 2677, 2671, 2663, 2659, 2657, 2647, 2633] ++ full381
theorem listTo389 : ((List.range 2687).filter (fun x => decide x.Prime)).reverse = full389 :=
  extend (a:=2633) (k:=54) (add:=[2683, 2677, 2671, 2663, 2659, 2657, 2647, 2633]) (by decide) (by decide) listTo381 (by decide +kernel)

def full397 : List ℕ := [2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687] ++ full389
theorem listTo397 : ((List.range 2729).filter (fun x => decide x.Prime)).reverse = full397 :=
  extend (a:=2687) (k:=42) (add:=[2719, 2713, 2711, 2707, 2699, 2693, 2689, 2687]) (by decide) (by decide) listTo389 (by decide +kernel)

def full405 : List ℕ := [2789, 2777, 2767, 2753, 2749, 2741, 2731, 2729] ++ full397
theorem listTo405 : ((List.range 2791).filter (fun x => decide x.Prime)).reverse = full405 :=
  extend (a:=2729) (k:=62) (add:=[2789, 2777, 2767, 2753, 2749, 2741, 2731, 2729]) (by decide) (by decide) listTo397 (by decide +kernel)

def full413 : List ℕ := [2843, 2837, 2833, 2819, 2803, 2801, 2797, 2791] ++ full405
theorem listTo413 : ((List.range 2851).filter (fun x => decide x.Prime)).reverse = full413 :=
  extend (a:=2791) (k:=60) (add:=[2843, 2837, 2833, 2819, 2803, 2801, 2797, 2791]) (by decide) (by decide) listTo405 (by decide +kernel)

def full421 : List ℕ := [2909, 2903, 2897, 2887, 2879, 2861, 2857, 2851] ++ full413
theorem listTo421 : ((List.range 2917).filter (fun x => decide x.Prime)).reverse = full421 :=
  extend (a:=2851) (k:=66) (add:=[2909, 2903, 2897, 2887, 2879, 2861, 2857, 2851]) (by decide) (by decide) listTo413 (by decide +kernel)

def full429 : List ℕ := [2971, 2969, 2963, 2957, 2953, 2939, 2927, 2917] ++ full421
theorem listTo429 : ((List.range 2999).filter (fun x => decide x.Prime)).reverse = full429 :=
  extend (a:=2917) (k:=82) (add:=[2971, 2969, 2963, 2957, 2953, 2939, 2927, 2917]) (by decide) (by decide) listTo421 (by decide +kernel)

def full437 : List ℕ := [3049, 3041, 3037, 3023, 3019, 3011, 3001, 2999] ++ full429
theorem listTo437 : ((List.range 3061).filter (fun x => decide x.Prime)).reverse = full437 :=
  extend (a:=2999) (k:=62) (add:=[3049, 3041, 3037, 3023, 3019, 3011, 3001, 2999]) (by decide) (by decide) listTo429 (by decide +kernel)

def full445 : List ℕ := [3121, 3119, 3109, 3089, 3083, 3079, 3067, 3061] ++ full437
theorem listTo445 : ((List.range 3137).filter (fun x => decide x.Prime)).reverse = full445 :=
  extend (a:=3061) (k:=76) (add:=[3121, 3119, 3109, 3089, 3083, 3079, 3067, 3061]) (by decide) (by decide) listTo437 (by decide +kernel)

def full453 : List ℕ := [3203, 3191, 3187, 3181, 3169, 3167, 3163, 3137] ++ full445
theorem listTo453 : ((List.range 3209).filter (fun x => decide x.Prime)).reverse = full453 :=
  extend (a:=3137) (k:=72) (add:=[3203, 3191, 3187, 3181, 3169, 3167, 3163, 3137]) (by decide) (by decide) listTo445 (by decide +kernel)

def full461 : List ℕ := [3259, 3257, 3253, 3251, 3229, 3221, 3217, 3209] ++ full453
theorem listTo461 : ((List.range 3271).filter (fun x => decide x.Prime)).reverse = full461 :=
  extend (a:=3209) (k:=62) (add:=[3259, 3257, 3253, 3251, 3229, 3221, 3217, 3209]) (by decide) (by decide) listTo453 (by decide +kernel)

def full469 : List ℕ := [3329, 3323, 3319, 3313, 3307, 3301, 3299, 3271] ++ full461
theorem listTo469 : ((List.range 3331).filter (fun x => decide x.Prime)).reverse = full469 :=
  extend (a:=3271) (k:=60) (add:=[3329, 3323, 3319, 3313, 3307, 3301, 3299, 3271]) (by decide) (by decide) listTo461 (by decide +kernel)

def full477 : List ℕ := [3389, 3373, 3371, 3361, 3359, 3347, 3343, 3331] ++ full469
theorem listTo477 : ((List.range 3391).filter (fun x => decide x.Prime)).reverse = full477 :=
  extend (a:=3331) (k:=60) (add:=[3389, 3373, 3371, 3361, 3359, 3347, 3343, 3331]) (by decide) (by decide) listTo469 (by decide +kernel)

def full485 : List ℕ := [3463, 3461, 3457, 3449, 3433, 3413, 3407, 3391] ++ full477
theorem listTo485 : ((List.range 3467).filter (fun x => decide x.Prime)).reverse = full485 :=
  extend (a:=3391) (k:=76) (add:=[3463, 3461, 3457, 3449, 3433, 3413, 3407, 3391]) (by decide) (by decide) listTo477 (by decide +kernel)

def full493 : List ℕ := [3529, 3527, 3517, 3511, 3499, 3491, 3469, 3467] ++ full485
theorem listTo493 : ((List.range 3533).filter (fun x => decide x.Prime)).reverse = full493 :=
  extend (a:=3467) (k:=66) (add:=[3529, 3527, 3517, 3511, 3499, 3491, 3469, 3467]) (by decide) (by decide) listTo485 (by decide +kernel)

def full501 : List ℕ := [3581, 3571, 3559, 3557, 3547, 3541, 3539, 3533] ++ full493
theorem listTo501 : ((List.range 3583).filter (fun x => decide x.Prime)).reverse = full501 :=
  extend (a:=3533) (k:=50) (add:=[3581, 3571, 3559, 3557, 3547, 3541, 3539, 3533]) (by decide) (by decide) listTo493 (by decide +kernel)

def full509 : List ℕ := [3637, 3631, 3623, 3617, 3613, 3607, 3593, 3583] ++ full501
theorem listTo509 : ((List.range 3643).filter (fun x => decide x.Prime)).reverse = full509 :=
  extend (a:=3583) (k:=60) (add:=[3637, 3631, 3623, 3617, 3613, 3607, 3593, 3583]) (by decide) (by decide) listTo501 (by decide +kernel)

def full517 : List ℕ := [3701, 3697, 3691, 3677, 3673, 3671, 3659, 3643] ++ full509
theorem listTo517 : ((List.range 3709).filter (fun x => decide x.Prime)).reverse = full517 :=
  extend (a:=3643) (k:=66) (add:=[3701, 3697, 3691, 3677, 3673, 3671, 3659, 3643]) (by decide) (by decide) listTo509 (by decide +kernel)

def full525 : List ℕ := [3769, 3767, 3761, 3739, 3733, 3727, 3719, 3709] ++ full517
theorem listTo525 : ((List.range 3779).filter (fun x => decide x.Prime)).reverse = full525 :=
  extend (a:=3709) (k:=70) (add:=[3769, 3767, 3761, 3739, 3733, 3727, 3719, 3709]) (by decide) (by decide) listTo517 (by decide +kernel)

def full533 : List ℕ := [3847, 3833, 3823, 3821, 3803, 3797, 3793, 3779] ++ full525
theorem listTo533 : ((List.range 3851).filter (fun x => decide x.Prime)).reverse = full533 :=
  extend (a:=3779) (k:=72) (add:=[3847, 3833, 3823, 3821, 3803, 3797, 3793, 3779]) (by decide) (by decide) listTo525 (by decide +kernel)

def full541 : List ℕ := [3911, 3907, 3889, 3881, 3877, 3863, 3853, 3851] ++ full533
theorem listTo541 : ((List.range 3917).filter (fun x => decide x.Prime)).reverse = full541 :=
  extend (a:=3851) (k:=66) (add:=[3911, 3907, 3889, 3881, 3877, 3863, 3853, 3851]) (by decide) (by decide) listTo533 (by decide +kernel)

def full549 : List ℕ := [3967, 3947, 3943, 3931, 3929, 3923, 3919, 3917] ++ full541
theorem listTo549 : ((List.range 3989).filter (fun x => decide x.Prime)).reverse = full549 :=
  extend (a:=3917) (k:=72) (add:=[3967, 3947, 3943, 3931, 3929, 3923, 3919, 3917]) (by decide) (by decide) listTo541 (by decide +kernel)

def full550 : List ℕ := [3989] ++ full549
theorem listTo550 : ((List.range 4001).filter (fun x => decide x.Prime)).reverse = full550 :=
  extend (a:=3989) (k:=12) (add:=[3989]) (by decide) (by decide) listTo549 (by decide +kernel)

end A247824Primes4000
