import ForwardPrefix
import Count1173174
import Count1742022
import Count2382790
import Count3088102
import Count6060852
import Count8693081
import Count11524125
import Count14507166

namespace A247824Forward

private theorem at_rank {k a t r b : ℕ}
    (cut : k*(a+1322164)-20868473 = t+1) (count : Nat.primeCounting t = r)
    (val : max a (min 1748116320732 (r+1)) = b) : step k a = b := by
  change Nat.primeCounting' (t+1) = r at count
  unfold step
  rw [cut,count,val]


private theorem advance {f : ℕ → ℕ} {j a b c : ℕ}
    (h : f^[j] a = b) (n : f b = c) : f^[j+1] a = c := by
  rw [Function.iterate_succ_apply', h, n]

theorem run16_3 : (step 16)^[3] 1 = 90992 :=
  advance (f:=step 16) (j:=2) (a:=1) (b:=55439) (c:=90992) two16
    (at_rank (k:=16) (a:=55439) (t:=1173174) (r:=90991) (b:=90992)
      (by decide) A247824Certificate1173174.rank (by decide))

theorem run16_4 : (step 16)^[4] 1 = 131040 :=
  advance (f:=step 16) (j:=3) (a:=1) (b:=90992) (c:=131040) run16_3
    (at_rank (k:=16) (a:=90992) (t:=1742022) (r:=131039) (b:=131040)
      (by decide) A247824Certificate1742022.rank (by decide))

theorem run16_5 : (step 16)^[5] 1 = 175122 :=
  advance (f:=step 16) (j:=4) (a:=1) (b:=131040) (c:=175122) run16_4
    (at_rank (k:=16) (a:=131040) (t:=2382790) (r:=175121) (b:=175122)
      (by decide) A247824Certificate2382790.rank (by decide))

theorem run16_6 : (step 16)^[6] 1 = 222705 :=
  advance (f:=step 16) (j:=5) (a:=1) (b:=175122) (c:=222705) run16_5
    (at_rank (k:=16) (a:=175122) (t:=3088102) (r:=222704) (b:=222705)
      (by decide) A247824Certificate3088102.rank (by decide))

theorem run17_3 : (step 17)^[3] 1 = 416751 :=
  advance (f:=step 17) (j:=2) (a:=1) (b:=261914) (c:=416751) two17
    (at_rank (k:=17) (a:=261914) (t:=6060852) (r:=416750) (b:=416751)
      (by decide) A247824Certificate6060852.rank (by decide))

theorem run17_4 : (step 17)^[4] 1 = 583283 :=
  advance (f:=step 17) (j:=3) (a:=1) (b:=416751) (c:=583283) run17_3
    (at_rank (k:=17) (a:=416751) (t:=8693081) (r:=583282) (b:=583283)
      (by decide) A247824Certificate8693081.rank (by decide))

theorem run17_5 : (step 17)^[5] 1 = 758756 :=
  advance (f:=step 17) (j:=4) (a:=1) (b:=583283) (c:=758756) run17_4
    (at_rank (k:=17) (a:=583283) (t:=11524125) (r:=758755) (b:=758756)
      (by decide) A247824Certificate11524125.rank (by decide))

theorem run17_6 : (step 17)^[6] 1 = 940897 :=
  advance (f:=step 17) (j:=5) (a:=1) (b:=758756) (c:=940897) run17_5
    (at_rank (k:=17) (a:=758756) (t:=14507166) (r:=940896) (b:=940897)
      (by decide) A247824Certificate14507166.rank (by decide))


theorem resumeSix17 {j : ℕ} : (step 17)^[j+6] 1 = (step 17)^[j] 940897 := by
  exact (Function.iterate_add_apply (step 17) j 6 1).trans (congrArg ((step 17)^[j]) run17_6)

theorem lowerSix17 {k j : ℕ} (hk : 17 ≤ k) (hj : 6 ≤ j) : 940897 ≤ (step k)^[j] 1 := by
  calc
    940897 = (step 17)^[6] 1 := run17_6.symm
    _ ≤ (step k)^[6] 1 := slope_mono hk 6
    _ ≤ _ := time_mono k hj

end A247824Forward
