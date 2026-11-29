import LegendreBlocks
import Primes4000

namespace A247824Certificate8693081
open A247824Legendre A247824PrimeLists A247824Primes4000
private theorem r0 : phi ps0 8693081 = 8693081 := rfl

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 8693081 = 1486727 :=
  checkedBlock (x:=8693081) (ps:=ps0) (all:=ps8) (start:=8693081) (finish:=1486727)
    [2, 3, 5, 7, 11, 13, 17, 19] rfl r0 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 8693081 = 1182848 :=
  checkedBlock (x:=8693081) (ps:=ps8) (all:=ps16) (start:=1486727) (finish:=1182848)
    [23, 29, 31, 37, 41, 43, 47, 53] rfl r8 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 8693081 = 1057032 :=
  checkedBlock (x:=8693081) (ps:=ps16) (all:=ps24) (start:=1182848) (finish:=1057032)
    [59, 61, 67, 71, 73, 79, 83, 89] rfl r16 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 8693081 = 984416 :=
  checkedBlock (x:=8693081) (ps:=ps24) (all:=ps32) (start:=1057032) (finish:=984416)
    [97, 101, 103, 107, 109, 113, 127, 131] rfl r24 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 8693081 = 936268 :=
  checkedBlock (x:=8693081) (ps:=ps32) (all:=ps40) (start:=984416) (finish:=936268)
    [137, 139, 149, 151, 157, 163, 167, 173] rfl r32 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 8693081 = 899521 :=
  checkedBlock (x:=8693081) (ps:=ps40) (all:=ps48) (start:=936268) (finish:=899521)
    [179, 181, 191, 193, 197, 199, 211, 223] rfl r40 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 8693081 = 869369 :=
  checkedBlock (x:=8693081) (ps:=ps48) (all:=ps56) (start:=899521) (finish:=869369)
    [227, 229, 233, 239, 241, 251, 257, 263] rfl r48 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 8693081 = 843548 :=
  checkedBlock (x:=8693081) (ps:=ps56) (all:=ps64) (start:=869369) (finish:=843548)
    [269, 271, 277, 281, 283, 293, 307, 311] rfl r56 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 8693081 = 821387 :=
  checkedBlock (x:=8693081) (ps:=ps64) (all:=ps72) (start:=843548) (finish:=821387)
    [313, 317, 331, 337, 347, 349, 353, 359] rfl r64 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 8693081 = 801879 :=
  checkedBlock (x:=8693081) (ps:=ps72) (all:=ps80) (start:=821387) (finish:=801879)
    [367, 373, 379, 383, 389, 397, 401, 409] rfl r72 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 8693081 = 784507 :=
  checkedBlock (x:=8693081) (ps:=ps80) (all:=ps88) (start:=801879) (finish:=784507)
    [419, 421, 431, 433, 439, 443, 449, 457] rfl r80 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 8693081 = 768666 :=
  checkedBlock (x:=8693081) (ps:=ps88) (all:=ps96) (start:=784507) (finish:=768666)
    [461, 463, 467, 479, 487, 491, 499, 503] rfl r88 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 8693081 = 754507 :=
  checkedBlock (x:=8693081) (ps:=ps96) (all:=ps104) (start:=768666) (finish:=754507)
    [509, 521, 523, 541, 547, 557, 563, 569] rfl r96 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 8693081 = 741630 :=
  checkedBlock (x:=8693081) (ps:=ps104) (all:=ps112) (start:=754507) (finish:=741630)
    [571, 577, 587, 593, 599, 601, 607, 613] rfl r104 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 8693081 = 729652 :=
  checkedBlock (x:=8693081) (ps:=ps112) (all:=ps120) (start:=741630) (finish:=729652)
    [617, 619, 631, 641, 643, 647, 653, 659] rfl r112 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 8693081 = 718590 :=
  checkedBlock (x:=8693081) (ps:=ps120) (all:=ps128) (start:=729652) (finish:=718590)
    [661, 673, 677, 683, 691, 701, 709, 719] rfl r120 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 8693081 = 708447 :=
  checkedBlock (x:=8693081) (ps:=ps128) (all:=ps136) (start:=718590) (finish:=708447)
    [727, 733, 739, 743, 751, 757, 761, 769] rfl r128 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 8693081 = 699053 :=
  checkedBlock (x:=8693081) (ps:=ps136) (all:=ps144) (start:=708447) (finish:=699053)
    [773, 787, 797, 809, 811, 821, 823, 827] rfl r136 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r152 : phi ps152 8693081 = 690259 :=
  checkedBlock (x:=8693081) (ps:=ps144) (all:=ps152) (start:=699053) (finish:=690259)
    [829, 839, 853, 857, 859, 863, 877, 881] rfl r144 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r160 : phi ps160 8693081 = 682089 :=
  checkedBlock (x:=8693081) (ps:=ps152) (all:=ps160) (start:=690259) (finish:=682089)
    [883, 887, 907, 911, 919, 929, 937, 941] rfl r152 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r168 : phi ps168 8693081 = 674503 :=
  checkedBlock (x:=8693081) (ps:=ps160) (all:=ps168) (start:=682089) (finish:=674503)
    [947, 953, 967, 971, 977, 983, 991, 997] rfl r160 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r176 : phi ps176 8693081 = 667410 :=
  checkedBlock (x:=8693081) (ps:=ps168) (all:=ps176) (start:=674503) (finish:=667410)
    [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049] rfl r168 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r184 : phi ps184 8693081 = 660707 :=
  checkedBlock (x:=8693081) (ps:=ps176) (all:=ps184) (start:=667410) (finish:=660707)
    [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097] rfl r176 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r192 : phi ps192 8693081 = 654412 :=
  checkedBlock (x:=8693081) (ps:=ps184) (all:=ps192) (start:=660707) (finish:=654412)
    [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163] rfl r184 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r200 : phi ps200 8693081 = 648563 :=
  checkedBlock (x:=8693081) (ps:=ps192) (all:=ps200) (start:=654412) (finish:=648563)
    [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223] rfl r192 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r208 : phi ps208 8693081 = 643062 :=
  checkedBlock (x:=8693081) (ps:=ps200) (all:=ps208) (start:=648563) (finish:=643062)
    [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283] rfl r200 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r216 : phi ps216 8693081 = 637866 :=
  checkedBlock (x:=8693081) (ps:=ps208) (all:=ps216) (start:=643062) (finish:=637866)
    [1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321] rfl r208 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r224 : phi ps224 8693081 = 633060 :=
  checkedBlock (x:=8693081) (ps:=ps216) (all:=ps224) (start:=637866) (finish:=633060)
    [1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423] rfl r216 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r232 : phi ps232 8693081 = 628577 :=
  checkedBlock (x:=8693081) (ps:=ps224) (all:=ps232) (start:=633060) (finish:=628577)
    [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459] rfl r224 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r240 : phi ps240 8693081 = 624319 :=
  checkedBlock (x:=8693081) (ps:=ps232) (all:=ps240) (start:=628577) (finish:=624319)
    [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511] rfl r232 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r248 : phi ps248 8693081 = 620346 :=
  checkedBlock (x:=8693081) (ps:=ps240) (all:=ps248) (start:=624319) (finish:=620346)
    [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571] rfl r240 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r256 : phi ps256 8693081 = 616619 :=
  checkedBlock (x:=8693081) (ps:=ps248) (all:=ps256) (start:=620346) (finish:=616619)
    [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619] rfl r248 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r264 : phi ps264 8693081 = 613108 :=
  checkedBlock (x:=8693081) (ps:=ps256) (all:=ps264) (start:=616619) (finish:=613108)
    [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693] rfl r256 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r272 : phi ps272 8693081 = 609835 :=
  checkedBlock (x:=8693081) (ps:=ps264) (all:=ps272) (start:=613108) (finish:=609835)
    [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747] rfl r264 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r280 : phi ps280 8693081 = 606806 :=
  checkedBlock (x:=8693081) (ps:=ps272) (all:=ps280) (start:=609835) (finish:=606806)
    [1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811] rfl r272 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r288 : phi ps288 8693081 = 604014 :=
  checkedBlock (x:=8693081) (ps:=ps280) (all:=ps288) (start:=606806) (finish:=604014)
    [1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877] rfl r280 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r293 : phi ps293 8693081 = 602362 :=
  checkedBlock (x:=8693081) (ps:=ps288) (all:=ps293) (start:=604014) (finish:=602362)
    [1879, 1889, 1901, 1907, 1913] rfl r288 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r301 : phi full301 8693081 = 599906 :=
  checkedBlock (x:=8693081) (ps:=ps293) (all:=full301) (start:=602362) (finish:=599906)
    [1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993] rfl r293 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r309 : phi full309 8693081 = 597613 :=
  checkedBlock (x:=8693081) (ps:=full301) (all:=full309) (start:=599906) (finish:=597613)
    [1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] rfl r301 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r317 : phi full317 8693081 = 595511 :=
  checkedBlock (x:=8693081) (ps:=full309) (all:=full317) (start:=597613) (finish:=595511)
    [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099] rfl r309 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r325 : phi full325 8693081 = 593575 :=
  checkedBlock (x:=8693081) (ps:=full317) (all:=full325) (start:=595511) (finish:=593575)
    [2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153] rfl r317 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r333 : phi full333 8693081 = 591835 :=
  checkedBlock (x:=8693081) (ps:=full325) (all:=full333) (start:=593575) (finish:=591835)
    [2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239] rfl r325 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r341 : phi full341 8693081 = 590271 :=
  checkedBlock (x:=8693081) (ps:=full333) (all:=full341) (start:=591835) (finish:=590271)
    [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293] rfl r333 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r349 : phi full349 8693081 = 588859 :=
  checkedBlock (x:=8693081) (ps:=full341) (all:=full349) (start:=590271) (finish:=588859)
    [2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351] rfl r341 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r357 : phi full357 8693081 = 587592 :=
  checkedBlock (x:=8693081) (ps:=full349) (all:=full357) (start:=588859) (finish:=587592)
    [2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399] rfl r349 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r365 : phi full365 8693081 = 586480 :=
  checkedBlock (x:=8693081) (ps:=full357) (all:=full365) (start:=587592) (finish:=586480)
    [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467] rfl r357 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r373 : phi full373 8693081 = 585553 :=
  checkedBlock (x:=8693081) (ps:=full365) (all:=full373) (start:=586480) (finish:=585553)
    [2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549] rfl r365 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r381 : phi full381 8693081 = 584779 :=
  checkedBlock (x:=8693081) (ps:=full373) (all:=full381) (start:=585553) (finish:=584779)
    [2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621] rfl r373 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r389 : phi full389 8693081 = 584164 :=
  checkedBlock (x:=8693081) (ps:=full381) (all:=full389) (start:=584779) (finish:=584164)
    [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683] rfl r381 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r397 : phi full397 8693081 = 583659 :=
  checkedBlock (x:=8693081) (ps:=full389) (all:=full397) (start:=584164) (finish:=583659)
    [2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719] rfl r389 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r405 : phi full405 8693081 = 583280 :=
  checkedBlock (x:=8693081) (ps:=full397) (all:=full405) (start:=583659) (finish:=583280)
    [2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789] rfl r397 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r413 : phi full413 8693081 = 583016 :=
  checkedBlock (x:=8693081) (ps:=full405) (all:=full413) (start:=583280) (finish:=583016)
    [2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843] rfl r405 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r421 : phi full421 8693081 = 582879 :=
  checkedBlock (x:=8693081) (ps:=full413) (all:=full421) (start:=583016) (finish:=582879)
    [2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909] rfl r413 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r429 : phi full429 8693081 = 582854 :=
  checkedBlock (x:=8693081) (ps:=full421) (all:=full429) (start:=582879) (finish:=582854)
    [2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971] rfl r421 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r437 : phi full437 8693081 = 582846 :=
  checkedBlock (x:=8693081) (ps:=full429) (all:=full437) (start:=582854) (finish:=582846)
    [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049] rfl r429 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r445 : phi full445 8693081 = 582838 :=
  checkedBlock (x:=8693081) (ps:=full437) (all:=full445) (start:=582846) (finish:=582838)
    [3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121] rfl r437 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r453 : phi full453 8693081 = 582830 :=
  checkedBlock (x:=8693081) (ps:=full445) (all:=full453) (start:=582838) (finish:=582830)
    [3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203] rfl r445 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r461 : phi full461 8693081 = 582822 :=
  checkedBlock (x:=8693081) (ps:=full453) (all:=full461) (start:=582830) (finish:=582822)
    [3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259] rfl r453 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r469 : phi full469 8693081 = 582814 :=
  checkedBlock (x:=8693081) (ps:=full461) (all:=full469) (start:=582822) (finish:=582814)
    [3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329] rfl r461 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r477 : phi full477 8693081 = 582806 :=
  checkedBlock (x:=8693081) (ps:=full469) (all:=full477) (start:=582814) (finish:=582806)
    [3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389] rfl r469 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r485 : phi full485 8693081 = 582798 :=
  checkedBlock (x:=8693081) (ps:=full477) (all:=full485) (start:=582806) (finish:=582798)
    [3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463] rfl r477 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r493 : phi full493 8693081 = 582790 :=
  checkedBlock (x:=8693081) (ps:=full485) (all:=full493) (start:=582798) (finish:=582790)
    [3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529] rfl r485 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r501 : phi full501 8693081 = 582782 :=
  checkedBlock (x:=8693081) (ps:=full493) (all:=full501) (start:=582790) (finish:=582782)
    [3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581] rfl r493 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r509 : phi full509 8693081 = 582774 :=
  checkedBlock (x:=8693081) (ps:=full501) (all:=full509) (start:=582782) (finish:=582774)
    [3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637] rfl r501 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r517 : phi full517 8693081 = 582766 :=
  checkedBlock (x:=8693081) (ps:=full509) (all:=full517) (start:=582774) (finish:=582766)
    [3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701] rfl r509 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r525 : phi full525 8693081 = 582758 :=
  checkedBlock (x:=8693081) (ps:=full517) (all:=full525) (start:=582766) (finish:=582758)
    [3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769] rfl r517 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r533 : phi full533 8693081 = 582750 :=
  checkedBlock (x:=8693081) (ps:=full525) (all:=full533) (start:=582758) (finish:=582750)
    [3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847] rfl r525 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r541 : phi full541 8693081 = 582742 :=
  checkedBlock (x:=8693081) (ps:=full533) (all:=full541) (start:=582750) (finish:=582742)
    [3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911] rfl r533 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r549 : phi full549 8693081 = 582734 :=
  checkedBlock (x:=8693081) (ps:=full541) (all:=full549) (start:=582742) (finish:=582734)
    [3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967] rfl r541 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r550 : phi full550 8693081 = 582733 :=
  checkedBlock (x:=8693081) (ps:=full549) (all:=full550) (start:=582734) (finish:=582733)
    [3989] rfl r549 (by decide +kernel)

set_option maxRecDepth 12000 in
theorem rank : Nat.primeCounting 8693081 = 583282 :=
  of_rows (t:=8693081) (c:=583282) (a:=582733) (p:=4000) (ps:=full550) (b:=550)
    (by decide) (by decide) (by decide) listTo550 (by decide) r550 (by decide)

end A247824Certificate8693081
