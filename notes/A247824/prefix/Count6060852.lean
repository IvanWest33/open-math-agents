import LegendreBlocks
import Primes4000

namespace A247824Certificate6060852
open A247824Legendre A247824PrimeLists A247824Primes4000
private theorem r0 : phi ps0 6060852 = 6060852 := rfl

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 6060852 = 1036553 :=
  checkedBlock (x:=6060852) (ps:=ps0) (all:=ps8) (start:=6060852) (finish:=1036553)
    [2, 3, 5, 7, 11, 13, 17, 19] rfl r0 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 6060852 = 824649 :=
  checkedBlock (x:=6060852) (ps:=ps8) (all:=ps16) (start:=1036553) (finish:=824649)
    [23, 29, 31, 37, 41, 43, 47, 53] rfl r8 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 6060852 = 737245 :=
  checkedBlock (x:=6060852) (ps:=ps16) (all:=ps24) (start:=824649) (finish:=737245)
    [59, 61, 67, 71, 73, 79, 83, 89] rfl r16 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 6060852 = 686864 :=
  checkedBlock (x:=6060852) (ps:=ps24) (all:=ps32) (start:=737245) (finish:=686864)
    [97, 101, 103, 107, 109, 113, 127, 131] rfl r24 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 6060852 = 653091 :=
  checkedBlock (x:=6060852) (ps:=ps32) (all:=ps40) (start:=686864) (finish:=653091)
    [137, 139, 149, 151, 157, 163, 167, 173] rfl r32 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 6060852 = 626709 :=
  checkedBlock (x:=6060852) (ps:=ps40) (all:=ps48) (start:=653091) (finish:=626709)
    [179, 181, 191, 193, 197, 199, 211, 223] rfl r40 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 6060852 = 604962 :=
  checkedBlock (x:=6060852) (ps:=ps48) (all:=ps56) (start:=626709) (finish:=604962)
    [227, 229, 233, 239, 241, 251, 257, 263] rfl r48 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 6060852 = 586358 :=
  checkedBlock (x:=6060852) (ps:=ps56) (all:=ps64) (start:=604962) (finish:=586358)
    [269, 271, 277, 281, 283, 293, 307, 311] rfl r56 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 6060852 = 570444 :=
  checkedBlock (x:=6060852) (ps:=ps64) (all:=ps72) (start:=586358) (finish:=570444)
    [313, 317, 331, 337, 347, 349, 353, 359] rfl r64 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 6060852 = 556435 :=
  checkedBlock (x:=6060852) (ps:=ps72) (all:=ps80) (start:=570444) (finish:=556435)
    [367, 373, 379, 383, 389, 397, 401, 409] rfl r72 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 6060852 = 543981 :=
  checkedBlock (x:=6060852) (ps:=ps80) (all:=ps88) (start:=556435) (finish:=543981)
    [419, 421, 431, 433, 439, 443, 449, 457] rfl r80 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 6060852 = 532673 :=
  checkedBlock (x:=6060852) (ps:=ps88) (all:=ps96) (start:=543981) (finish:=532673)
    [461, 463, 467, 479, 487, 491, 499, 503] rfl r88 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 6060852 = 522612 :=
  checkedBlock (x:=6060852) (ps:=ps96) (all:=ps104) (start:=532673) (finish:=522612)
    [509, 521, 523, 541, 547, 557, 563, 569] rfl r96 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 6060852 = 513437 :=
  checkedBlock (x:=6060852) (ps:=ps104) (all:=ps112) (start:=522612) (finish:=513437)
    [571, 577, 587, 593, 599, 601, 607, 613] rfl r104 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 6060852 = 504967 :=
  checkedBlock (x:=6060852) (ps:=ps112) (all:=ps120) (start:=513437) (finish:=504967)
    [617, 619, 631, 641, 643, 647, 653, 659] rfl r112 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 6060852 = 497185 :=
  checkedBlock (x:=6060852) (ps:=ps120) (all:=ps128) (start:=504967) (finish:=497185)
    [661, 673, 677, 683, 691, 701, 709, 719] rfl r120 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 6060852 = 490074 :=
  checkedBlock (x:=6060852) (ps:=ps128) (all:=ps136) (start:=497185) (finish:=490074)
    [727, 733, 739, 743, 751, 757, 761, 769] rfl r128 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 6060852 = 483547 :=
  checkedBlock (x:=6060852) (ps:=ps136) (all:=ps144) (start:=490074) (finish:=483547)
    [773, 787, 797, 809, 811, 821, 823, 827] rfl r136 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r152 : phi ps152 6060852 = 477464 :=
  checkedBlock (x:=6060852) (ps:=ps144) (all:=ps152) (start:=483547) (finish:=477464)
    [829, 839, 853, 857, 859, 863, 877, 881] rfl r144 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r160 : phi ps160 6060852 = 471852 :=
  checkedBlock (x:=6060852) (ps:=ps152) (all:=ps160) (start:=477464) (finish:=471852)
    [883, 887, 907, 911, 919, 929, 937, 941] rfl r152 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r168 : phi ps168 6060852 = 466665 :=
  checkedBlock (x:=6060852) (ps:=ps160) (all:=ps168) (start:=471852) (finish:=466665)
    [947, 953, 967, 971, 977, 983, 991, 997] rfl r160 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r176 : phi ps176 6060852 = 461838 :=
  checkedBlock (x:=6060852) (ps:=ps168) (all:=ps176) (start:=466665) (finish:=461838)
    [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049] rfl r168 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r184 : phi ps184 6060852 = 457329 :=
  checkedBlock (x:=6060852) (ps:=ps176) (all:=ps184) (start:=461838) (finish:=457329)
    [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097] rfl r176 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r192 : phi ps192 6060852 = 453152 :=
  checkedBlock (x:=6060852) (ps:=ps184) (all:=ps192) (start:=457329) (finish:=453152)
    [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163] rfl r184 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r200 : phi ps200 6060852 = 449303 :=
  checkedBlock (x:=6060852) (ps:=ps192) (all:=ps200) (start:=453152) (finish:=449303)
    [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223] rfl r192 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r208 : phi ps208 6060852 = 445741 :=
  checkedBlock (x:=6060852) (ps:=ps200) (all:=ps208) (start:=449303) (finish:=445741)
    [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283] rfl r200 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r216 : phi ps216 6060852 = 442401 :=
  checkedBlock (x:=6060852) (ps:=ps208) (all:=ps216) (start:=445741) (finish:=442401)
    [1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321] rfl r208 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r224 : phi ps224 6060852 = 439361 :=
  checkedBlock (x:=6060852) (ps:=ps216) (all:=ps224) (start:=442401) (finish:=439361)
    [1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423] rfl r216 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r232 : phi ps232 6060852 = 436563 :=
  checkedBlock (x:=6060852) (ps:=ps224) (all:=ps232) (start:=439361) (finish:=436563)
    [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459] rfl r224 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r240 : phi ps240 6060852 = 433957 :=
  checkedBlock (x:=6060852) (ps:=ps232) (all:=ps240) (start:=436563) (finish:=433957)
    [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511] rfl r232 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r248 : phi ps248 6060852 = 431567 :=
  checkedBlock (x:=6060852) (ps:=ps240) (all:=ps248) (start:=433957) (finish:=431567)
    [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571] rfl r240 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r256 : phi ps256 6060852 = 429363 :=
  checkedBlock (x:=6060852) (ps:=ps248) (all:=ps256) (start:=431567) (finish:=429363)
    [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619] rfl r248 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r264 : phi ps264 6060852 = 427338 :=
  checkedBlock (x:=6060852) (ps:=ps256) (all:=ps264) (start:=429363) (finish:=427338)
    [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693] rfl r256 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r272 : phi ps272 6060852 = 425531 :=
  checkedBlock (x:=6060852) (ps:=ps264) (all:=ps272) (start:=427338) (finish:=425531)
    [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747] rfl r264 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r280 : phi ps280 6060852 = 423907 :=
  checkedBlock (x:=6060852) (ps:=ps272) (all:=ps280) (start:=425531) (finish:=423907)
    [1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811] rfl r272 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r288 : phi ps288 6060852 = 422485 :=
  checkedBlock (x:=6060852) (ps:=ps280) (all:=ps288) (start:=423907) (finish:=422485)
    [1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877] rfl r280 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r293 : phi ps293 6060852 = 421673 :=
  checkedBlock (x:=6060852) (ps:=ps288) (all:=ps293) (start:=422485) (finish:=421673)
    [1879, 1889, 1901, 1907, 1913] rfl r288 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r301 : phi full301 6060852 = 420511 :=
  checkedBlock (x:=6060852) (ps:=ps293) (all:=full301) (start:=421673) (finish:=420511)
    [1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993] rfl r293 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r309 : phi full309 6060852 = 419487 :=
  checkedBlock (x:=6060852) (ps:=full301) (all:=full309) (start:=420511) (finish:=419487)
    [1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] rfl r301 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r317 : phi full317 6060852 = 418610 :=
  checkedBlock (x:=6060852) (ps:=full309) (all:=full317) (start:=419487) (finish:=418610)
    [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099] rfl r309 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r325 : phi full325 6060852 = 417868 :=
  checkedBlock (x:=6060852) (ps:=full317) (all:=full325) (start:=418610) (finish:=417868)
    [2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153] rfl r317 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r333 : phi full333 6060852 = 417291 :=
  checkedBlock (x:=6060852) (ps:=full325) (all:=full333) (start:=417868) (finish:=417291)
    [2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239] rfl r325 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r341 : phi full341 6060852 = 416882 :=
  checkedBlock (x:=6060852) (ps:=full333) (all:=full341) (start:=417291) (finish:=416882)
    [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293] rfl r333 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r349 : phi full349 6060852 = 416604 :=
  checkedBlock (x:=6060852) (ps:=full341) (all:=full349) (start:=416882) (finish:=416604)
    [2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351] rfl r341 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r357 : phi full357 6060852 = 416441 :=
  checkedBlock (x:=6060852) (ps:=full349) (all:=full357) (start:=416604) (finish:=416441)
    [2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399] rfl r349 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r365 : phi full365 6060852 = 416386 :=
  checkedBlock (x:=6060852) (ps:=full357) (all:=full365) (start:=416441) (finish:=416386)
    [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467] rfl r357 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r373 : phi full373 6060852 = 416378 :=
  checkedBlock (x:=6060852) (ps:=full365) (all:=full373) (start:=416386) (finish:=416378)
    [2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549] rfl r365 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r381 : phi full381 6060852 = 416370 :=
  checkedBlock (x:=6060852) (ps:=full373) (all:=full381) (start:=416378) (finish:=416370)
    [2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621] rfl r373 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r389 : phi full389 6060852 = 416362 :=
  checkedBlock (x:=6060852) (ps:=full381) (all:=full389) (start:=416370) (finish:=416362)
    [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683] rfl r381 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r397 : phi full397 6060852 = 416354 :=
  checkedBlock (x:=6060852) (ps:=full389) (all:=full397) (start:=416362) (finish:=416354)
    [2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719] rfl r389 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r405 : phi full405 6060852 = 416346 :=
  checkedBlock (x:=6060852) (ps:=full397) (all:=full405) (start:=416354) (finish:=416346)
    [2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789] rfl r397 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r413 : phi full413 6060852 = 416338 :=
  checkedBlock (x:=6060852) (ps:=full405) (all:=full413) (start:=416346) (finish:=416338)
    [2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843] rfl r405 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r421 : phi full421 6060852 = 416330 :=
  checkedBlock (x:=6060852) (ps:=full413) (all:=full421) (start:=416338) (finish:=416330)
    [2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909] rfl r413 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r429 : phi full429 6060852 = 416322 :=
  checkedBlock (x:=6060852) (ps:=full421) (all:=full429) (start:=416330) (finish:=416322)
    [2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971] rfl r421 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r437 : phi full437 6060852 = 416314 :=
  checkedBlock (x:=6060852) (ps:=full429) (all:=full437) (start:=416322) (finish:=416314)
    [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049] rfl r429 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r445 : phi full445 6060852 = 416306 :=
  checkedBlock (x:=6060852) (ps:=full437) (all:=full445) (start:=416314) (finish:=416306)
    [3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121] rfl r437 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r453 : phi full453 6060852 = 416298 :=
  checkedBlock (x:=6060852) (ps:=full445) (all:=full453) (start:=416306) (finish:=416298)
    [3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203] rfl r445 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r461 : phi full461 6060852 = 416290 :=
  checkedBlock (x:=6060852) (ps:=full453) (all:=full461) (start:=416298) (finish:=416290)
    [3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259] rfl r453 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r469 : phi full469 6060852 = 416282 :=
  checkedBlock (x:=6060852) (ps:=full461) (all:=full469) (start:=416290) (finish:=416282)
    [3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329] rfl r461 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r477 : phi full477 6060852 = 416274 :=
  checkedBlock (x:=6060852) (ps:=full469) (all:=full477) (start:=416282) (finish:=416274)
    [3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389] rfl r469 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r485 : phi full485 6060852 = 416266 :=
  checkedBlock (x:=6060852) (ps:=full477) (all:=full485) (start:=416274) (finish:=416266)
    [3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463] rfl r477 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r493 : phi full493 6060852 = 416258 :=
  checkedBlock (x:=6060852) (ps:=full485) (all:=full493) (start:=416266) (finish:=416258)
    [3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529] rfl r485 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r501 : phi full501 6060852 = 416250 :=
  checkedBlock (x:=6060852) (ps:=full493) (all:=full501) (start:=416258) (finish:=416250)
    [3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581] rfl r493 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r509 : phi full509 6060852 = 416242 :=
  checkedBlock (x:=6060852) (ps:=full501) (all:=full509) (start:=416250) (finish:=416242)
    [3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637] rfl r501 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r517 : phi full517 6060852 = 416234 :=
  checkedBlock (x:=6060852) (ps:=full509) (all:=full517) (start:=416242) (finish:=416234)
    [3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701] rfl r509 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r525 : phi full525 6060852 = 416226 :=
  checkedBlock (x:=6060852) (ps:=full517) (all:=full525) (start:=416234) (finish:=416226)
    [3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769] rfl r517 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r533 : phi full533 6060852 = 416218 :=
  checkedBlock (x:=6060852) (ps:=full525) (all:=full533) (start:=416226) (finish:=416218)
    [3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847] rfl r525 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r541 : phi full541 6060852 = 416210 :=
  checkedBlock (x:=6060852) (ps:=full533) (all:=full541) (start:=416218) (finish:=416210)
    [3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911] rfl r533 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r549 : phi full549 6060852 = 416202 :=
  checkedBlock (x:=6060852) (ps:=full541) (all:=full549) (start:=416210) (finish:=416202)
    [3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967] rfl r541 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r550 : phi full550 6060852 = 416201 :=
  checkedBlock (x:=6060852) (ps:=full549) (all:=full550) (start:=416202) (finish:=416201)
    [3989] rfl r549 (by decide +kernel)

set_option maxRecDepth 12000 in
theorem rank : Nat.primeCounting 6060852 = 416750 :=
  of_rows (t:=6060852) (c:=416750) (a:=416201) (p:=4000) (ps:=full550) (b:=550)
    (by decide) (by decide) (by decide) listTo550 (by decide) r550 (by decide)

end A247824Certificate6060852
