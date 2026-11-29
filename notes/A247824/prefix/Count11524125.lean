import LegendreBlocks
import Primes4000

namespace A247824Certificate11524125
open A247824Legendre A247824PrimeLists A247824Primes4000
private theorem r0 : phi ps0 11524125 = 11524125 := rfl

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 11524125 = 1970901 :=
  checkedBlock (x:=11524125) (ps:=ps0) (all:=ps8) (start:=11524125) (finish:=1970901)
    [2, 3, 5, 7, 11, 13, 17, 19] rfl r0 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 11524125 = 1568107 :=
  checkedBlock (x:=11524125) (ps:=ps8) (all:=ps16) (start:=1970901) (finish:=1568107)
    [23, 29, 31, 37, 41, 43, 47, 53] rfl r8 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 11524125 = 1400968 :=
  checkedBlock (x:=11524125) (ps:=ps16) (all:=ps24) (start:=1568107) (finish:=1400968)
    [59, 61, 67, 71, 73, 79, 83, 89] rfl r16 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 11524125 = 1304232 :=
  checkedBlock (x:=11524125) (ps:=ps24) (all:=ps32) (start:=1400968) (finish:=1304232)
    [97, 101, 103, 107, 109, 113, 127, 131] rfl r24 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 11524125 = 1240463 :=
  checkedBlock (x:=11524125) (ps:=ps32) (all:=ps40) (start:=1304232) (finish:=1240463)
    [137, 139, 149, 151, 157, 163, 167, 173] rfl r32 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 11524125 = 1192424 :=
  checkedBlock (x:=11524125) (ps:=ps40) (all:=ps48) (start:=1240463) (finish:=1192424)
    [179, 181, 191, 193, 197, 199, 211, 223] rfl r40 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 11524125 = 1153512 :=
  checkedBlock (x:=11524125) (ps:=ps48) (all:=ps56) (start:=1192424) (finish:=1153512)
    [227, 229, 233, 239, 241, 251, 257, 263] rfl r48 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 11524125 = 1120104 :=
  checkedBlock (x:=11524125) (ps:=ps56) (all:=ps64) (start:=1153512) (finish:=1120104)
    [269, 271, 277, 281, 283, 293, 307, 311] rfl r56 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 11524125 = 1091459 :=
  checkedBlock (x:=11524125) (ps:=ps64) (all:=ps72) (start:=1120104) (finish:=1091459)
    [313, 317, 331, 337, 347, 349, 353, 359] rfl r64 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 11524125 = 1066228 :=
  checkedBlock (x:=11524125) (ps:=ps72) (all:=ps80) (start:=1091459) (finish:=1066228)
    [367, 373, 379, 383, 389, 397, 401, 409] rfl r72 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 11524125 = 1043685 :=
  checkedBlock (x:=11524125) (ps:=ps80) (all:=ps88) (start:=1066228) (finish:=1043685)
    [419, 421, 431, 433, 439, 443, 449, 457] rfl r80 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 11524125 = 1023111 :=
  checkedBlock (x:=11524125) (ps:=ps88) (all:=ps96) (start:=1043685) (finish:=1023111)
    [461, 463, 467, 479, 487, 491, 499, 503] rfl r88 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 11524125 = 1004734 :=
  checkedBlock (x:=11524125) (ps:=ps96) (all:=ps104) (start:=1023111) (finish:=1004734)
    [509, 521, 523, 541, 547, 557, 563, 569] rfl r96 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 11524125 = 987959 :=
  checkedBlock (x:=11524125) (ps:=ps104) (all:=ps112) (start:=1004734) (finish:=987959)
    [571, 577, 587, 593, 599, 601, 607, 613] rfl r104 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 11524125 = 972325 :=
  checkedBlock (x:=11524125) (ps:=ps112) (all:=ps120) (start:=987959) (finish:=972325)
    [617, 619, 631, 641, 643, 647, 653, 659] rfl r112 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 11524125 = 957832 :=
  checkedBlock (x:=11524125) (ps:=ps120) (all:=ps128) (start:=972325) (finish:=957832)
    [661, 673, 677, 683, 691, 701, 709, 719] rfl r120 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 11524125 = 944479 :=
  checkedBlock (x:=11524125) (ps:=ps128) (all:=ps136) (start:=957832) (finish:=944479)
    [727, 733, 739, 743, 751, 757, 761, 769] rfl r128 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 11524125 = 932131 :=
  checkedBlock (x:=11524125) (ps:=ps136) (all:=ps144) (start:=944479) (finish:=932131)
    [773, 787, 797, 809, 811, 821, 823, 827] rfl r136 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r152 : phi ps152 11524125 = 920550 :=
  checkedBlock (x:=11524125) (ps:=ps144) (all:=ps152) (start:=932131) (finish:=920550)
    [829, 839, 853, 857, 859, 863, 877, 881] rfl r144 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r160 : phi ps160 11524125 = 909746 :=
  checkedBlock (x:=11524125) (ps:=ps152) (all:=ps160) (start:=920550) (finish:=909746)
    [883, 887, 907, 911, 919, 929, 937, 941] rfl r152 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r168 : phi ps168 11524125 = 899683 :=
  checkedBlock (x:=11524125) (ps:=ps160) (all:=ps168) (start:=909746) (finish:=899683)
    [947, 953, 967, 971, 977, 983, 991, 997] rfl r160 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r176 : phi ps176 11524125 = 890184 :=
  checkedBlock (x:=11524125) (ps:=ps168) (all:=ps176) (start:=899683) (finish:=890184)
    [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049] rfl r168 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r184 : phi ps184 11524125 = 881176 :=
  checkedBlock (x:=11524125) (ps:=ps176) (all:=ps184) (start:=890184) (finish:=881176)
    [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097] rfl r176 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r192 : phi ps192 11524125 = 872661 :=
  checkedBlock (x:=11524125) (ps:=ps184) (all:=ps192) (start:=881176) (finish:=872661)
    [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163] rfl r184 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r200 : phi ps200 11524125 = 864711 :=
  checkedBlock (x:=11524125) (ps:=ps192) (all:=ps200) (start:=872661) (finish:=864711)
    [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223] rfl r192 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r208 : phi ps208 11524125 = 857229 :=
  checkedBlock (x:=11524125) (ps:=ps200) (all:=ps208) (start:=864711) (finish:=857229)
    [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283] rfl r200 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r216 : phi ps216 11524125 = 850109 :=
  checkedBlock (x:=11524125) (ps:=ps208) (all:=ps216) (start:=857229) (finish:=850109)
    [1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321] rfl r208 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r224 : phi ps224 11524125 = 843489 :=
  checkedBlock (x:=11524125) (ps:=ps216) (all:=ps224) (start:=850109) (finish:=843489)
    [1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423] rfl r216 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r232 : phi ps232 11524125 = 837249 :=
  checkedBlock (x:=11524125) (ps:=ps224) (all:=ps232) (start:=843489) (finish:=837249)
    [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459] rfl r224 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r240 : phi ps240 11524125 = 831280 :=
  checkedBlock (x:=11524125) (ps:=ps232) (all:=ps240) (start:=837249) (finish:=831280)
    [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511] rfl r232 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r248 : phi ps248 11524125 = 825669 :=
  checkedBlock (x:=11524125) (ps:=ps240) (all:=ps248) (start:=831280) (finish:=825669)
    [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571] rfl r240 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r256 : phi ps256 11524125 = 820317 :=
  checkedBlock (x:=11524125) (ps:=ps248) (all:=ps256) (start:=825669) (finish:=820317)
    [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619] rfl r248 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r264 : phi ps264 11524125 = 815226 :=
  checkedBlock (x:=11524125) (ps:=ps256) (all:=ps264) (start:=820317) (finish:=815226)
    [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693] rfl r256 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r272 : phi ps272 11524125 = 810456 :=
  checkedBlock (x:=11524125) (ps:=ps264) (all:=ps272) (start:=815226) (finish:=810456)
    [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747] rfl r264 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r280 : phi ps280 11524125 = 805942 :=
  checkedBlock (x:=11524125) (ps:=ps272) (all:=ps280) (start:=810456) (finish:=805942)
    [1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811] rfl r272 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r288 : phi ps288 11524125 = 801740 :=
  checkedBlock (x:=11524125) (ps:=ps280) (all:=ps288) (start:=805942) (finish:=801740)
    [1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877] rfl r280 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r293 : phi ps293 11524125 = 799227 :=
  checkedBlock (x:=11524125) (ps:=ps288) (all:=ps293) (start:=801740) (finish:=799227)
    [1879, 1889, 1901, 1907, 1913] rfl r288 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r301 : phi full301 11524125 = 795427 :=
  checkedBlock (x:=11524125) (ps:=ps293) (all:=full301) (start:=799227) (finish:=795427)
    [1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993] rfl r293 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r309 : phi full309 11524125 = 791841 :=
  checkedBlock (x:=11524125) (ps:=full301) (all:=full309) (start:=795427) (finish:=791841)
    [1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] rfl r301 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r317 : phi full317 11524125 = 788476 :=
  checkedBlock (x:=11524125) (ps:=full309) (all:=full317) (start:=791841) (finish:=788476)
    [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099] rfl r309 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r325 : phi full325 11524125 = 785329 :=
  checkedBlock (x:=11524125) (ps:=full317) (all:=full325) (start:=788476) (finish:=785329)
    [2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153] rfl r317 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r333 : phi full333 11524125 = 782402 :=
  checkedBlock (x:=11524125) (ps:=full325) (all:=full333) (start:=785329) (finish:=782402)
    [2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239] rfl r325 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r341 : phi full341 11524125 = 779658 :=
  checkedBlock (x:=11524125) (ps:=full333) (all:=full341) (start:=782402) (finish:=779658)
    [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293] rfl r333 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r349 : phi full349 11524125 = 777117 :=
  checkedBlock (x:=11524125) (ps:=full341) (all:=full349) (start:=779658) (finish:=777117)
    [2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351] rfl r341 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r357 : phi full357 11524125 = 774731 :=
  checkedBlock (x:=11524125) (ps:=full349) (all:=full357) (start:=777117) (finish:=774731)
    [2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399] rfl r349 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r365 : phi full365 11524125 = 772513 :=
  checkedBlock (x:=11524125) (ps:=full357) (all:=full365) (start:=774731) (finish:=772513)
    [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467] rfl r357 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r373 : phi full373 11524125 = 770491 :=
  checkedBlock (x:=11524125) (ps:=full365) (all:=full373) (start:=772513) (finish:=770491)
    [2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549] rfl r365 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r381 : phi full381 11524125 = 768661 :=
  checkedBlock (x:=11524125) (ps:=full373) (all:=full381) (start:=770491) (finish:=768661)
    [2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621] rfl r373 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r389 : phi full389 11524125 = 766995 :=
  checkedBlock (x:=11524125) (ps:=full381) (all:=full389) (start:=768661) (finish:=766995)
    [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683] rfl r381 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r397 : phi full397 11524125 = 765452 :=
  checkedBlock (x:=11524125) (ps:=full389) (all:=full397) (start:=766995) (finish:=765452)
    [2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719] rfl r389 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r405 : phi full405 11524125 = 764058 :=
  checkedBlock (x:=11524125) (ps:=full397) (all:=full405) (start:=765452) (finish:=764058)
    [2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789] rfl r397 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r413 : phi full413 11524125 = 762811 :=
  checkedBlock (x:=11524125) (ps:=full405) (all:=full413) (start:=764058) (finish:=762811)
    [2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843] rfl r405 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r421 : phi full421 11524125 = 761717 :=
  checkedBlock (x:=11524125) (ps:=full413) (all:=full421) (start:=762811) (finish:=761717)
    [2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909] rfl r413 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r429 : phi full429 11524125 = 760776 :=
  checkedBlock (x:=11524125) (ps:=full421) (all:=full429) (start:=761717) (finish:=760776)
    [2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971] rfl r421 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r437 : phi full437 11524125 = 759996 :=
  checkedBlock (x:=11524125) (ps:=full429) (all:=full437) (start:=760776) (finish:=759996)
    [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049] rfl r429 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r445 : phi full445 11524125 = 759357 :=
  checkedBlock (x:=11524125) (ps:=full437) (all:=full445) (start:=759996) (finish:=759357)
    [3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121] rfl r437 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r453 : phi full453 11524125 = 758879 :=
  checkedBlock (x:=11524125) (ps:=full445) (all:=full453) (start:=759357) (finish:=758879)
    [3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203] rfl r445 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r461 : phi full461 11524125 = 758541 :=
  checkedBlock (x:=11524125) (ps:=full453) (all:=full461) (start:=758879) (finish:=758541)
    [3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259] rfl r453 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r469 : phi full469 11524125 = 758351 :=
  checkedBlock (x:=11524125) (ps:=full461) (all:=full469) (start:=758541) (finish:=758351)
    [3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329] rfl r461 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r477 : phi full477 11524125 = 758280 :=
  checkedBlock (x:=11524125) (ps:=full469) (all:=full477) (start:=758351) (finish:=758280)
    [3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389] rfl r469 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r485 : phi full485 11524125 = 758271 :=
  checkedBlock (x:=11524125) (ps:=full477) (all:=full485) (start:=758280) (finish:=758271)
    [3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463] rfl r477 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r493 : phi full493 11524125 = 758263 :=
  checkedBlock (x:=11524125) (ps:=full485) (all:=full493) (start:=758271) (finish:=758263)
    [3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529] rfl r485 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r501 : phi full501 11524125 = 758255 :=
  checkedBlock (x:=11524125) (ps:=full493) (all:=full501) (start:=758263) (finish:=758255)
    [3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581] rfl r493 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r509 : phi full509 11524125 = 758247 :=
  checkedBlock (x:=11524125) (ps:=full501) (all:=full509) (start:=758255) (finish:=758247)
    [3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637] rfl r501 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r517 : phi full517 11524125 = 758239 :=
  checkedBlock (x:=11524125) (ps:=full509) (all:=full517) (start:=758247) (finish:=758239)
    [3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701] rfl r509 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r525 : phi full525 11524125 = 758231 :=
  checkedBlock (x:=11524125) (ps:=full517) (all:=full525) (start:=758239) (finish:=758231)
    [3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769] rfl r517 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r533 : phi full533 11524125 = 758223 :=
  checkedBlock (x:=11524125) (ps:=full525) (all:=full533) (start:=758231) (finish:=758223)
    [3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847] rfl r525 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r541 : phi full541 11524125 = 758215 :=
  checkedBlock (x:=11524125) (ps:=full533) (all:=full541) (start:=758223) (finish:=758215)
    [3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911] rfl r533 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r549 : phi full549 11524125 = 758207 :=
  checkedBlock (x:=11524125) (ps:=full541) (all:=full549) (start:=758215) (finish:=758207)
    [3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967] rfl r541 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r550 : phi full550 11524125 = 758206 :=
  checkedBlock (x:=11524125) (ps:=full549) (all:=full550) (start:=758207) (finish:=758206)
    [3989] rfl r549 (by decide +kernel)

set_option maxRecDepth 12000 in
theorem rank : Nat.primeCounting 11524125 = 758755 :=
  of_rows (t:=11524125) (c:=758755) (a:=758206) (p:=4000) (ps:=full550) (b:=550)
    (by decide) (by decide) (by decide) listTo550 (by decide) r550 (by decide)

end A247824Certificate11524125
