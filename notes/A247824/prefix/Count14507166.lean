import LegendreBlocks
import Primes4000

namespace A247824Certificate14507166
open A247824Legendre A247824PrimeLists A247824Primes4000
private theorem r0 : phi ps0 14507166 = 14507166 := rfl

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 14507166 = 2481074 :=
  checkedBlock (x:=14507166) (ps:=ps0) (all:=ps8) (start:=14507166) (finish:=2481074)
    [2, 3, 5, 7, 11, 13, 17, 19] rfl r0 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 14507166 = 1974071 :=
  checkedBlock (x:=14507166) (ps:=ps8) (all:=ps16) (start:=2481074) (finish:=1974071)
    [23, 29, 31, 37, 41, 43, 47, 53] rfl r8 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 14507166 = 1763393 :=
  checkedBlock (x:=14507166) (ps:=ps16) (all:=ps24) (start:=1974071) (finish:=1763393)
    [59, 61, 67, 71, 73, 79, 83, 89] rfl r16 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 14507166 = 1641137 :=
  checkedBlock (x:=14507166) (ps:=ps24) (all:=ps32) (start:=1763393) (finish:=1641137)
    [97, 101, 103, 107, 109, 113, 127, 131] rfl r24 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 14507166 = 1560688 :=
  checkedBlock (x:=14507166) (ps:=ps32) (all:=ps40) (start:=1641137) (finish:=1560688)
    [137, 139, 149, 151, 157, 163, 167, 173] rfl r32 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 14507166 = 1500680 :=
  checkedBlock (x:=14507166) (ps:=ps40) (all:=ps48) (start:=1560688) (finish:=1500680)
    [179, 181, 191, 193, 197, 199, 211, 223] rfl r40 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 14507166 = 1452612 :=
  checkedBlock (x:=14507166) (ps:=ps48) (all:=ps56) (start:=1500680) (finish:=1452612)
    [227, 229, 233, 239, 241, 251, 257, 263] rfl r48 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 14507166 = 1411472 :=
  checkedBlock (x:=14507166) (ps:=ps56) (all:=ps64) (start:=1452612) (finish:=1411472)
    [269, 271, 277, 281, 283, 293, 307, 311] rfl r56 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 14507166 = 1376157 :=
  checkedBlock (x:=14507166) (ps:=ps64) (all:=ps72) (start:=1411472) (finish:=1376157)
    [313, 317, 331, 337, 347, 349, 353, 359] rfl r64 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 14507166 = 1345014 :=
  checkedBlock (x:=14507166) (ps:=ps72) (all:=ps80) (start:=1376157) (finish:=1345014)
    [367, 373, 379, 383, 389, 397, 401, 409] rfl r72 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 14507166 = 1317170 :=
  checkedBlock (x:=14507166) (ps:=ps80) (all:=ps88) (start:=1345014) (finish:=1317170)
    [419, 421, 431, 433, 439, 443, 449, 457] rfl r80 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 14507166 = 1291777 :=
  checkedBlock (x:=14507166) (ps:=ps88) (all:=ps96) (start:=1317170) (finish:=1291777)
    [461, 463, 467, 479, 487, 491, 499, 503] rfl r88 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 14507166 = 1269036 :=
  checkedBlock (x:=14507166) (ps:=ps96) (all:=ps104) (start:=1291777) (finish:=1269036)
    [509, 521, 523, 541, 547, 557, 563, 569] rfl r96 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 14507166 = 1248191 :=
  checkedBlock (x:=14507166) (ps:=ps104) (all:=ps112) (start:=1269036) (finish:=1248191)
    [571, 577, 587, 593, 599, 601, 607, 613] rfl r104 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 14507166 = 1228810 :=
  checkedBlock (x:=14507166) (ps:=ps112) (all:=ps120) (start:=1248191) (finish:=1228810)
    [617, 619, 631, 641, 643, 647, 653, 659] rfl r112 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 14507166 = 1210839 :=
  checkedBlock (x:=14507166) (ps:=ps120) (all:=ps128) (start:=1228810) (finish:=1210839)
    [661, 673, 677, 683, 691, 701, 709, 719] rfl r120 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 14507166 = 1194275 :=
  checkedBlock (x:=14507166) (ps:=ps128) (all:=ps136) (start:=1210839) (finish:=1194275)
    [727, 733, 739, 743, 751, 757, 761, 769] rfl r128 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 14507166 = 1178867 :=
  checkedBlock (x:=14507166) (ps:=ps136) (all:=ps144) (start:=1194275) (finish:=1178867)
    [773, 787, 797, 809, 811, 821, 823, 827] rfl r136 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r152 : phi ps152 14507166 = 1164418 :=
  checkedBlock (x:=14507166) (ps:=ps144) (all:=ps152) (start:=1178867) (finish:=1164418)
    [829, 839, 853, 857, 859, 863, 877, 881] rfl r144 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r160 : phi ps160 14507166 = 1150866 :=
  checkedBlock (x:=14507166) (ps:=ps152) (all:=ps160) (start:=1164418) (finish:=1150866)
    [883, 887, 907, 911, 919, 929, 937, 941] rfl r152 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r168 : phi ps168 14507166 = 1138212 :=
  checkedBlock (x:=14507166) (ps:=ps160) (all:=ps168) (start:=1150866) (finish:=1138212)
    [947, 953, 967, 971, 977, 983, 991, 997] rfl r160 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r176 : phi ps176 14507166 = 1126275 :=
  checkedBlock (x:=14507166) (ps:=ps168) (all:=ps176) (start:=1138212) (finish:=1126275)
    [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049] rfl r168 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r184 : phi ps184 14507166 = 1114927 :=
  checkedBlock (x:=14507166) (ps:=ps176) (all:=ps184) (start:=1126275) (finish:=1114927)
    [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097] rfl r176 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r192 : phi ps192 14507166 = 1104188 :=
  checkedBlock (x:=14507166) (ps:=ps184) (all:=ps192) (start:=1114927) (finish:=1104188)
    [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163] rfl r184 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r200 : phi ps200 14507166 = 1094154 :=
  checkedBlock (x:=14507166) (ps:=ps192) (all:=ps200) (start:=1104188) (finish:=1094154)
    [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223] rfl r192 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r208 : phi ps208 14507166 = 1084648 :=
  checkedBlock (x:=14507166) (ps:=ps200) (all:=ps208) (start:=1094154) (finish:=1084648)
    [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283] rfl r200 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r216 : phi ps216 14507166 = 1075548 :=
  checkedBlock (x:=14507166) (ps:=ps208) (all:=ps216) (start:=1084648) (finish:=1075548)
    [1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321] rfl r208 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r224 : phi ps224 14507166 = 1067015 :=
  checkedBlock (x:=14507166) (ps:=ps216) (all:=ps224) (start:=1075548) (finish:=1067015)
    [1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423] rfl r216 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r232 : phi ps232 14507166 = 1058939 :=
  checkedBlock (x:=14507166) (ps:=ps224) (all:=ps232) (start:=1067015) (finish:=1058939)
    [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459] rfl r224 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r240 : phi ps240 14507166 = 1051204 :=
  checkedBlock (x:=14507166) (ps:=ps232) (all:=ps240) (start:=1058939) (finish:=1051204)
    [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511] rfl r232 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r248 : phi ps248 14507166 = 1043873 :=
  checkedBlock (x:=14507166) (ps:=ps240) (all:=ps248) (start:=1051204) (finish:=1043873)
    [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571] rfl r240 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r256 : phi ps256 14507166 = 1036878 :=
  checkedBlock (x:=14507166) (ps:=ps248) (all:=ps256) (start:=1043873) (finish:=1036878)
    [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619] rfl r248 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r264 : phi ps264 14507166 = 1030210 :=
  checkedBlock (x:=14507166) (ps:=ps256) (all:=ps264) (start:=1036878) (finish:=1030210)
    [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693] rfl r256 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r272 : phi ps272 14507166 = 1023912 :=
  checkedBlock (x:=14507166) (ps:=ps264) (all:=ps272) (start:=1030210) (finish:=1023912)
    [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747] rfl r264 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r280 : phi ps280 14507166 = 1017929 :=
  checkedBlock (x:=14507166) (ps:=ps272) (all:=ps280) (start:=1023912) (finish:=1017929)
    [1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811] rfl r272 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r288 : phi ps288 14507166 = 1012274 :=
  checkedBlock (x:=14507166) (ps:=ps280) (all:=ps288) (start:=1017929) (finish:=1012274)
    [1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877] rfl r280 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r293 : phi ps293 14507166 = 1008869 :=
  checkedBlock (x:=14507166) (ps:=ps288) (all:=ps293) (start:=1012274) (finish:=1008869)
    [1879, 1889, 1901, 1907, 1913] rfl r288 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r301 : phi full301 14507166 = 1003720 :=
  checkedBlock (x:=14507166) (ps:=ps293) (all:=full301) (start:=1008869) (finish:=1003720)
    [1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993] rfl r293 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r309 : phi full309 14507166 = 998787 :=
  checkedBlock (x:=14507166) (ps:=full301) (all:=full309) (start:=1003720) (finish:=998787)
    [1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] rfl r301 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r317 : phi full317 14507166 = 994106 :=
  checkedBlock (x:=14507166) (ps:=full309) (all:=full317) (start:=998787) (finish:=994106)
    [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099] rfl r309 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r325 : phi full325 14507166 = 989658 :=
  checkedBlock (x:=14507166) (ps:=full317) (all:=full325) (start:=994106) (finish:=989658)
    [2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153] rfl r317 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r333 : phi full333 14507166 = 985481 :=
  checkedBlock (x:=14507166) (ps:=full325) (all:=full333) (start:=989658) (finish:=985481)
    [2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239] rfl r325 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r341 : phi full341 14507166 = 981515 :=
  checkedBlock (x:=14507166) (ps:=full333) (all:=full341) (start:=985481) (finish:=981515)
    [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293] rfl r333 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r349 : phi full349 14507166 = 977782 :=
  checkedBlock (x:=14507166) (ps:=full341) (all:=full349) (start:=981515) (finish:=977782)
    [2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351] rfl r341 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r357 : phi full357 14507166 = 974241 :=
  checkedBlock (x:=14507166) (ps:=full349) (all:=full357) (start:=977782) (finish:=974241)
    [2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399] rfl r349 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r365 : phi full365 14507166 = 970877 :=
  checkedBlock (x:=14507166) (ps:=full357) (all:=full365) (start:=974241) (finish:=970877)
    [2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467] rfl r357 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r373 : phi full373 14507166 = 967755 :=
  checkedBlock (x:=14507166) (ps:=full365) (all:=full373) (start:=970877) (finish:=967755)
    [2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549] rfl r365 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r381 : phi full381 14507166 = 964852 :=
  checkedBlock (x:=14507166) (ps:=full373) (all:=full381) (start:=967755) (finish:=964852)
    [2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621] rfl r373 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r389 : phi full389 14507166 = 962160 :=
  checkedBlock (x:=14507166) (ps:=full381) (all:=full389) (start:=964852) (finish:=962160)
    [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683] rfl r381 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r397 : phi full397 14507166 = 959623 :=
  checkedBlock (x:=14507166) (ps:=full389) (all:=full397) (start:=962160) (finish:=959623)
    [2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719] rfl r389 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r405 : phi full405 14507166 = 957231 :=
  checkedBlock (x:=14507166) (ps:=full397) (all:=full405) (start:=959623) (finish:=957231)
    [2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789] rfl r397 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r413 : phi full413 14507166 = 954994 :=
  checkedBlock (x:=14507166) (ps:=full405) (all:=full413) (start:=957231) (finish:=954994)
    [2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843] rfl r405 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r421 : phi full421 14507166 = 952931 :=
  checkedBlock (x:=14507166) (ps:=full413) (all:=full421) (start:=954994) (finish:=952931)
    [2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909] rfl r413 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r429 : phi full429 14507166 = 951061 :=
  checkedBlock (x:=14507166) (ps:=full421) (all:=full429) (start:=952931) (finish:=951061)
    [2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971] rfl r421 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r437 : phi full437 14507166 = 949350 :=
  checkedBlock (x:=14507166) (ps:=full429) (all:=full437) (start:=951061) (finish:=949350)
    [2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049] rfl r429 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r445 : phi full445 14507166 = 947798 :=
  checkedBlock (x:=14507166) (ps:=full437) (all:=full445) (start:=949350) (finish:=947798)
    [3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121] rfl r437 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r453 : phi full453 14507166 = 946432 :=
  checkedBlock (x:=14507166) (ps:=full445) (all:=full453) (start:=947798) (finish:=946432)
    [3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203] rfl r445 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r461 : phi full461 14507166 = 945210 :=
  checkedBlock (x:=14507166) (ps:=full453) (all:=full461) (start:=946432) (finish:=945210)
    [3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259] rfl r453 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r469 : phi full469 14507166 = 944138 :=
  checkedBlock (x:=14507166) (ps:=full461) (all:=full469) (start:=945210) (finish:=944138)
    [3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329] rfl r461 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r477 : phi full477 14507166 = 943185 :=
  checkedBlock (x:=14507166) (ps:=full469) (all:=full477) (start:=944138) (finish:=943185)
    [3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389] rfl r469 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r485 : phi full485 14507166 = 942394 :=
  checkedBlock (x:=14507166) (ps:=full477) (all:=full485) (start:=943185) (finish:=942394)
    [3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463] rfl r477 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r493 : phi full493 14507166 = 941740 :=
  checkedBlock (x:=14507166) (ps:=full485) (all:=full493) (start:=942394) (finish:=941740)
    [3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529] rfl r485 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r501 : phi full501 14507166 = 941207 :=
  checkedBlock (x:=14507166) (ps:=full493) (all:=full501) (start:=941740) (finish:=941207)
    [3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581] rfl r493 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r509 : phi full509 14507166 = 940807 :=
  checkedBlock (x:=14507166) (ps:=full501) (all:=full509) (start:=941207) (finish:=940807)
    [3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637] rfl r501 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r517 : phi full517 14507166 = 940527 :=
  checkedBlock (x:=14507166) (ps:=full509) (all:=full517) (start:=940807) (finish:=940527)
    [3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701] rfl r509 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r525 : phi full525 14507166 = 940387 :=
  checkedBlock (x:=14507166) (ps:=full517) (all:=full525) (start:=940527) (finish:=940387)
    [3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769] rfl r517 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r533 : phi full533 14507166 = 940364 :=
  checkedBlock (x:=14507166) (ps:=full525) (all:=full533) (start:=940387) (finish:=940364)
    [3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847] rfl r525 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r541 : phi full541 14507166 = 940356 :=
  checkedBlock (x:=14507166) (ps:=full533) (all:=full541) (start:=940364) (finish:=940356)
    [3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911] rfl r533 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r549 : phi full549 14507166 = 940348 :=
  checkedBlock (x:=14507166) (ps:=full541) (all:=full549) (start:=940356) (finish:=940348)
    [3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967] rfl r541 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r550 : phi full550 14507166 = 940347 :=
  checkedBlock (x:=14507166) (ps:=full549) (all:=full550) (start:=940348) (finish:=940347)
    [3989] rfl r549 (by decide +kernel)

set_option maxRecDepth 12000 in
theorem rank : Nat.primeCounting 14507166 = 940896 :=
  of_rows (t:=14507166) (c:=940896) (a:=940347) (p:=4000) (ps:=full550) (b:=550)
    (by decide) (by decide) (by decide) listTo550 (by decide) r550 (by decide)

end A247824Certificate14507166
