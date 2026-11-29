import LegendreBlocks
import Primes4000

namespace A247824Certificate3088102
open A247824Legendre A247824PrimeLists A247824Primes4000
private theorem r0 : phi ps0 3088102 = 3088102 := rfl

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 3088102 = 528142 :=
  checkedBlock (x:=3088102) (ps:=ps0) (all:=ps8) (start:=3088102) (finish:=528142)
    [2, 3, 5, 7, 11, 13, 17, 19] rfl r0 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 3088102 = 420190 :=
  checkedBlock (x:=3088102) (ps:=ps8) (all:=ps16) (start:=528142) (finish:=420190)
    [23, 29, 31, 37, 41, 43, 47, 53] rfl r8 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 3088102 = 376051 :=
  checkedBlock (x:=3088102) (ps:=ps16) (all:=ps24) (start:=420190) (finish:=376051)
    [59, 61, 67, 71, 73, 79, 83, 89] rfl r16 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 3088102 = 350426 :=
  checkedBlock (x:=3088102) (ps:=ps24) (all:=ps32) (start:=376051) (finish:=350426)
    [97, 101, 103, 107, 109, 113, 127, 131] rfl r24 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 3088102 = 332492 :=
  checkedBlock (x:=3088102) (ps:=ps32) (all:=ps40) (start:=350426) (finish:=332492)
    [137, 139, 149, 151, 157, 163, 167, 173] rfl r32 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 3088102 = 318148 :=
  checkedBlock (x:=3088102) (ps:=ps40) (all:=ps48) (start:=332492) (finish:=318148)
    [179, 181, 191, 193, 197, 199, 211, 223] rfl r40 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 3088102 = 306386 :=
  checkedBlock (x:=3088102) (ps:=ps48) (all:=ps56) (start:=318148) (finish:=306386)
    [227, 229, 233, 239, 241, 251, 257, 263] rfl r48 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 3088102 = 296341 :=
  checkedBlock (x:=3088102) (ps:=ps56) (all:=ps64) (start:=306386) (finish:=296341)
    [269, 271, 277, 281, 283, 293, 307, 311] rfl r56 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 3088102 = 287793 :=
  checkedBlock (x:=3088102) (ps:=ps64) (all:=ps72) (start:=296341) (finish:=287793)
    [313, 317, 331, 337, 347, 349, 353, 359] rfl r64 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 3088102 = 280341 :=
  checkedBlock (x:=3088102) (ps:=ps72) (all:=ps80) (start:=287793) (finish:=280341)
    [367, 373, 379, 383, 389, 397, 401, 409] rfl r72 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 3088102 = 273745 :=
  checkedBlock (x:=3088102) (ps:=ps80) (all:=ps88) (start:=280341) (finish:=273745)
    [419, 421, 431, 433, 439, 443, 449, 457] rfl r80 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 3088102 = 267810 :=
  checkedBlock (x:=3088102) (ps:=ps88) (all:=ps96) (start:=273745) (finish:=267810)
    [461, 463, 467, 479, 487, 491, 499, 503] rfl r88 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 3088102 = 262587 :=
  checkedBlock (x:=3088102) (ps:=ps96) (all:=ps104) (start:=267810) (finish:=262587)
    [509, 521, 523, 541, 547, 557, 563, 569] rfl r96 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 3088102 = 257903 :=
  checkedBlock (x:=3088102) (ps:=ps104) (all:=ps112) (start:=262587) (finish:=257903)
    [571, 577, 587, 593, 599, 601, 607, 613] rfl r104 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 3088102 = 253620 :=
  checkedBlock (x:=3088102) (ps:=ps112) (all:=ps120) (start:=257903) (finish:=253620)
    [617, 619, 631, 641, 643, 647, 653, 659] rfl r112 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 3088102 = 249728 :=
  checkedBlock (x:=3088102) (ps:=ps120) (all:=ps128) (start:=253620) (finish:=249728)
    [661, 673, 677, 683, 691, 701, 709, 719] rfl r120 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 3088102 = 246227 :=
  checkedBlock (x:=3088102) (ps:=ps128) (all:=ps136) (start:=249728) (finish:=246227)
    [727, 733, 739, 743, 751, 757, 761, 769] rfl r128 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 3088102 = 243081 :=
  checkedBlock (x:=3088102) (ps:=ps136) (all:=ps144) (start:=246227) (finish:=243081)
    [773, 787, 797, 809, 811, 821, 823, 827] rfl r136 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r152 : phi ps152 3088102 = 240228 :=
  checkedBlock (x:=3088102) (ps:=ps144) (all:=ps152) (start:=243081) (finish:=240228)
    [829, 839, 853, 857, 859, 863, 877, 881] rfl r144 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r160 : phi ps160 3088102 = 237669 :=
  checkedBlock (x:=3088102) (ps:=ps152) (all:=ps160) (start:=240228) (finish:=237669)
    [883, 887, 907, 911, 919, 929, 937, 941] rfl r152 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r168 : phi ps168 3088102 = 235373 :=
  checkedBlock (x:=3088102) (ps:=ps160) (all:=ps168) (start:=237669) (finish:=235373)
    [947, 953, 967, 971, 977, 983, 991, 997] rfl r160 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r176 : phi ps176 3088102 = 233285 :=
  checkedBlock (x:=3088102) (ps:=ps168) (all:=ps176) (start:=235373) (finish:=233285)
    [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049] rfl r168 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r184 : phi ps184 3088102 = 231390 :=
  checkedBlock (x:=3088102) (ps:=ps176) (all:=ps184) (start:=233285) (finish:=231390)
    [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097] rfl r176 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r192 : phi ps192 3088102 = 229710 :=
  checkedBlock (x:=3088102) (ps:=ps184) (all:=ps192) (start:=231390) (finish:=229710)
    [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163] rfl r184 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r200 : phi ps200 3088102 = 228265 :=
  checkedBlock (x:=3088102) (ps:=ps192) (all:=ps200) (start:=229710) (finish:=228265)
    [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223] rfl r192 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r208 : phi ps208 3088102 = 226980 :=
  checkedBlock (x:=3088102) (ps:=ps200) (all:=ps208) (start:=228265) (finish:=226980)
    [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283] rfl r200 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r216 : phi ps216 3088102 = 225858 :=
  checkedBlock (x:=3088102) (ps:=ps208) (all:=ps216) (start:=226980) (finish:=225858)
    [1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321] rfl r208 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r224 : phi ps224 3088102 = 224944 :=
  checkedBlock (x:=3088102) (ps:=ps216) (all:=ps224) (start:=225858) (finish:=224944)
    [1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423] rfl r216 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r232 : phi ps232 3088102 = 224177 :=
  checkedBlock (x:=3088102) (ps:=ps224) (all:=ps232) (start:=224944) (finish:=224177)
    [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459] rfl r224 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r240 : phi ps240 3088102 = 223555 :=
  checkedBlock (x:=3088102) (ps:=ps232) (all:=ps240) (start:=224177) (finish:=223555)
    [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511] rfl r232 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r248 : phi ps248 3088102 = 223085 :=
  checkedBlock (x:=3088102) (ps:=ps240) (all:=ps248) (start:=223555) (finish:=223085)
    [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571] rfl r240 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r256 : phi ps256 3088102 = 222737 :=
  checkedBlock (x:=3088102) (ps:=ps248) (all:=ps256) (start:=223085) (finish:=222737)
    [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619] rfl r248 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r264 : phi ps264 3088102 = 222521 :=
  checkedBlock (x:=3088102) (ps:=ps256) (all:=ps264) (start:=222737) (finish:=222521)
    [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693] rfl r256 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r272 : phi ps272 3088102 = 222435 :=
  checkedBlock (x:=3088102) (ps:=ps264) (all:=ps272) (start:=222521) (finish:=222435)
    [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747] rfl r264 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r280 : phi ps280 3088102 = 222425 :=
  checkedBlock (x:=3088102) (ps:=ps272) (all:=ps280) (start:=222435) (finish:=222425)
    [1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811] rfl r272 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r288 : phi ps288 3088102 = 222417 :=
  checkedBlock (x:=3088102) (ps:=ps280) (all:=ps288) (start:=222425) (finish:=222417)
    [1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877] rfl r280 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r293 : phi ps293 3088102 = 222412 :=
  checkedBlock (x:=3088102) (ps:=ps288) (all:=ps293) (start:=222417) (finish:=222412)
    [1879, 1889, 1901, 1907, 1913] rfl r288 (by decide +kernel)

set_option maxRecDepth 12000 in
theorem rank : Nat.primeCounting 3088102 = 222704 :=
  of_rows (t:=3088102) (c:=222704) (a:=222412) (p:=1917) (ps:=ps293) (b:=293)
    (by decide) (by decide) (by decide) list1917 (by decide) r293 (by decide)

end A247824Certificate3088102
