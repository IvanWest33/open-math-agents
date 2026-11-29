import LegendreBlocks
import Primes4000

namespace A247824Certificate2382790
open A247824Legendre A247824PrimeLists A247824Primes4000
private theorem r0 : phi ps0 2382790 = 2382790 := rfl

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 2382790 = 407516 :=
  checkedBlock (x:=2382790) (ps:=ps0) (all:=ps8) (start:=2382790) (finish:=407516)
    [2, 3, 5, 7, 11, 13, 17, 19] rfl r0 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 2382790 = 324242 :=
  checkedBlock (x:=2382790) (ps:=ps8) (all:=ps16) (start:=407516) (finish:=324242)
    [23, 29, 31, 37, 41, 43, 47, 53] rfl r8 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 2382790 = 290315 :=
  checkedBlock (x:=2382790) (ps:=ps16) (all:=ps24) (start:=324242) (finish:=290315)
    [59, 61, 67, 71, 73, 79, 83, 89] rfl r16 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 2382790 = 270428 :=
  checkedBlock (x:=2382790) (ps:=ps24) (all:=ps32) (start:=290315) (finish:=270428)
    [97, 101, 103, 107, 109, 113, 127, 131] rfl r24 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 2382790 = 256241 :=
  checkedBlock (x:=2382790) (ps:=ps32) (all:=ps40) (start:=270428) (finish:=256241)
    [137, 139, 149, 151, 157, 163, 167, 173] rfl r32 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 2382790 = 244924 :=
  checkedBlock (x:=2382790) (ps:=ps40) (all:=ps48) (start:=256241) (finish:=244924)
    [179, 181, 191, 193, 197, 199, 211, 223] rfl r40 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 2382790 = 235620 :=
  checkedBlock (x:=2382790) (ps:=ps48) (all:=ps56) (start:=244924) (finish:=235620)
    [227, 229, 233, 239, 241, 251, 257, 263] rfl r48 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 2382790 = 227730 :=
  checkedBlock (x:=2382790) (ps:=ps56) (all:=ps64) (start:=235620) (finish:=227730)
    [269, 271, 277, 281, 283, 293, 307, 311] rfl r56 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 2382790 = 221031 :=
  checkedBlock (x:=2382790) (ps:=ps64) (all:=ps72) (start:=227730) (finish:=221031)
    [313, 317, 331, 337, 347, 349, 353, 359] rfl r64 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 2382790 = 215200 :=
  checkedBlock (x:=2382790) (ps:=ps72) (all:=ps80) (start:=221031) (finish:=215200)
    [367, 373, 379, 383, 389, 397, 401, 409] rfl r72 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 2382790 = 210089 :=
  checkedBlock (x:=2382790) (ps:=ps80) (all:=ps88) (start:=215200) (finish:=210089)
    [419, 421, 431, 433, 439, 443, 449, 457] rfl r80 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 2382790 = 205508 :=
  checkedBlock (x:=2382790) (ps:=ps88) (all:=ps96) (start:=210089) (finish:=205508)
    [461, 463, 467, 479, 487, 491, 499, 503] rfl r88 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 2382790 = 201493 :=
  checkedBlock (x:=2382790) (ps:=ps96) (all:=ps104) (start:=205508) (finish:=201493)
    [509, 521, 523, 541, 547, 557, 563, 569] rfl r96 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 2382790 = 197911 :=
  checkedBlock (x:=2382790) (ps:=ps104) (all:=ps112) (start:=201493) (finish:=197911)
    [571, 577, 587, 593, 599, 601, 607, 613] rfl r104 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 2382790 = 194670 :=
  checkedBlock (x:=2382790) (ps:=ps112) (all:=ps120) (start:=197911) (finish:=194670)
    [617, 619, 631, 641, 643, 647, 653, 659] rfl r112 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 2382790 = 191776 :=
  checkedBlock (x:=2382790) (ps:=ps120) (all:=ps128) (start:=194670) (finish:=191776)
    [661, 673, 677, 683, 691, 701, 709, 719] rfl r120 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 2382790 = 189210 :=
  checkedBlock (x:=2382790) (ps:=ps128) (all:=ps136) (start:=191776) (finish:=189210)
    [727, 733, 739, 743, 751, 757, 761, 769] rfl r128 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 2382790 = 186914 :=
  checkedBlock (x:=2382790) (ps:=ps136) (all:=ps144) (start:=189210) (finish:=186914)
    [773, 787, 797, 809, 811, 821, 823, 827] rfl r136 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r152 : phi ps152 2382790 = 184854 :=
  checkedBlock (x:=2382790) (ps:=ps144) (all:=ps152) (start:=186914) (finish:=184854)
    [829, 839, 853, 857, 859, 863, 877, 881] rfl r144 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r160 : phi ps160 2382790 = 183056 :=
  checkedBlock (x:=2382790) (ps:=ps152) (all:=ps160) (start:=184854) (finish:=183056)
    [883, 887, 907, 911, 919, 929, 937, 941] rfl r152 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r168 : phi ps168 2382790 = 181461 :=
  checkedBlock (x:=2382790) (ps:=ps160) (all:=ps168) (start:=183056) (finish:=181461)
    [947, 953, 967, 971, 977, 983, 991, 997] rfl r160 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r176 : phi ps176 2382790 = 180072 :=
  checkedBlock (x:=2382790) (ps:=ps168) (all:=ps176) (start:=181461) (finish:=180072)
    [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049] rfl r168 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r184 : phi ps184 2382790 = 178859 :=
  checkedBlock (x:=2382790) (ps:=ps176) (all:=ps184) (start:=180072) (finish:=178859)
    [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097] rfl r176 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r192 : phi ps192 2382790 = 177813 :=
  checkedBlock (x:=2382790) (ps:=ps184) (all:=ps192) (start:=178859) (finish:=177813)
    [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163] rfl r184 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r200 : phi ps200 2382790 = 176961 :=
  checkedBlock (x:=2382790) (ps:=ps192) (all:=ps200) (start:=177813) (finish:=176961)
    [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223] rfl r192 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r208 : phi ps208 2382790 = 176265 :=
  checkedBlock (x:=2382790) (ps:=ps200) (all:=ps208) (start:=176961) (finish:=176265)
    [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283] rfl r200 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r216 : phi ps216 2382790 = 175700 :=
  checkedBlock (x:=2382790) (ps:=ps208) (all:=ps216) (start:=176265) (finish:=175700)
    [1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321] rfl r208 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r224 : phi ps224 2382790 = 175296 :=
  checkedBlock (x:=2382790) (ps:=ps216) (all:=ps224) (start:=175700) (finish:=175296)
    [1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423] rfl r216 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r232 : phi ps232 2382790 = 175029 :=
  checkedBlock (x:=2382790) (ps:=ps224) (all:=ps232) (start:=175296) (finish:=175029)
    [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459] rfl r224 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r240 : phi ps240 2382790 = 174893 :=
  checkedBlock (x:=2382790) (ps:=ps232) (all:=ps240) (start:=175029) (finish:=174893)
    [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511] rfl r232 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r248 : phi ps248 2382790 = 174874 :=
  checkedBlock (x:=2382790) (ps:=ps240) (all:=ps248) (start:=174893) (finish:=174874)
    [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571] rfl r240 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r256 : phi ps256 2382790 = 174866 :=
  checkedBlock (x:=2382790) (ps:=ps248) (all:=ps256) (start:=174874) (finish:=174866)
    [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619] rfl r248 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r264 : phi ps264 2382790 = 174858 :=
  checkedBlock (x:=2382790) (ps:=ps256) (all:=ps264) (start:=174866) (finish:=174858)
    [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693] rfl r256 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r272 : phi ps272 2382790 = 174850 :=
  checkedBlock (x:=2382790) (ps:=ps264) (all:=ps272) (start:=174858) (finish:=174850)
    [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747] rfl r264 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r280 : phi ps280 2382790 = 174842 :=
  checkedBlock (x:=2382790) (ps:=ps272) (all:=ps280) (start:=174850) (finish:=174842)
    [1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811] rfl r272 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r288 : phi ps288 2382790 = 174834 :=
  checkedBlock (x:=2382790) (ps:=ps280) (all:=ps288) (start:=174842) (finish:=174834)
    [1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877] rfl r280 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r293 : phi ps293 2382790 = 174829 :=
  checkedBlock (x:=2382790) (ps:=ps288) (all:=ps293) (start:=174834) (finish:=174829)
    [1879, 1889, 1901, 1907, 1913] rfl r288 (by decide +kernel)

set_option maxRecDepth 12000 in
theorem rank : Nat.primeCounting 2382790 = 175121 :=
  of_rows (t:=2382790) (c:=175121) (a:=174829) (p:=1917) (ps:=ps293) (b:=293)
    (by decide) (by decide) (by decide) list1917 (by decide) r293 (by decide)

end A247824Certificate2382790
