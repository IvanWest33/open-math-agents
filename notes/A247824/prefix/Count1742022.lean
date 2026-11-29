import LegendreBlocks
import Primes4000

namespace A247824Certificate1742022
open A247824Legendre A247824PrimeLists A247824Primes4000
private theorem r0 : phi ps0 1742022 = 1742022 := rfl

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 1742022 = 297930 :=
  checkedBlock (x:=1742022) (ps:=ps0) (all:=ps8) (start:=1742022) (finish:=297930)
    [2, 3, 5, 7, 11, 13, 17, 19] rfl r0 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 1742022 = 237094 :=
  checkedBlock (x:=1742022) (ps:=ps8) (all:=ps16) (start:=297930) (finish:=237094)
    [23, 29, 31, 37, 41, 43, 47, 53] rfl r8 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 1742022 = 212375 :=
  checkedBlock (x:=1742022) (ps:=ps16) (all:=ps24) (start:=237094) (finish:=212375)
    [59, 61, 67, 71, 73, 79, 83, 89] rfl r16 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 1742022 = 197627 :=
  checkedBlock (x:=1742022) (ps:=ps24) (all:=ps32) (start:=212375) (finish:=197627)
    [97, 101, 103, 107, 109, 113, 127, 131] rfl r24 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 1742022 = 186936 :=
  checkedBlock (x:=1742022) (ps:=ps32) (all:=ps40) (start:=197627) (finish:=186936)
    [137, 139, 149, 151, 157, 163, 167, 173] rfl r32 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 1742022 = 178422 :=
  checkedBlock (x:=1742022) (ps:=ps40) (all:=ps48) (start:=186936) (finish:=178422)
    [179, 181, 191, 193, 197, 199, 211, 223] rfl r40 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 1742022 = 171473 :=
  checkedBlock (x:=1742022) (ps:=ps48) (all:=ps56) (start:=178422) (finish:=171473)
    [227, 229, 233, 239, 241, 251, 257, 263] rfl r48 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 1742022 = 165574 :=
  checkedBlock (x:=1742022) (ps:=ps56) (all:=ps64) (start:=171473) (finish:=165574)
    [269, 271, 277, 281, 283, 293, 307, 311] rfl r56 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 1742022 = 160613 :=
  checkedBlock (x:=1742022) (ps:=ps64) (all:=ps72) (start:=165574) (finish:=160613)
    [313, 317, 331, 337, 347, 349, 353, 359] rfl r64 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 1742022 = 156321 :=
  checkedBlock (x:=1742022) (ps:=ps72) (all:=ps80) (start:=160613) (finish:=156321)
    [367, 373, 379, 383, 389, 397, 401, 409] rfl r72 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 1742022 = 152566 :=
  checkedBlock (x:=1742022) (ps:=ps80) (all:=ps88) (start:=156321) (finish:=152566)
    [419, 421, 431, 433, 439, 443, 449, 457] rfl r80 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 1742022 = 149244 :=
  checkedBlock (x:=1742022) (ps:=ps88) (all:=ps96) (start:=152566) (finish:=149244)
    [461, 463, 467, 479, 487, 491, 499, 503] rfl r88 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 1742022 = 146382 :=
  checkedBlock (x:=1742022) (ps:=ps96) (all:=ps104) (start:=149244) (finish:=146382)
    [509, 521, 523, 541, 547, 557, 563, 569] rfl r96 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 1742022 = 143847 :=
  checkedBlock (x:=1742022) (ps:=ps104) (all:=ps112) (start:=146382) (finish:=143847)
    [571, 577, 587, 593, 599, 601, 607, 613] rfl r104 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 1742022 = 141593 :=
  checkedBlock (x:=1742022) (ps:=ps112) (all:=ps120) (start:=143847) (finish:=141593)
    [617, 619, 631, 641, 643, 647, 653, 659] rfl r112 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 1742022 = 139609 :=
  checkedBlock (x:=1742022) (ps:=ps120) (all:=ps128) (start:=141593) (finish:=139609)
    [661, 673, 677, 683, 691, 701, 709, 719] rfl r120 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 1742022 = 137888 :=
  checkedBlock (x:=1742022) (ps:=ps128) (all:=ps136) (start:=139609) (finish:=137888)
    [727, 733, 739, 743, 751, 757, 761, 769] rfl r128 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 1742022 = 136400 :=
  checkedBlock (x:=1742022) (ps:=ps136) (all:=ps144) (start:=137888) (finish:=136400)
    [773, 787, 797, 809, 811, 821, 823, 827] rfl r136 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r152 : phi ps152 1742022 = 135116 :=
  checkedBlock (x:=1742022) (ps:=ps144) (all:=ps152) (start:=136400) (finish:=135116)
    [829, 839, 853, 857, 859, 863, 877, 881] rfl r144 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r160 : phi ps160 1742022 = 134030 :=
  checkedBlock (x:=1742022) (ps:=ps152) (all:=ps160) (start:=135116) (finish:=134030)
    [883, 887, 907, 911, 919, 929, 937, 941] rfl r152 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r168 : phi ps168 1742022 = 133115 :=
  checkedBlock (x:=1742022) (ps:=ps160) (all:=ps168) (start:=134030) (finish:=133115)
    [947, 953, 967, 971, 977, 983, 991, 997] rfl r160 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r176 : phi ps176 1742022 = 132361 :=
  checkedBlock (x:=1742022) (ps:=ps168) (all:=ps176) (start:=133115) (finish:=132361)
    [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049] rfl r168 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r184 : phi ps184 1742022 = 131751 :=
  checkedBlock (x:=1742022) (ps:=ps176) (all:=ps184) (start:=132361) (finish:=131751)
    [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097] rfl r176 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r192 : phi ps192 1742022 = 131298 :=
  checkedBlock (x:=1742022) (ps:=ps184) (all:=ps192) (start:=131751) (finish:=131298)
    [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163] rfl r184 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r200 : phi ps200 1742022 = 131015 :=
  checkedBlock (x:=1742022) (ps:=ps192) (all:=ps200) (start:=131298) (finish:=131015)
    [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223] rfl r192 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r208 : phi ps208 1742022 = 130872 :=
  checkedBlock (x:=1742022) (ps:=ps200) (all:=ps208) (start:=131015) (finish:=130872)
    [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283] rfl r200 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r216 : phi ps216 1742022 = 130824 :=
  checkedBlock (x:=1742022) (ps:=ps208) (all:=ps216) (start:=130872) (finish:=130824)
    [1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321] rfl r208 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r224 : phi ps224 1742022 = 130816 :=
  checkedBlock (x:=1742022) (ps:=ps216) (all:=ps224) (start:=130824) (finish:=130816)
    [1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423] rfl r216 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r232 : phi ps232 1742022 = 130808 :=
  checkedBlock (x:=1742022) (ps:=ps224) (all:=ps232) (start:=130816) (finish:=130808)
    [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459] rfl r224 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r240 : phi ps240 1742022 = 130800 :=
  checkedBlock (x:=1742022) (ps:=ps232) (all:=ps240) (start:=130808) (finish:=130800)
    [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511] rfl r232 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r248 : phi ps248 1742022 = 130792 :=
  checkedBlock (x:=1742022) (ps:=ps240) (all:=ps248) (start:=130800) (finish:=130792)
    [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571] rfl r240 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r256 : phi ps256 1742022 = 130784 :=
  checkedBlock (x:=1742022) (ps:=ps248) (all:=ps256) (start:=130792) (finish:=130784)
    [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619] rfl r248 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r264 : phi ps264 1742022 = 130776 :=
  checkedBlock (x:=1742022) (ps:=ps256) (all:=ps264) (start:=130784) (finish:=130776)
    [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693] rfl r256 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r272 : phi ps272 1742022 = 130768 :=
  checkedBlock (x:=1742022) (ps:=ps264) (all:=ps272) (start:=130776) (finish:=130768)
    [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747] rfl r264 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r280 : phi ps280 1742022 = 130760 :=
  checkedBlock (x:=1742022) (ps:=ps272) (all:=ps280) (start:=130768) (finish:=130760)
    [1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811] rfl r272 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r288 : phi ps288 1742022 = 130752 :=
  checkedBlock (x:=1742022) (ps:=ps280) (all:=ps288) (start:=130760) (finish:=130752)
    [1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877] rfl r280 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r293 : phi ps293 1742022 = 130747 :=
  checkedBlock (x:=1742022) (ps:=ps288) (all:=ps293) (start:=130752) (finish:=130747)
    [1879, 1889, 1901, 1907, 1913] rfl r288 (by decide +kernel)

set_option maxRecDepth 12000 in
theorem rank : Nat.primeCounting 1742022 = 131039 :=
  of_rows (t:=1742022) (c:=131039) (a:=130747) (p:=1917) (ps:=ps293) (b:=293)
    (by decide) (by decide) (by decide) list1917 (by decide) r293 (by decide)

end A247824Certificate1742022
