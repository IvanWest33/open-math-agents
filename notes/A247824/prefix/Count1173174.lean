import LegendreBlocks
import Primes4000

namespace A247824Certificate1173174
open A247824Legendre A247824PrimeLists A247824Primes4000
private theorem r0 : phi ps0 1173174 = 1173174 := rfl

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 1173174 = 200643 :=
  checkedBlock (x:=1173174) (ps:=ps0) (all:=ps8) (start:=1173174) (finish:=200643)
    [2, 3, 5, 7, 11, 13, 17, 19] rfl r0 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 1173174 = 159724 :=
  checkedBlock (x:=1173174) (ps:=ps8) (all:=ps16) (start:=200643) (finish:=159724)
    [23, 29, 31, 37, 41, 43, 47, 53] rfl r8 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 1173174 = 143117 :=
  checkedBlock (x:=1173174) (ps:=ps16) (all:=ps24) (start:=159724) (finish:=143117)
    [59, 61, 67, 71, 73, 79, 83, 89] rfl r16 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 1173174 = 132911 :=
  checkedBlock (x:=1173174) (ps:=ps24) (all:=ps32) (start:=143117) (finish:=132911)
    [97, 101, 103, 107, 109, 113, 127, 131] rfl r24 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 1173174 = 125446 :=
  checkedBlock (x:=1173174) (ps:=ps32) (all:=ps40) (start:=132911) (finish:=125446)
    [137, 139, 149, 151, 157, 163, 167, 173] rfl r32 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 1173174 = 119520 :=
  checkedBlock (x:=1173174) (ps:=ps40) (all:=ps48) (start:=125446) (finish:=119520)
    [179, 181, 191, 193, 197, 199, 211, 223] rfl r40 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 1173174 = 114715 :=
  checkedBlock (x:=1173174) (ps:=ps48) (all:=ps56) (start:=119520) (finish:=114715)
    [227, 229, 233, 239, 241, 251, 257, 263] rfl r48 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 1173174 = 110667 :=
  checkedBlock (x:=1173174) (ps:=ps56) (all:=ps64) (start:=114715) (finish:=110667)
    [269, 271, 277, 281, 283, 293, 307, 311] rfl r56 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 1173174 = 107299 :=
  checkedBlock (x:=1173174) (ps:=ps64) (all:=ps72) (start:=110667) (finish:=107299)
    [313, 317, 331, 337, 347, 349, 353, 359] rfl r64 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 1173174 = 104422 :=
  checkedBlock (x:=1173174) (ps:=ps72) (all:=ps80) (start:=107299) (finish:=104422)
    [367, 373, 379, 383, 389, 397, 401, 409] rfl r72 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 1173174 = 101956 :=
  checkedBlock (x:=1173174) (ps:=ps80) (all:=ps88) (start:=104422) (finish:=101956)
    [419, 421, 431, 433, 439, 443, 449, 457] rfl r80 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 1173174 = 99802 :=
  checkedBlock (x:=1173174) (ps:=ps88) (all:=ps96) (start:=101956) (finish:=99802)
    [461, 463, 467, 479, 487, 491, 499, 503] rfl r88 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 1173174 = 97988 :=
  checkedBlock (x:=1173174) (ps:=ps96) (all:=ps104) (start:=99802) (finish:=97988)
    [509, 521, 523, 541, 547, 557, 563, 569] rfl r96 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 1173174 = 96441 :=
  checkedBlock (x:=1173174) (ps:=ps104) (all:=ps112) (start:=97988) (finish:=96441)
    [571, 577, 587, 593, 599, 601, 607, 613] rfl r104 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 1173174 = 95098 :=
  checkedBlock (x:=1173174) (ps:=ps112) (all:=ps120) (start:=96441) (finish:=95098)
    [617, 619, 631, 641, 643, 647, 653, 659] rfl r112 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 1173174 = 93952 :=
  checkedBlock (x:=1173174) (ps:=ps120) (all:=ps128) (start:=95098) (finish:=93952)
    [661, 673, 677, 683, 691, 701, 709, 719] rfl r120 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 1173174 = 93019 :=
  checkedBlock (x:=1173174) (ps:=ps128) (all:=ps136) (start:=93952) (finish:=93019)
    [727, 733, 739, 743, 751, 757, 761, 769] rfl r128 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 1173174 = 92288 :=
  checkedBlock (x:=1173174) (ps:=ps136) (all:=ps144) (start:=93019) (finish:=92288)
    [773, 787, 797, 809, 811, 821, 823, 827] rfl r136 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r152 : phi ps152 1173174 = 91708 :=
  checkedBlock (x:=1173174) (ps:=ps144) (all:=ps152) (start:=92288) (finish:=91708)
    [829, 839, 853, 857, 859, 863, 877, 881] rfl r144 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r160 : phi ps160 1173174 = 91276 :=
  checkedBlock (x:=1173174) (ps:=ps152) (all:=ps160) (start:=91708) (finish:=91276)
    [883, 887, 907, 911, 919, 929, 937, 941] rfl r152 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r168 : phi ps168 1173174 = 90997 :=
  checkedBlock (x:=1173174) (ps:=ps160) (all:=ps168) (start:=91276) (finish:=90997)
    [947, 953, 967, 971, 977, 983, 991, 997] rfl r160 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r176 : phi ps176 1173174 = 90846 :=
  checkedBlock (x:=1173174) (ps:=ps168) (all:=ps176) (start:=90997) (finish:=90846)
    [1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049] rfl r168 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r184 : phi ps184 1173174 = 90808 :=
  checkedBlock (x:=1173174) (ps:=ps176) (all:=ps184) (start:=90846) (finish:=90808)
    [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097] rfl r176 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r192 : phi ps192 1173174 = 90800 :=
  checkedBlock (x:=1173174) (ps:=ps184) (all:=ps192) (start:=90808) (finish:=90800)
    [1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163] rfl r184 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r200 : phi ps200 1173174 = 90792 :=
  checkedBlock (x:=1173174) (ps:=ps192) (all:=ps200) (start:=90800) (finish:=90792)
    [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223] rfl r192 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r208 : phi ps208 1173174 = 90784 :=
  checkedBlock (x:=1173174) (ps:=ps200) (all:=ps208) (start:=90792) (finish:=90784)
    [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283] rfl r200 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r216 : phi ps216 1173174 = 90776 :=
  checkedBlock (x:=1173174) (ps:=ps208) (all:=ps216) (start:=90784) (finish:=90776)
    [1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321] rfl r208 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r224 : phi ps224 1173174 = 90768 :=
  checkedBlock (x:=1173174) (ps:=ps216) (all:=ps224) (start:=90776) (finish:=90768)
    [1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423] rfl r216 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r232 : phi ps232 1173174 = 90760 :=
  checkedBlock (x:=1173174) (ps:=ps224) (all:=ps232) (start:=90768) (finish:=90760)
    [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459] rfl r224 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r240 : phi ps240 1173174 = 90752 :=
  checkedBlock (x:=1173174) (ps:=ps232) (all:=ps240) (start:=90760) (finish:=90752)
    [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511] rfl r232 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r248 : phi ps248 1173174 = 90744 :=
  checkedBlock (x:=1173174) (ps:=ps240) (all:=ps248) (start:=90752) (finish:=90744)
    [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571] rfl r240 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r256 : phi ps256 1173174 = 90736 :=
  checkedBlock (x:=1173174) (ps:=ps248) (all:=ps256) (start:=90744) (finish:=90736)
    [1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619] rfl r248 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r264 : phi ps264 1173174 = 90728 :=
  checkedBlock (x:=1173174) (ps:=ps256) (all:=ps264) (start:=90736) (finish:=90728)
    [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693] rfl r256 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r272 : phi ps272 1173174 = 90720 :=
  checkedBlock (x:=1173174) (ps:=ps264) (all:=ps272) (start:=90728) (finish:=90720)
    [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747] rfl r264 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r280 : phi ps280 1173174 = 90712 :=
  checkedBlock (x:=1173174) (ps:=ps272) (all:=ps280) (start:=90720) (finish:=90712)
    [1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811] rfl r272 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r288 : phi ps288 1173174 = 90704 :=
  checkedBlock (x:=1173174) (ps:=ps280) (all:=ps288) (start:=90712) (finish:=90704)
    [1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877] rfl r280 (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem r293 : phi ps293 1173174 = 90699 :=
  checkedBlock (x:=1173174) (ps:=ps288) (all:=ps293) (start:=90704) (finish:=90699)
    [1879, 1889, 1901, 1907, 1913] rfl r288 (by decide +kernel)

set_option maxRecDepth 12000 in
theorem rank : Nat.primeCounting 1173174 = 90991 :=
  of_rows (t:=1173174) (c:=90991) (a:=90699) (p:=1917) (ps:=ps293) (b:=293)
    (by decide) (by decide) (by decide) list1917 (by decide) r293 (by decide)

end A247824Certificate1173174
