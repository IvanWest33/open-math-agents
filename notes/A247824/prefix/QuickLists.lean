import Legendre

namespace A247824PrimeLists

def ps0 : List ℕ := []
def ps1 : List ℕ := 2::ps0
def ps2 : List ℕ := 3::ps1
def ps3 : List ℕ := 5::ps2
def ps4 : List ℕ := 7::ps3
def ps5 : List ℕ := 11::ps4
def ps6 : List ℕ := 13::ps5
def ps7 : List ℕ := 17::ps6
def ps8 : List ℕ := 19::ps7
def ps9 : List ℕ := 23::ps8
def ps10 : List ℕ := 29::ps9
def ps11 : List ℕ := 31::ps10
def ps12 : List ℕ := 37::ps11
def ps13 : List ℕ := 41::ps12
def ps14 : List ℕ := 43::ps13
def ps15 : List ℕ := 47::ps14
def ps16 : List ℕ := 53::ps15
def ps17 : List ℕ := 59::ps16
def ps18 : List ℕ := 61::ps17
def ps19 : List ℕ := 67::ps18
def ps20 : List ℕ := 71::ps19
def ps21 : List ℕ := 73::ps20
def ps22 : List ℕ := 79::ps21
def ps23 : List ℕ := 83::ps22
def ps24 : List ℕ := 89::ps23
def ps25 : List ℕ := 97::ps24
def ps26 : List ℕ := 101::ps25
def ps27 : List ℕ := 103::ps26
def ps28 : List ℕ := 107::ps27
def ps29 : List ℕ := 109::ps28
def ps30 : List ℕ := 113::ps29
def ps31 : List ℕ := 127::ps30
def ps32 : List ℕ := 131::ps31
def ps33 : List ℕ := 137::ps32
def ps34 : List ℕ := 139::ps33
def ps35 : List ℕ := 149::ps34
def ps36 : List ℕ := 151::ps35
def ps37 : List ℕ := 157::ps36
def ps38 : List ℕ := 163::ps37
def ps39 : List ℕ := 167::ps38
def ps40 : List ℕ := 173::ps39
def ps41 : List ℕ := 179::ps40
def ps42 : List ℕ := 181::ps41
def ps43 : List ℕ := 191::ps42
def ps44 : List ℕ := 193::ps43
def ps45 : List ℕ := 197::ps44
def ps46 : List ℕ := 199::ps45
def ps47 : List ℕ := 211::ps46
def ps48 : List ℕ := 223::ps47
def ps49 : List ℕ := 227::ps48
def ps50 : List ℕ := 229::ps49
def ps51 : List ℕ := 233::ps50
def ps52 : List ℕ := 239::ps51
def ps53 : List ℕ := 241::ps52
def ps54 : List ℕ := 251::ps53
def ps55 : List ℕ := 257::ps54
def ps56 : List ℕ := 263::ps55
def ps57 : List ℕ := 269::ps56
def ps58 : List ℕ := 271::ps57
def ps59 : List ℕ := 277::ps58
def ps60 : List ℕ := 281::ps59
def ps61 : List ℕ := 283::ps60
def ps62 : List ℕ := 293::ps61
def ps63 : List ℕ := 307::ps62
def ps64 : List ℕ := 311::ps63
def ps65 : List ℕ := 313::ps64
def ps66 : List ℕ := 317::ps65
def ps67 : List ℕ := 331::ps66
def ps68 : List ℕ := 337::ps67
def ps69 : List ℕ := 347::ps68
def ps70 : List ℕ := 349::ps69
def ps71 : List ℕ := 353::ps70
def ps72 : List ℕ := 359::ps71
def ps73 : List ℕ := 367::ps72
def ps74 : List ℕ := 373::ps73
def ps75 : List ℕ := 379::ps74
def ps76 : List ℕ := 383::ps75
def ps77 : List ℕ := 389::ps76
def ps78 : List ℕ := 397::ps77
def ps79 : List ℕ := 401::ps78
def ps80 : List ℕ := 409::ps79
def ps81 : List ℕ := 419::ps80
def ps82 : List ℕ := 421::ps81
def ps83 : List ℕ := 431::ps82
def ps84 : List ℕ := 433::ps83
def ps85 : List ℕ := 439::ps84
def ps86 : List ℕ := 443::ps85
def ps87 : List ℕ := 449::ps86
def ps88 : List ℕ := 457::ps87
def ps89 : List ℕ := 461::ps88
def ps90 : List ℕ := 463::ps89
def ps91 : List ℕ := 467::ps90
def ps92 : List ℕ := 479::ps91
def ps93 : List ℕ := 487::ps92
def ps94 : List ℕ := 491::ps93
def ps95 : List ℕ := 499::ps94
def ps96 : List ℕ := 503::ps95
def ps97 : List ℕ := 509::ps96
def ps98 : List ℕ := 521::ps97
def ps99 : List ℕ := 523::ps98
def ps100 : List ℕ := 541::ps99
def ps101 : List ℕ := 547::ps100
def ps102 : List ℕ := 557::ps101
def ps103 : List ℕ := 563::ps102
def ps104 : List ℕ := 569::ps103
def ps105 : List ℕ := 571::ps104
def ps106 : List ℕ := 577::ps105
def ps107 : List ℕ := 587::ps106
def ps108 : List ℕ := 593::ps107
def ps109 : List ℕ := 599::ps108
def ps110 : List ℕ := 601::ps109
def ps111 : List ℕ := 607::ps110
def ps112 : List ℕ := 613::ps111
def ps113 : List ℕ := 617::ps112
def ps114 : List ℕ := 619::ps113
def ps115 : List ℕ := 631::ps114
def ps116 : List ℕ := 641::ps115
def ps117 : List ℕ := 643::ps116
def ps118 : List ℕ := 647::ps117
def ps119 : List ℕ := 653::ps118
def ps120 : List ℕ := 659::ps119
def ps121 : List ℕ := 661::ps120
def ps122 : List ℕ := 673::ps121
def ps123 : List ℕ := 677::ps122
def ps124 : List ℕ := 683::ps123
def ps125 : List ℕ := 691::ps124
def ps126 : List ℕ := 701::ps125
def ps127 : List ℕ := 709::ps126
def ps128 : List ℕ := 719::ps127
def ps129 : List ℕ := 727::ps128
def ps130 : List ℕ := 733::ps129
def ps131 : List ℕ := 739::ps130
def ps132 : List ℕ := 743::ps131
def ps133 : List ℕ := 751::ps132
def ps134 : List ℕ := 757::ps133
def ps135 : List ℕ := 761::ps134
def ps136 : List ℕ := 769::ps135
def ps137 : List ℕ := 773::ps136
def ps138 : List ℕ := 787::ps137
def ps139 : List ℕ := 797::ps138
def ps140 : List ℕ := 809::ps139
def ps141 : List ℕ := 811::ps140
def ps142 : List ℕ := 821::ps141
def ps143 : List ℕ := 823::ps142
def ps144 : List ℕ := 827::ps143
def ps145 : List ℕ := 829::ps144
def ps146 : List ℕ := 839::ps145
def ps147 : List ℕ := 853::ps146
def ps148 : List ℕ := 857::ps147
def ps149 : List ℕ := 859::ps148
def ps150 : List ℕ := 863::ps149
def ps151 : List ℕ := 877::ps150
def ps152 : List ℕ := 881::ps151
def ps153 : List ℕ := 883::ps152
def ps154 : List ℕ := 887::ps153
def ps155 : List ℕ := 907::ps154
def ps156 : List ℕ := 911::ps155
def ps157 : List ℕ := 919::ps156
def ps158 : List ℕ := 929::ps157
def ps159 : List ℕ := 937::ps158
def ps160 : List ℕ := 941::ps159
def ps161 : List ℕ := 947::ps160
def ps162 : List ℕ := 953::ps161
def ps163 : List ℕ := 967::ps162
def ps164 : List ℕ := 971::ps163
def ps165 : List ℕ := 977::ps164
def ps166 : List ℕ := 983::ps165
def ps167 : List ℕ := 991::ps166
def ps168 : List ℕ := 997::ps167
def ps169 : List ℕ := 1009::ps168
def ps170 : List ℕ := 1013::ps169
def ps171 : List ℕ := 1019::ps170
def ps172 : List ℕ := 1021::ps171
def ps173 : List ℕ := 1031::ps172
def ps174 : List ℕ := 1033::ps173
def ps175 : List ℕ := 1039::ps174
def ps176 : List ℕ := 1049::ps175
def ps177 : List ℕ := 1051::ps176
def ps178 : List ℕ := 1061::ps177
def ps179 : List ℕ := 1063::ps178
def ps180 : List ℕ := 1069::ps179
def ps181 : List ℕ := 1087::ps180
def ps182 : List ℕ := 1091::ps181
def ps183 : List ℕ := 1093::ps182
def ps184 : List ℕ := 1097::ps183
def ps185 : List ℕ := 1103::ps184
def ps186 : List ℕ := 1109::ps185
def ps187 : List ℕ := 1117::ps186
def ps188 : List ℕ := 1123::ps187
def ps189 : List ℕ := 1129::ps188
def ps190 : List ℕ := 1151::ps189
def ps191 : List ℕ := 1153::ps190
def ps192 : List ℕ := 1163::ps191
def ps193 : List ℕ := 1171::ps192
def ps194 : List ℕ := 1181::ps193
def ps195 : List ℕ := 1187::ps194
def ps196 : List ℕ := 1193::ps195
def ps197 : List ℕ := 1201::ps196
def ps198 : List ℕ := 1213::ps197
def ps199 : List ℕ := 1217::ps198
def ps200 : List ℕ := 1223::ps199
def ps201 : List ℕ := 1229::ps200
def ps202 : List ℕ := 1231::ps201
def ps203 : List ℕ := 1237::ps202
def ps204 : List ℕ := 1249::ps203
def ps205 : List ℕ := 1259::ps204
def ps206 : List ℕ := 1277::ps205
def ps207 : List ℕ := 1279::ps206
def ps208 : List ℕ := 1283::ps207
def ps209 : List ℕ := 1289::ps208
def ps210 : List ℕ := 1291::ps209
def ps211 : List ℕ := 1297::ps210
def ps212 : List ℕ := 1301::ps211
def ps213 : List ℕ := 1303::ps212
def ps214 : List ℕ := 1307::ps213
def ps215 : List ℕ := 1319::ps214
def ps216 : List ℕ := 1321::ps215
def ps217 : List ℕ := 1327::ps216
def ps218 : List ℕ := 1361::ps217
def ps219 : List ℕ := 1367::ps218
def ps220 : List ℕ := 1373::ps219
def ps221 : List ℕ := 1381::ps220
def ps222 : List ℕ := 1399::ps221
def ps223 : List ℕ := 1409::ps222
def ps224 : List ℕ := 1423::ps223
def ps225 : List ℕ := 1427::ps224
def ps226 : List ℕ := 1429::ps225
def ps227 : List ℕ := 1433::ps226
def ps228 : List ℕ := 1439::ps227
def ps229 : List ℕ := 1447::ps228
def ps230 : List ℕ := 1451::ps229
def ps231 : List ℕ := 1453::ps230
def ps232 : List ℕ := 1459::ps231
def ps233 : List ℕ := 1471::ps232
def ps234 : List ℕ := 1481::ps233
def ps235 : List ℕ := 1483::ps234
def ps236 : List ℕ := 1487::ps235
def ps237 : List ℕ := 1489::ps236
def ps238 : List ℕ := 1493::ps237
def ps239 : List ℕ := 1499::ps238
def ps240 : List ℕ := 1511::ps239
def ps241 : List ℕ := 1523::ps240
def ps242 : List ℕ := 1531::ps241
def ps243 : List ℕ := 1543::ps242
def ps244 : List ℕ := 1549::ps243
def ps245 : List ℕ := 1553::ps244
def ps246 : List ℕ := 1559::ps245
def ps247 : List ℕ := 1567::ps246
def ps248 : List ℕ := 1571::ps247
def ps249 : List ℕ := 1579::ps248
def ps250 : List ℕ := 1583::ps249
def ps251 : List ℕ := 1597::ps250
def ps252 : List ℕ := 1601::ps251
def ps253 : List ℕ := 1607::ps252
def ps254 : List ℕ := 1609::ps253
def ps255 : List ℕ := 1613::ps254
def ps256 : List ℕ := 1619::ps255
def ps257 : List ℕ := 1621::ps256
def ps258 : List ℕ := 1627::ps257
def ps259 : List ℕ := 1637::ps258
def ps260 : List ℕ := 1657::ps259
def ps261 : List ℕ := 1663::ps260
def ps262 : List ℕ := 1667::ps261
def ps263 : List ℕ := 1669::ps262
def ps264 : List ℕ := 1693::ps263
def ps265 : List ℕ := 1697::ps264
def ps266 : List ℕ := 1699::ps265
def ps267 : List ℕ := 1709::ps266
def ps268 : List ℕ := 1721::ps267
def ps269 : List ℕ := 1723::ps268
def ps270 : List ℕ := 1733::ps269
def ps271 : List ℕ := 1741::ps270
def ps272 : List ℕ := 1747::ps271
def ps273 : List ℕ := 1753::ps272
def ps274 : List ℕ := 1759::ps273
def ps275 : List ℕ := 1777::ps274
def ps276 : List ℕ := 1783::ps275
def ps277 : List ℕ := 1787::ps276
def ps278 : List ℕ := 1789::ps277
def ps279 : List ℕ := 1801::ps278
def ps280 : List ℕ := 1811::ps279
def ps281 : List ℕ := 1823::ps280
def ps282 : List ℕ := 1831::ps281
def ps283 : List ℕ := 1847::ps282
def ps284 : List ℕ := 1861::ps283
def ps285 : List ℕ := 1867::ps284
def ps286 : List ℕ := 1871::ps285
def ps287 : List ℕ := 1873::ps286
def ps288 : List ℕ := 1877::ps287
def ps289 : List ℕ := 1879::ps288
def ps290 : List ℕ := 1889::ps289
def ps291 : List ℕ := 1901::ps290
def ps292 : List ℕ := 1907::ps291
def ps293 : List ℕ := 1913::ps292
private def quick (n : ℕ) : Bool := if n≤100 then decide n.Prime else n.gcd 2305567963945518424753102147331756070 == 1

private theorem quick_ok {n : ℕ} (hn : n ≤ 10200) : quick n=true ↔ n.Prime := by
  unfold quick
  split_ifs with hs
  · simp
  · have hm : 2305567963945518424753102147331756070 ∣ Nat.factorial 100 := by decide +kernel
    have allsmall : ∀ p : Fin 101, p.val.Prime → p.val ∣ 2305567963945518424753102147331756070 := by decide +kernel
    rw [beq_iff_eq]
    constructor
    · intro eq
      by_contra hnp
      have hpr := Nat.minFac_prime (n:=n) (by omega)
      have hsq := Nat.minFac_sq_le_self (n:=n) (by omega) hnp
      have hfac : n.minFac ≤ 100 := by
        by_contra! hi
        have hb := Nat.mul_le_mul hi hi
        rw [pow_two] at hsq
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (allsmall ⟨n.minFac,by omega⟩ hpr)
      rw [eq] at hd
      exact hpr.not_dvd_one hd
    · intro hp
      exact Nat.Coprime.of_dvd_right hm (hp.coprime_factorial_of_lt (by omega))

private def chunk (lo n : ℕ) : List ℕ :=
  ((List.range' lo n).filter quick).reverse

private theorem append_chunk (lo u v : ℕ) : chunk lo (u+v) = chunk (lo+u) v ++ chunk lo u := by
  unfold chunk
  rw [← List.range'_append_1, List.filter_append, List.reverse_append]

private theorem combine {u v : ℕ} {l r : List ℕ} (a : chunk 0 u = l)
    (b : chunk u v = r) : chunk 0 (u+v) = r ++ l := by
  rw [append_chunk, Nat.zero_add, a, b]
private theorem from_chunk {n : ℕ} {l : List ℕ} (limit : n ≤ 10201) (h : chunk 0 n = l) :
    ((List.range n).filter (fun p => decide p.Prime)).reverse = l := by
  have same : (List.range n).filter (fun p => decide p.Prime) = (List.range n).filter quick := by
    apply List.filter_congr
    intro x hx
    have lt := List.mem_range.mp hx
    have iq := quick_ok (n:=x) (by omega)
    by_cases hp : x.Prime
    · simp [hp,iq.mpr hp]
    · have no : quick x = false := Bool.eq_false_iff.mpr (fun t => hp (iq.mp t))
      simp [hp,no]
  rw [same]
  simpa only [chunk, List.range_eq_range'] using h

private theorem prefix0 : chunk 0 0 = ps0 := rfl


private theorem prefix16 : chunk 0 16 = ps6 :=
  combine (u:=0) (v:=16) (l:=ps0) (r:=[13, 11, 7, 5, 3, 2])
    prefix0 (by decide +kernel)

private theorem prefix32 : chunk 0 32 = ps11 :=
  combine (u:=16) (v:=16) (l:=ps6) (r:=[31, 29, 23, 19, 17])
    prefix16 (by decide +kernel)

private theorem prefix48 : chunk 0 48 = ps15 :=
  combine (u:=32) (v:=16) (l:=ps11) (r:=[47, 43, 41, 37])
    prefix32 (by decide +kernel)

private theorem prefix64 : chunk 0 64 = ps18 :=
  combine (u:=48) (v:=16) (l:=ps15) (r:=[61, 59, 53])
    prefix48 (by decide +kernel)

private theorem prefix80 : chunk 0 80 = ps22 :=
  combine (u:=64) (v:=16) (l:=ps18) (r:=[79, 73, 71, 67])
    prefix64 (by decide +kernel)

private theorem prefix96 : chunk 0 96 = ps24 :=
  combine (u:=80) (v:=16) (l:=ps22) (r:=[89, 83])
    prefix80 (by decide +kernel)

private theorem prefix112 : chunk 0 112 = ps29 :=
  combine (u:=96) (v:=16) (l:=ps24) (r:=[109, 107, 103, 101, 97])
    prefix96 (by decide +kernel)

private theorem prefix128 : chunk 0 128 = ps31 :=
  combine (u:=112) (v:=16) (l:=ps29) (r:=[127, 113])
    prefix112 (by decide +kernel)

private theorem prefix144 : chunk 0 144 = ps34 :=
  combine (u:=128) (v:=16) (l:=ps31) (r:=[139, 137, 131])
    prefix128 (by decide +kernel)

private theorem prefix160 : chunk 0 160 = ps37 :=
  combine (u:=144) (v:=16) (l:=ps34) (r:=[157, 151, 149])
    prefix144 (by decide +kernel)

private theorem prefix176 : chunk 0 176 = ps40 :=
  combine (u:=160) (v:=16) (l:=ps37) (r:=[173, 167, 163])
    prefix160 (by decide +kernel)

private theorem prefix192 : chunk 0 192 = ps43 :=
  combine (u:=176) (v:=16) (l:=ps40) (r:=[191, 181, 179])
    prefix176 (by decide +kernel)

private theorem prefix208 : chunk 0 208 = ps46 :=
  combine (u:=192) (v:=16) (l:=ps43) (r:=[199, 197, 193])
    prefix192 (by decide +kernel)

private theorem prefix224 : chunk 0 224 = ps48 :=
  combine (u:=208) (v:=16) (l:=ps46) (r:=[223, 211])
    prefix208 (by decide +kernel)

private theorem prefix240 : chunk 0 240 = ps52 :=
  combine (u:=224) (v:=16) (l:=ps48) (r:=[239, 233, 229, 227])
    prefix224 (by decide +kernel)

private theorem prefix256 : chunk 0 256 = ps54 :=
  combine (u:=240) (v:=16) (l:=ps52) (r:=[251, 241])
    prefix240 (by decide +kernel)

private theorem prefix272 : chunk 0 272 = ps58 :=
  combine (u:=256) (v:=16) (l:=ps54) (r:=[271, 269, 263, 257])
    prefix256 (by decide +kernel)

private theorem prefix288 : chunk 0 288 = ps61 :=
  combine (u:=272) (v:=16) (l:=ps58) (r:=[283, 281, 277])
    prefix272 (by decide +kernel)

private theorem prefix304 : chunk 0 304 = ps62 :=
  combine (u:=288) (v:=16) (l:=ps61) (r:=[293])
    prefix288 (by decide +kernel)

private theorem prefix320 : chunk 0 320 = ps66 :=
  combine (u:=304) (v:=16) (l:=ps62) (r:=[317, 313, 311, 307])
    prefix304 (by decide +kernel)

private theorem prefix336 : chunk 0 336 = ps67 :=
  combine (u:=320) (v:=16) (l:=ps66) (r:=[331])
    prefix320 (by decide +kernel)

private theorem prefix352 : chunk 0 352 = ps70 :=
  combine (u:=336) (v:=16) (l:=ps67) (r:=[349, 347, 337])
    prefix336 (by decide +kernel)

private theorem prefix368 : chunk 0 368 = ps73 :=
  combine (u:=352) (v:=16) (l:=ps70) (r:=[367, 359, 353])
    prefix352 (by decide +kernel)

private theorem prefix384 : chunk 0 384 = ps76 :=
  combine (u:=368) (v:=16) (l:=ps73) (r:=[383, 379, 373])
    prefix368 (by decide +kernel)

private theorem prefix400 : chunk 0 400 = ps78 :=
  combine (u:=384) (v:=16) (l:=ps76) (r:=[397, 389])
    prefix384 (by decide +kernel)

private theorem prefix416 : chunk 0 416 = ps80 :=
  combine (u:=400) (v:=16) (l:=ps78) (r:=[409, 401])
    prefix400 (by decide +kernel)

private theorem prefix432 : chunk 0 432 = ps83 :=
  combine (u:=416) (v:=16) (l:=ps80) (r:=[431, 421, 419])
    prefix416 (by decide +kernel)

private theorem prefix448 : chunk 0 448 = ps86 :=
  combine (u:=432) (v:=16) (l:=ps83) (r:=[443, 439, 433])
    prefix432 (by decide +kernel)

private theorem prefix464 : chunk 0 464 = ps90 :=
  combine (u:=448) (v:=16) (l:=ps86) (r:=[463, 461, 457, 449])
    prefix448 (by decide +kernel)

private theorem prefix480 : chunk 0 480 = ps92 :=
  combine (u:=464) (v:=16) (l:=ps90) (r:=[479, 467])
    prefix464 (by decide +kernel)

private theorem prefix496 : chunk 0 496 = ps94 :=
  combine (u:=480) (v:=16) (l:=ps92) (r:=[491, 487])
    prefix480 (by decide +kernel)

private theorem prefix512 : chunk 0 512 = ps97 :=
  combine (u:=496) (v:=16) (l:=ps94) (r:=[509, 503, 499])
    prefix496 (by decide +kernel)

private theorem prefix528 : chunk 0 528 = ps99 :=
  combine (u:=512) (v:=16) (l:=ps97) (r:=[523, 521])
    prefix512 (by decide +kernel)

private theorem prefix535 : chunk 0 535 = ps99 :=
  combine (u:=528) (v:=7) (l:=ps99) (r:=[])
    prefix528 (by decide +kernel)
theorem list534 : ((List.range (534+1)).filter (fun p => decide p.Prime)).reverse = ps99 := from_chunk (by decide) prefix535

private theorem prefix544 : chunk 0 544 = ps100 :=
  combine (u:=535) (v:=9) (l:=ps99) (r:=[541])
    prefix535 (by decide +kernel)

private theorem prefix560 : chunk 0 560 = ps102 :=
  combine (u:=544) (v:=16) (l:=ps100) (r:=[557, 547])
    prefix544 (by decide +kernel)

private theorem prefix576 : chunk 0 576 = ps105 :=
  combine (u:=560) (v:=16) (l:=ps102) (r:=[571, 569, 563])
    prefix560 (by decide +kernel)

private theorem prefix592 : chunk 0 592 = ps107 :=
  combine (u:=576) (v:=16) (l:=ps105) (r:=[587, 577])
    prefix576 (by decide +kernel)

private theorem prefix608 : chunk 0 608 = ps111 :=
  combine (u:=592) (v:=16) (l:=ps107) (r:=[607, 601, 599, 593])
    prefix592 (by decide +kernel)

private theorem prefix624 : chunk 0 624 = ps114 :=
  combine (u:=608) (v:=16) (l:=ps111) (r:=[619, 617, 613])
    prefix608 (by decide +kernel)

private theorem prefix640 : chunk 0 640 = ps115 :=
  combine (u:=624) (v:=16) (l:=ps114) (r:=[631])
    prefix624 (by decide +kernel)

private theorem prefix656 : chunk 0 656 = ps119 :=
  combine (u:=640) (v:=16) (l:=ps115) (r:=[653, 647, 643, 641])
    prefix640 (by decide +kernel)

private theorem prefix672 : chunk 0 672 = ps121 :=
  combine (u:=656) (v:=16) (l:=ps119) (r:=[661, 659])
    prefix656 (by decide +kernel)

private theorem prefix688 : chunk 0 688 = ps124 :=
  combine (u:=672) (v:=16) (l:=ps121) (r:=[683, 677, 673])
    prefix672 (by decide +kernel)

private theorem prefix704 : chunk 0 704 = ps126 :=
  combine (u:=688) (v:=16) (l:=ps124) (r:=[701, 691])
    prefix688 (by decide +kernel)

private theorem prefix720 : chunk 0 720 = ps128 :=
  combine (u:=704) (v:=16) (l:=ps126) (r:=[719, 709])
    prefix704 (by decide +kernel)

private theorem prefix736 : chunk 0 736 = ps130 :=
  combine (u:=720) (v:=16) (l:=ps128) (r:=[733, 727])
    prefix720 (by decide +kernel)

private theorem prefix752 : chunk 0 752 = ps133 :=
  combine (u:=736) (v:=16) (l:=ps130) (r:=[751, 743, 739])
    prefix736 (by decide +kernel)

private theorem prefix768 : chunk 0 768 = ps135 :=
  combine (u:=752) (v:=16) (l:=ps133) (r:=[761, 757])
    prefix752 (by decide +kernel)

private theorem prefix784 : chunk 0 784 = ps137 :=
  combine (u:=768) (v:=16) (l:=ps135) (r:=[773, 769])
    prefix768 (by decide +kernel)

private theorem prefix800 : chunk 0 800 = ps139 :=
  combine (u:=784) (v:=16) (l:=ps137) (r:=[797, 787])
    prefix784 (by decide +kernel)

private theorem prefix816 : chunk 0 816 = ps141 :=
  combine (u:=800) (v:=16) (l:=ps139) (r:=[811, 809])
    prefix800 (by decide +kernel)

private theorem prefix828 : chunk 0 828 = ps144 :=
  combine (u:=816) (v:=12) (l:=ps141) (r:=[827, 823, 821])
    prefix816 (by decide +kernel)
theorem list827 : ((List.range (827+1)).filter (fun p => decide p.Prime)).reverse = ps144 := from_chunk (by decide) prefix828

private theorem prefix832 : chunk 0 832 = ps145 :=
  combine (u:=828) (v:=4) (l:=ps144) (r:=[829])
    prefix828 (by decide +kernel)

private theorem prefix848 : chunk 0 848 = ps146 :=
  combine (u:=832) (v:=16) (l:=ps145) (r:=[839])
    prefix832 (by decide +kernel)

private theorem prefix864 : chunk 0 864 = ps150 :=
  combine (u:=848) (v:=16) (l:=ps146) (r:=[863, 859, 857, 853])
    prefix848 (by decide +kernel)

private theorem prefix880 : chunk 0 880 = ps151 :=
  combine (u:=864) (v:=16) (l:=ps150) (r:=[877])
    prefix864 (by decide +kernel)

private theorem prefix896 : chunk 0 896 = ps154 :=
  combine (u:=880) (v:=16) (l:=ps151) (r:=[887, 883, 881])
    prefix880 (by decide +kernel)

private theorem prefix912 : chunk 0 912 = ps156 :=
  combine (u:=896) (v:=16) (l:=ps154) (r:=[911, 907])
    prefix896 (by decide +kernel)

private theorem prefix928 : chunk 0 928 = ps157 :=
  combine (u:=912) (v:=16) (l:=ps156) (r:=[919])
    prefix912 (by decide +kernel)

private theorem prefix944 : chunk 0 944 = ps160 :=
  combine (u:=928) (v:=16) (l:=ps157) (r:=[941, 937, 929])
    prefix928 (by decide +kernel)

private theorem prefix960 : chunk 0 960 = ps162 :=
  combine (u:=944) (v:=16) (l:=ps160) (r:=[953, 947])
    prefix944 (by decide +kernel)

private theorem prefix976 : chunk 0 976 = ps164 :=
  combine (u:=960) (v:=16) (l:=ps162) (r:=[971, 967])
    prefix960 (by decide +kernel)

private theorem prefix992 : chunk 0 992 = ps167 :=
  combine (u:=976) (v:=16) (l:=ps164) (r:=[991, 983, 977])
    prefix976 (by decide +kernel)

private theorem prefix1008 : chunk 0 1008 = ps168 :=
  combine (u:=992) (v:=16) (l:=ps167) (r:=[997])
    prefix992 (by decide +kernel)

private theorem prefix1024 : chunk 0 1024 = ps172 :=
  combine (u:=1008) (v:=16) (l:=ps168) (r:=[1021, 1019, 1013, 1009])
    prefix1008 (by decide +kernel)

private theorem prefix1040 : chunk 0 1040 = ps175 :=
  combine (u:=1024) (v:=16) (l:=ps172) (r:=[1039, 1033, 1031])
    prefix1024 (by decide +kernel)

private theorem prefix1056 : chunk 0 1056 = ps177 :=
  combine (u:=1040) (v:=16) (l:=ps175) (r:=[1051, 1049])
    prefix1040 (by decide +kernel)

private theorem prefix1072 : chunk 0 1072 = ps180 :=
  combine (u:=1056) (v:=16) (l:=ps177) (r:=[1069, 1063, 1061])
    prefix1056 (by decide +kernel)

private theorem prefix1088 : chunk 0 1088 = ps181 :=
  combine (u:=1072) (v:=16) (l:=ps180) (r:=[1087])
    prefix1072 (by decide +kernel)

private theorem prefix1104 : chunk 0 1104 = ps185 :=
  combine (u:=1088) (v:=16) (l:=ps181) (r:=[1103, 1097, 1093, 1091])
    prefix1088 (by decide +kernel)

private theorem prefix1120 : chunk 0 1120 = ps187 :=
  combine (u:=1104) (v:=16) (l:=ps185) (r:=[1117, 1109])
    prefix1104 (by decide +kernel)

private theorem prefix1136 : chunk 0 1136 = ps189 :=
  combine (u:=1120) (v:=16) (l:=ps187) (r:=[1129, 1123])
    prefix1120 (by decide +kernel)

private theorem prefix1152 : chunk 0 1152 = ps190 :=
  combine (u:=1136) (v:=16) (l:=ps189) (r:=[1151])
    prefix1136 (by decide +kernel)

private theorem prefix1168 : chunk 0 1168 = ps192 :=
  combine (u:=1152) (v:=16) (l:=ps190) (r:=[1163, 1153])
    prefix1152 (by decide +kernel)

private theorem prefix1184 : chunk 0 1184 = ps194 :=
  combine (u:=1168) (v:=16) (l:=ps192) (r:=[1181, 1171])
    prefix1168 (by decide +kernel)

private theorem prefix1200 : chunk 0 1200 = ps196 :=
  combine (u:=1184) (v:=16) (l:=ps194) (r:=[1193, 1187])
    prefix1184 (by decide +kernel)

private theorem prefix1216 : chunk 0 1216 = ps198 :=
  combine (u:=1200) (v:=16) (l:=ps196) (r:=[1213, 1201])
    prefix1200 (by decide +kernel)

private theorem prefix1232 : chunk 0 1232 = ps202 :=
  combine (u:=1216) (v:=16) (l:=ps198) (r:=[1231, 1229, 1223, 1217])
    prefix1216 (by decide +kernel)

private theorem prefix1248 : chunk 0 1248 = ps203 :=
  combine (u:=1232) (v:=16) (l:=ps202) (r:=[1237])
    prefix1232 (by decide +kernel)

private theorem prefix1264 : chunk 0 1264 = ps205 :=
  combine (u:=1248) (v:=16) (l:=ps203) (r:=[1259, 1249])
    prefix1248 (by decide +kernel)

private theorem prefix1269 : chunk 0 1269 = ps205 :=
  combine (u:=1264) (v:=5) (l:=ps205) (r:=[])
    prefix1264 (by decide +kernel)
theorem list1268 : ((List.range (1268+1)).filter (fun p => decide p.Prime)).reverse = ps205 := from_chunk (by decide) prefix1269

private theorem prefix1280 : chunk 0 1280 = ps207 :=
  combine (u:=1269) (v:=11) (l:=ps205) (r:=[1279, 1277])
    prefix1269 (by decide +kernel)

private theorem prefix1296 : chunk 0 1296 = ps210 :=
  combine (u:=1280) (v:=16) (l:=ps207) (r:=[1291, 1289, 1283])
    prefix1280 (by decide +kernel)

private theorem prefix1312 : chunk 0 1312 = ps214 :=
  combine (u:=1296) (v:=16) (l:=ps210) (r:=[1307, 1303, 1301, 1297])
    prefix1296 (by decide +kernel)

private theorem prefix1328 : chunk 0 1328 = ps217 :=
  combine (u:=1312) (v:=16) (l:=ps214) (r:=[1327, 1321, 1319])
    prefix1312 (by decide +kernel)

private theorem prefix1344 : chunk 0 1344 = ps217 :=
  combine (u:=1328) (v:=16) (l:=ps217) (r:=[])
    prefix1328 (by decide +kernel)

private theorem prefix1360 : chunk 0 1360 = ps217 :=
  combine (u:=1344) (v:=16) (l:=ps217) (r:=[])
    prefix1344 (by decide +kernel)

private theorem prefix1376 : chunk 0 1376 = ps220 :=
  combine (u:=1360) (v:=16) (l:=ps217) (r:=[1373, 1367, 1361])
    prefix1360 (by decide +kernel)

private theorem prefix1392 : chunk 0 1392 = ps221 :=
  combine (u:=1376) (v:=16) (l:=ps220) (r:=[1381])
    prefix1376 (by decide +kernel)

private theorem prefix1408 : chunk 0 1408 = ps222 :=
  combine (u:=1392) (v:=16) (l:=ps221) (r:=[1399])
    prefix1392 (by decide +kernel)

private theorem prefix1424 : chunk 0 1424 = ps224 :=
  combine (u:=1408) (v:=16) (l:=ps222) (r:=[1423, 1409])
    prefix1408 (by decide +kernel)

private theorem prefix1440 : chunk 0 1440 = ps228 :=
  combine (u:=1424) (v:=16) (l:=ps224) (r:=[1439, 1433, 1429, 1427])
    prefix1424 (by decide +kernel)

private theorem prefix1456 : chunk 0 1456 = ps231 :=
  combine (u:=1440) (v:=16) (l:=ps228) (r:=[1453, 1451, 1447])
    prefix1440 (by decide +kernel)

private theorem prefix1472 : chunk 0 1472 = ps233 :=
  combine (u:=1456) (v:=16) (l:=ps231) (r:=[1471, 1459])
    prefix1456 (by decide +kernel)

private theorem prefix1488 : chunk 0 1488 = ps236 :=
  combine (u:=1472) (v:=16) (l:=ps233) (r:=[1487, 1483, 1481])
    prefix1472 (by decide +kernel)

private theorem prefix1504 : chunk 0 1504 = ps239 :=
  combine (u:=1488) (v:=16) (l:=ps236) (r:=[1499, 1493, 1489])
    prefix1488 (by decide +kernel)

private theorem prefix1520 : chunk 0 1520 = ps240 :=
  combine (u:=1504) (v:=16) (l:=ps239) (r:=[1511])
    prefix1504 (by decide +kernel)

private theorem prefix1536 : chunk 0 1536 = ps242 :=
  combine (u:=1520) (v:=16) (l:=ps240) (r:=[1531, 1523])
    prefix1520 (by decide +kernel)

private theorem prefix1552 : chunk 0 1552 = ps244 :=
  combine (u:=1536) (v:=16) (l:=ps242) (r:=[1549, 1543])
    prefix1536 (by decide +kernel)

private theorem prefix1568 : chunk 0 1568 = ps247 :=
  combine (u:=1552) (v:=16) (l:=ps244) (r:=[1567, 1559, 1553])
    prefix1552 (by decide +kernel)

private theorem prefix1584 : chunk 0 1584 = ps250 :=
  combine (u:=1568) (v:=16) (l:=ps247) (r:=[1583, 1579, 1571])
    prefix1568 (by decide +kernel)

private theorem prefix1600 : chunk 0 1600 = ps251 :=
  combine (u:=1584) (v:=16) (l:=ps250) (r:=[1597])
    prefix1584 (by decide +kernel)

private theorem prefix1616 : chunk 0 1616 = ps255 :=
  combine (u:=1600) (v:=16) (l:=ps251) (r:=[1613, 1609, 1607, 1601])
    prefix1600 (by decide +kernel)

private theorem prefix1632 : chunk 0 1632 = ps258 :=
  combine (u:=1616) (v:=16) (l:=ps255) (r:=[1627, 1621, 1619])
    prefix1616 (by decide +kernel)

private theorem prefix1648 : chunk 0 1648 = ps259 :=
  combine (u:=1632) (v:=16) (l:=ps258) (r:=[1637])
    prefix1632 (by decide +kernel)

private theorem prefix1664 : chunk 0 1664 = ps261 :=
  combine (u:=1648) (v:=16) (l:=ps259) (r:=[1663, 1657])
    prefix1648 (by decide +kernel)

private theorem prefix1680 : chunk 0 1680 = ps263 :=
  combine (u:=1664) (v:=16) (l:=ps261) (r:=[1669, 1667])
    prefix1664 (by decide +kernel)

private theorem prefix1696 : chunk 0 1696 = ps264 :=
  combine (u:=1680) (v:=16) (l:=ps263) (r:=[1693])
    prefix1680 (by decide +kernel)

private theorem prefix1712 : chunk 0 1712 = ps267 :=
  combine (u:=1696) (v:=16) (l:=ps264) (r:=[1709, 1699, 1697])
    prefix1696 (by decide +kernel)

private theorem prefix1728 : chunk 0 1728 = ps269 :=
  combine (u:=1712) (v:=16) (l:=ps267) (r:=[1723, 1721])
    prefix1712 (by decide +kernel)

private theorem prefix1744 : chunk 0 1744 = ps271 :=
  combine (u:=1728) (v:=16) (l:=ps269) (r:=[1741, 1733])
    prefix1728 (by decide +kernel)

private theorem prefix1760 : chunk 0 1760 = ps274 :=
  combine (u:=1744) (v:=16) (l:=ps271) (r:=[1759, 1753, 1747])
    prefix1744 (by decide +kernel)

private theorem prefix1776 : chunk 0 1776 = ps274 :=
  combine (u:=1760) (v:=16) (l:=ps274) (r:=[])
    prefix1760 (by decide +kernel)

private theorem prefix1792 : chunk 0 1792 = ps278 :=
  combine (u:=1776) (v:=16) (l:=ps274) (r:=[1789, 1787, 1783, 1777])
    prefix1776 (by decide +kernel)

private theorem prefix1808 : chunk 0 1808 = ps279 :=
  combine (u:=1792) (v:=16) (l:=ps278) (r:=[1801])
    prefix1792 (by decide +kernel)

private theorem prefix1824 : chunk 0 1824 = ps281 :=
  combine (u:=1808) (v:=16) (l:=ps279) (r:=[1823, 1811])
    prefix1808 (by decide +kernel)

private theorem prefix1840 : chunk 0 1840 = ps282 :=
  combine (u:=1824) (v:=16) (l:=ps281) (r:=[1831])
    prefix1824 (by decide +kernel)

private theorem prefix1856 : chunk 0 1856 = ps283 :=
  combine (u:=1840) (v:=16) (l:=ps282) (r:=[1847])
    prefix1840 (by decide +kernel)

private theorem prefix1872 : chunk 0 1872 = ps286 :=
  combine (u:=1856) (v:=16) (l:=ps283) (r:=[1871, 1867, 1861])
    prefix1856 (by decide +kernel)

private theorem prefix1888 : chunk 0 1888 = ps289 :=
  combine (u:=1872) (v:=16) (l:=ps286) (r:=[1879, 1877, 1873])
    prefix1872 (by decide +kernel)

private theorem prefix1904 : chunk 0 1904 = ps291 :=
  combine (u:=1888) (v:=16) (l:=ps289) (r:=[1901, 1889])
    prefix1888 (by decide +kernel)

private theorem prefix1918 : chunk 0 1918 = ps293 :=
  combine (u:=1904) (v:=14) (l:=ps291) (r:=[1913, 1907])
    prefix1904 (by decide +kernel)
theorem list1917 : ((List.range (1917+1)).filter (fun p => decide p.Prime)).reverse = ps293 := from_chunk (by decide) prefix1918

end A247824PrimeLists
