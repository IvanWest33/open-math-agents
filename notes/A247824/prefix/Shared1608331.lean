import QuickLists

/-! Exact inclusive prime count at 1608331. Each row removes multiples of one more prime. -/
namespace A247824Rank1608331
open A247824Legendre A247824PrimeLists
private theorem r0 : phi ps0 1608331 = 1608331 := rfl

set_option maxRecDepth 8000 in
private theorem r1 : phi ps1 1608331 = 804166 :=
  next_row (p:=2) (ps:=ps0) (q:=804165) (v:=804165)
    (by decide) (by decide) r0 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r2 : phi ps2 1608331 = 536111 :=
  next_row (p:=3) (ps:=ps1) (q:=536110) (v:=268055)
    (by decide) (by decide) r1 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r3 : phi ps3 1608331 = 428889 :=
  next_row (p:=5) (ps:=ps2) (q:=321666) (v:=107222)
    (by decide) (by decide) r2 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r4 : phi ps4 1608331 = 367619 :=
  next_row (p:=7) (ps:=ps3) (q:=229761) (v:=61270)
    (by decide) (by decide) r3 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r5 : phi ps5 1608331 = 334199 :=
  next_row (p:=11) (ps:=ps4) (q:=146211) (v:=33420)
    (by decide) (by decide) r4 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r6 : phi ps6 1608331 = 308492 :=
  next_row (p:=13) (ps:=ps5) (q:=123717) (v:=25707)
    (by decide) (by decide) r5 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r7 : phi ps7 1608331 = 290345 :=
  next_row (p:=17) (ps:=ps6) (q:=94607) (v:=18147)
    (by decide) (by decide) r6 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 1608331 = 275062 :=
  next_row (p:=19) (ps:=ps7) (q:=84649) (v:=15283)
    (by decide) (by decide) r7 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r9 : phi ps9 1608331 = 263102 :=
  next_row (p:=23) (ps:=ps8) (q:=69927) (v:=11960)
    (by decide) (by decide) r8 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r10 : phi ps10 1608331 = 254027 :=
  next_row (p:=29) (ps:=ps9) (q:=55459) (v:=9075)
    (by decide) (by decide) r9 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r11 : phi ps11 1608331 = 245823 :=
  next_row (p:=31) (ps:=ps10) (q:=51881) (v:=8204)
    (by decide) (by decide) r10 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r12 : phi ps12 1608331 = 239169 :=
  next_row (p:=37) (ps:=ps11) (q:=43468) (v:=6654)
    (by decide) (by decide) r11 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r13 : phi ps13 1608331 = 233330 :=
  next_row (p:=41) (ps:=ps12) (q:=39227) (v:=5839)
    (by decide) (by decide) r12 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r14 : phi ps14 1608331 = 227905 :=
  next_row (p:=43) (ps:=ps13) (q:=37403) (v:=5425)
    (by decide) (by decide) r13 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r15 : phi ps15 1608331 = 223075 :=
  next_row (p:=47) (ps:=ps14) (q:=34219) (v:=4830)
    (by decide) (by decide) r14 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 1608331 = 218904 :=
  next_row (p:=53) (ps:=ps15) (q:=30345) (v:=4171)
    (by decide) (by decide) r15 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r17 : phi ps17 1608331 = 215241 :=
  next_row (p:=59) (ps:=ps16) (q:=27259) (v:=3663)
    (by decide) (by decide) r16 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r18 : phi ps18 1608331 = 211771 :=
  next_row (p:=61) (ps:=ps17) (q:=26366) (v:=3470)
    (by decide) (by decide) r17 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r19 : phi ps19 1608331 = 208677 :=
  next_row (p:=67) (ps:=ps18) (q:=24004) (v:=3094)
    (by decide) (by decide) r18 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r20 : phi ps20 1608331 = 205811 :=
  next_row (p:=71) (ps:=ps19) (q:=22652) (v:=2866)
    (by decide) (by decide) r19 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r21 : phi ps21 1608331 = 203071 :=
  next_row (p:=73) (ps:=ps20) (q:=22031) (v:=2740)
    (by decide) (by decide) r20 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r22 : phi ps22 1608331 = 200582 :=
  next_row (p:=79) (ps:=ps21) (q:=20358) (v:=2489)
    (by decide) (by decide) r21 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r23 : phi ps23 1608331 = 198253 :=
  next_row (p:=83) (ps:=ps22) (q:=19377) (v:=2329)
    (by decide) (by decide) r22 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 1608331 = 196098 :=
  next_row (p:=89) (ps:=ps23) (q:=18071) (v:=2155)
    (by decide) (by decide) r23 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r25 : phi ps25 1608331 = 194140 :=
  next_row (p:=97) (ps:=ps24) (q:=16580) (v:=1958)
    (by decide) (by decide) r24 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r26 : phi ps26 1608331 = 192267 :=
  next_row (p:=101) (ps:=ps25) (q:=15924) (v:=1873)
    (by decide) (by decide) r25 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r27 : phi ps27 1608331 = 190445 :=
  next_row (p:=103) (ps:=ps26) (q:=15614) (v:=1822)
    (by decide) (by decide) r26 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r28 : phi ps28 1608331 = 188699 :=
  next_row (p:=107) (ps:=ps27) (q:=15031) (v:=1746)
    (by decide) (by decide) r27 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r29 : phi ps29 1608331 = 186992 :=
  next_row (p:=109) (ps:=ps28) (q:=14755) (v:=1707)
    (by decide) (by decide) r28 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r30 : phi ps30 1608331 = 185347 :=
  next_row (p:=113) (ps:=ps29) (q:=14233) (v:=1645)
    (by decide) (by decide) r29 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r31 : phi ps31 1608331 = 183863 :=
  next_row (p:=127) (ps:=ps30) (q:=12664) (v:=1484)
    (by decide) (by decide) r30 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 1608331 = 182425 :=
  next_row (p:=131) (ps:=ps31) (q:=12277) (v:=1438)
    (by decide) (by decide) r31 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r33 : phi ps33 1608331 = 181048 :=
  next_row (p:=137) (ps:=ps32) (q:=11739) (v:=1377)
    (by decide) (by decide) r32 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r34 : phi ps34 1608331 = 179688 :=
  next_row (p:=139) (ps:=ps33) (q:=11570) (v:=1360)
    (by decide) (by decide) r33 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r35 : phi ps35 1608331 = 178407 :=
  next_row (p:=149) (ps:=ps34) (q:=10794) (v:=1281)
    (by decide) (by decide) r34 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r36 : phi ps36 1608331 = 177142 :=
  next_row (p:=151) (ps:=ps35) (q:=10651) (v:=1265)
    (by decide) (by decide) r35 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r37 : phi ps37 1608331 = 175922 :=
  next_row (p:=157) (ps:=ps36) (q:=10244) (v:=1220)
    (by decide) (by decide) r36 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r38 : phi ps38 1608331 = 174741 :=
  next_row (p:=163) (ps:=ps37) (q:=9867) (v:=1181)
    (by decide) (by decide) r37 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r39 : phi ps39 1608331 = 173589 :=
  next_row (p:=167) (ps:=ps38) (q:=9630) (v:=1152)
    (by decide) (by decide) r38 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 1608331 = 172476 :=
  next_row (p:=173) (ps:=ps39) (q:=9296) (v:=1113)
    (by decide) (by decide) r39 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r41 : phi ps41 1608331 = 171399 :=
  next_row (p:=179) (ps:=ps40) (q:=8985) (v:=1077)
    (by decide) (by decide) r40 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r42 : phi ps42 1608331 = 170333 :=
  next_row (p:=181) (ps:=ps41) (q:=8885) (v:=1066)
    (by decide) (by decide) r41 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r43 : phi ps43 1608331 = 169322 :=
  next_row (p:=191) (ps:=ps42) (q:=8420) (v:=1011)
    (by decide) (by decide) r42 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r44 : phi ps44 1608331 = 168319 :=
  next_row (p:=193) (ps:=ps43) (q:=8333) (v:=1003)
    (by decide) (by decide) r43 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r45 : phi ps45 1608331 = 167338 :=
  next_row (p:=197) (ps:=ps44) (q:=8164) (v:=981)
    (by decide) (by decide) r44 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r46 : phi ps46 1608331 = 166367 :=
  next_row (p:=199) (ps:=ps45) (q:=8082) (v:=971)
    (by decide) (by decide) r45 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r47 : phi ps47 1608331 = 165444 :=
  next_row (p:=211) (ps:=ps46) (q:=7622) (v:=923)
    (by decide) (by decide) r46 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 1608331 = 164569 :=
  next_row (p:=223) (ps:=ps47) (q:=7212) (v:=875)
    (by decide) (by decide) r47 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r49 : phi ps49 1608331 = 163707 :=
  next_row (p:=227) (ps:=ps48) (q:=7085) (v:=862)
    (by decide) (by decide) r48 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r50 : phi ps50 1608331 = 162852 :=
  next_row (p:=229) (ps:=ps49) (q:=7023) (v:=855)
    (by decide) (by decide) r49 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r51 : phi ps51 1608331 = 162014 :=
  next_row (p:=233) (ps:=ps50) (q:=6902) (v:=838)
    (by decide) (by decide) r50 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r52 : phi ps52 1608331 = 161197 :=
  next_row (p:=239) (ps:=ps51) (q:=6729) (v:=817)
    (by decide) (by decide) r51 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r53 : phi ps53 1608331 = 160388 :=
  next_row (p:=241) (ps:=ps52) (q:=6673) (v:=809)
    (by decide) (by decide) r52 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r54 : phi ps54 1608331 = 159606 :=
  next_row (p:=251) (ps:=ps53) (q:=6407) (v:=782)
    (by decide) (by decide) r53 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r55 : phi ps55 1608331 = 158846 :=
  next_row (p:=257) (ps:=ps54) (q:=6258) (v:=760)
    (by decide) (by decide) r54 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 1608331 = 158103 :=
  next_row (p:=263) (ps:=ps55) (q:=6115) (v:=743)
    (by decide) (by decide) r55 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r57 : phi ps57 1608331 = 157377 :=
  next_row (p:=269) (ps:=ps56) (q:=5978) (v:=726)
    (by decide) (by decide) r56 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r58 : phi ps58 1608331 = 156654 :=
  next_row (p:=271) (ps:=ps57) (q:=5934) (v:=723)
    (by decide) (by decide) r57 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r59 : phi ps59 1608331 = 155950 :=
  next_row (p:=277) (ps:=ps58) (q:=5806) (v:=704)
    (by decide) (by decide) r58 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r60 : phi ps60 1608331 = 155255 :=
  next_row (p:=281) (ps:=ps59) (q:=5723) (v:=695)
    (by decide) (by decide) r59 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r61 : phi ps61 1608331 = 154566 :=
  next_row (p:=283) (ps:=ps60) (q:=5683) (v:=689)
    (by decide) (by decide) r60 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r62 : phi ps62 1608331 = 153901 :=
  next_row (p:=293) (ps:=ps61) (q:=5489) (v:=665)
    (by decide) (by decide) r61 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r63 : phi ps63 1608331 = 153265 :=
  next_row (p:=307) (ps:=ps62) (q:=5238) (v:=636)
    (by decide) (by decide) r62 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 1608331 = 152638 :=
  next_row (p:=311) (ps:=ps63) (q:=5171) (v:=627)
    (by decide) (by decide) r63 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r65 : phi ps65 1608331 = 152016 :=
  next_row (p:=313) (ps:=ps64) (q:=5138) (v:=622)
    (by decide) (by decide) r64 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r66 : phi ps66 1608331 = 151403 :=
  next_row (p:=317) (ps:=ps65) (q:=5073) (v:=613)
    (by decide) (by decide) r65 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r67 : phi ps67 1608331 = 150818 :=
  next_row (p:=331) (ps:=ps66) (q:=4859) (v:=585)
    (by decide) (by decide) r66 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r68 : phi ps68 1608331 = 150243 :=
  next_row (p:=337) (ps:=ps67) (q:=4772) (v:=575)
    (by decide) (by decide) r67 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r69 : phi ps69 1608331 = 149686 :=
  next_row (p:=347) (ps:=ps68) (q:=4634) (v:=557)
    (by decide) (by decide) r68 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r70 : phi ps70 1608331 = 149131 :=
  next_row (p:=349) (ps:=ps69) (q:=4608) (v:=555)
    (by decide) (by decide) r69 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r71 : phi ps71 1608331 = 148583 :=
  next_row (p:=353) (ps:=ps70) (q:=4556) (v:=548)
    (by decide) (by decide) r70 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 1608331 = 148046 :=
  next_row (p:=359) (ps:=ps71) (q:=4480) (v:=537)
    (by decide) (by decide) r71 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r73 : phi ps73 1608331 = 147520 :=
  next_row (p:=367) (ps:=ps72) (q:=4382) (v:=526)
    (by decide) (by decide) r72 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r74 : phi ps74 1608331 = 147002 :=
  next_row (p:=373) (ps:=ps73) (q:=4311) (v:=518)
    (by decide) (by decide) r73 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r75 : phi ps75 1608331 = 146493 :=
  next_row (p:=379) (ps:=ps74) (q:=4243) (v:=509)
    (by decide) (by decide) r74 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r76 : phi ps76 1608331 = 145993 :=
  next_row (p:=383) (ps:=ps75) (q:=4199) (v:=500)
    (by decide) (by decide) r75 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r77 : phi ps77 1608331 = 145499 :=
  next_row (p:=389) (ps:=ps76) (q:=4134) (v:=494)
    (by decide) (by decide) r76 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r78 : phi ps78 1608331 = 145016 :=
  next_row (p:=397) (ps:=ps77) (q:=4051) (v:=483)
    (by decide) (by decide) r77 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r79 : phi ps79 1608331 = 144540 :=
  next_row (p:=401) (ps:=ps78) (q:=4010) (v:=476)
    (by decide) (by decide) r78 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 1608331 = 144072 :=
  next_row (p:=409) (ps:=ps79) (q:=3932) (v:=468)
    (by decide) (by decide) r79 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r81 : phi ps81 1608331 = 143619 :=
  next_row (p:=419) (ps:=ps80) (q:=3838) (v:=453)
    (by decide) (by decide) r80 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r82 : phi ps82 1608331 = 143170 :=
  next_row (p:=421) (ps:=ps81) (q:=3820) (v:=449)
    (by decide) (by decide) r81 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r83 : phi ps83 1608331 = 142731 :=
  next_row (p:=431) (ps:=ps82) (q:=3731) (v:=439)
    (by decide) (by decide) r82 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r84 : phi ps84 1608331 = 142295 :=
  next_row (p:=433) (ps:=ps83) (q:=3714) (v:=436)
    (by decide) (by decide) r83 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r85 : phi ps85 1608331 = 141867 :=
  next_row (p:=439) (ps:=ps84) (q:=3663) (v:=428)
    (by decide) (by decide) r84 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r86 : phi ps86 1608331 = 141444 :=
  next_row (p:=443) (ps:=ps85) (q:=3630) (v:=423)
    (by decide) (by decide) r85 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r87 : phi ps87 1608331 = 141028 :=
  next_row (p:=449) (ps:=ps86) (q:=3582) (v:=416)
    (by decide) (by decide) r86 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 1608331 = 140623 :=
  next_row (p:=457) (ps:=ps87) (q:=3519) (v:=405)
    (by decide) (by decide) r87 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r89 : phi ps89 1608331 = 140223 :=
  next_row (p:=461) (ps:=ps88) (q:=3488) (v:=400)
    (by decide) (by decide) r88 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r90 : phi ps90 1608331 = 139824 :=
  next_row (p:=463) (ps:=ps89) (q:=3473) (v:=399)
    (by decide) (by decide) r89 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r91 : phi ps91 1608331 = 139432 :=
  next_row (p:=467) (ps:=ps90) (q:=3443) (v:=392)
    (by decide) (by decide) r90 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r92 : phi ps92 1608331 = 139050 :=
  next_row (p:=479) (ps:=ps91) (q:=3357) (v:=382)
    (by decide) (by decide) r91 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r93 : phi ps93 1608331 = 138677 :=
  next_row (p:=487) (ps:=ps92) (q:=3302) (v:=373)
    (by decide) (by decide) r92 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r94 : phi ps94 1608331 = 138307 :=
  next_row (p:=491) (ps:=ps93) (q:=3275) (v:=370)
    (by decide) (by decide) r93 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r95 : phi ps95 1608331 = 137944 :=
  next_row (p:=499) (ps:=ps94) (q:=3223) (v:=363)
    (by decide) (by decide) r94 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 1608331 = 137586 :=
  next_row (p:=503) (ps:=ps95) (q:=3197) (v:=358)
    (by decide) (by decide) r95 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r97 : phi ps97 1608331 = 137235 :=
  next_row (p:=509) (ps:=ps96) (q:=3159) (v:=351)
    (by decide) (by decide) r96 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r98 : phi ps98 1608331 = 136890 :=
  next_row (p:=521) (ps:=ps97) (q:=3087) (v:=345)
    (by decide) (by decide) r97 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r99 : phi ps99 1608331 = 136548 :=
  next_row (p:=523) (ps:=ps98) (q:=3075) (v:=342)
    (by decide) (by decide) r98 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r100 : phi ps100 1608331 = 136217 :=
  next_row (p:=541) (ps:=ps99) (q:=2972) (v:=331)
    (by decide) (by decide) r99 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r101 : phi ps101 1608331 = 135892 :=
  next_row (p:=547) (ps:=ps100) (q:=2940) (v:=325)
    (by decide) (by decide) r100 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r102 : phi ps102 1608331 = 135574 :=
  next_row (p:=557) (ps:=ps101) (q:=2887) (v:=318)
    (by decide) (by decide) r101 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r103 : phi ps103 1608331 = 135261 :=
  next_row (p:=563) (ps:=ps102) (q:=2856) (v:=313)
    (by decide) (by decide) r102 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 1608331 = 134953 :=
  next_row (p:=569) (ps:=ps103) (q:=2826) (v:=308)
    (by decide) (by decide) r103 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r105 : phi ps105 1608331 = 134647 :=
  next_row (p:=571) (ps:=ps104) (q:=2816) (v:=306)
    (by decide) (by decide) r104 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r106 : phi ps106 1608331 = 134347 :=
  next_row (p:=577) (ps:=ps105) (q:=2787) (v:=300)
    (by decide) (by decide) r105 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r107 : phi ps107 1608331 = 134053 :=
  next_row (p:=587) (ps:=ps106) (q:=2739) (v:=294)
    (by decide) (by decide) r106 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r108 : phi ps108 1608331 = 133764 :=
  next_row (p:=593) (ps:=ps107) (q:=2712) (v:=289)
    (by decide) (by decide) r107 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r109 : phi ps109 1608331 = 133482 :=
  next_row (p:=599) (ps:=ps108) (q:=2685) (v:=282)
    (by decide) (by decide) r108 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r110 : phi ps110 1608331 = 133203 :=
  next_row (p:=601) (ps:=ps109) (q:=2676) (v:=279)
    (by decide) (by decide) r109 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r111 : phi ps111 1608331 = 132929 :=
  next_row (p:=607) (ps:=ps110) (q:=2649) (v:=274)
    (by decide) (by decide) r110 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 1608331 = 132658 :=
  next_row (p:=613) (ps:=ps111) (q:=2623) (v:=271)
    (by decide) (by decide) r111 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r113 : phi ps113 1608331 = 132391 :=
  next_row (p:=617) (ps:=ps112) (q:=2606) (v:=267)
    (by decide) (by decide) r112 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r114 : phi ps114 1608331 = 132125 :=
  next_row (p:=619) (ps:=ps113) (q:=2598) (v:=266)
    (by decide) (by decide) r113 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r115 : phi ps115 1608331 = 131866 :=
  next_row (p:=631) (ps:=ps114) (q:=2548) (v:=259)
    (by decide) (by decide) r114 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r116 : phi ps116 1608331 = 131612 :=
  next_row (p:=641) (ps:=ps115) (q:=2509) (v:=254)
    (by decide) (by decide) r115 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r117 : phi ps117 1608331 = 131360 :=
  next_row (p:=643) (ps:=ps116) (q:=2501) (v:=252)
    (by decide) (by decide) r116 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r118 : phi ps118 1608331 = 131109 :=
  next_row (p:=647) (ps:=ps117) (q:=2485) (v:=251)
    (by decide) (by decide) r117 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r119 : phi ps119 1608331 = 130862 :=
  next_row (p:=653) (ps:=ps118) (q:=2462) (v:=247)
    (by decide) (by decide) r118 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 1608331 = 130619 :=
  next_row (p:=659) (ps:=ps119) (q:=2440) (v:=243)
    (by decide) (by decide) r119 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r121 : phi ps121 1608331 = 130378 :=
  next_row (p:=661) (ps:=ps120) (q:=2433) (v:=241)
    (by decide) (by decide) r120 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r122 : phi ps122 1608331 = 130143 :=
  next_row (p:=673) (ps:=ps121) (q:=2389) (v:=235)
    (by decide) (by decide) r121 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r123 : phi ps123 1608331 = 129913 :=
  next_row (p:=677) (ps:=ps122) (q:=2375) (v:=230)
    (by decide) (by decide) r122 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r124 : phi ps124 1608331 = 129686 :=
  next_row (p:=683) (ps:=ps123) (q:=2354) (v:=227)
    (by decide) (by decide) r123 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r125 : phi ps125 1608331 = 129465 :=
  next_row (p:=691) (ps:=ps124) (q:=2327) (v:=221)
    (by decide) (by decide) r124 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r126 : phi ps126 1608331 = 129248 :=
  next_row (p:=701) (ps:=ps125) (q:=2294) (v:=217)
    (by decide) (by decide) r125 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r127 : phi ps127 1608331 = 129037 :=
  next_row (p:=709) (ps:=ps126) (q:=2268) (v:=211)
    (by decide) (by decide) r126 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 1608331 = 128832 :=
  next_row (p:=719) (ps:=ps127) (q:=2236) (v:=205)
    (by decide) (by decide) r127 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r129 : phi ps129 1608331 = 128630 :=
  next_row (p:=727) (ps:=ps128) (q:=2212) (v:=202)
    (by decide) (by decide) r128 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r130 : phi ps130 1608331 = 128431 :=
  next_row (p:=733) (ps:=ps129) (q:=2194) (v:=199)
    (by decide) (by decide) r129 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r131 : phi ps131 1608331 = 128234 :=
  next_row (p:=739) (ps:=ps130) (q:=2176) (v:=197)
    (by decide) (by decide) r130 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r132 : phi ps132 1608331 = 128038 :=
  next_row (p:=743) (ps:=ps131) (q:=2164) (v:=196)
    (by decide) (by decide) r131 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r133 : phi ps133 1608331 = 127846 :=
  next_row (p:=751) (ps:=ps132) (q:=2141) (v:=192)
    (by decide) (by decide) r132 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r134 : phi ps134 1608331 = 127659 :=
  next_row (p:=757) (ps:=ps133) (q:=2124) (v:=187)
    (by decide) (by decide) r133 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r135 : phi ps135 1608331 = 127473 :=
  next_row (p:=761) (ps:=ps134) (q:=2113) (v:=186)
    (by decide) (by decide) r134 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 1608331 = 127291 :=
  next_row (p:=769) (ps:=ps135) (q:=2091) (v:=182)
    (by decide) (by decide) r135 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r137 : phi ps137 1608331 = 127114 :=
  next_row (p:=773) (ps:=ps136) (q:=2080) (v:=177)
    (by decide) (by decide) r136 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r138 : phi ps138 1608331 = 126941 :=
  next_row (p:=787) (ps:=ps137) (q:=2043) (v:=173)
    (by decide) (by decide) r137 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r139 : phi ps139 1608331 = 126772 :=
  next_row (p:=797) (ps:=ps138) (q:=2017) (v:=169)
    (by decide) (by decide) r138 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r140 : phi ps140 1608331 = 126610 :=
  next_row (p:=809) (ps:=ps139) (q:=1988) (v:=162)
    (by decide) (by decide) r139 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r141 : phi ps141 1608331 = 126450 :=
  next_row (p:=811) (ps:=ps140) (q:=1983) (v:=160)
    (by decide) (by decide) r140 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r142 : phi ps142 1608331 = 126293 :=
  next_row (p:=821) (ps:=ps141) (q:=1958) (v:=157)
    (by decide) (by decide) r141 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r143 : phi ps143 1608331 = 126137 :=
  next_row (p:=823) (ps:=ps142) (q:=1954) (v:=156)
    (by decide) (by decide) r142 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 1608331 = 125984 :=
  next_row (p:=827) (ps:=ps143) (q:=1944) (v:=153)
    (by decide) (by decide) r143 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r145 : phi ps145 1608331 = 125832 :=
  next_row (p:=829) (ps:=ps144) (q:=1940) (v:=152)
    (by decide) (by decide) r144 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r146 : phi ps146 1608331 = 125683 :=
  next_row (p:=839) (ps:=ps145) (q:=1916) (v:=149)
    (by decide) (by decide) r145 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r147 : phi ps147 1608331 = 125539 :=
  next_row (p:=853) (ps:=ps146) (q:=1885) (v:=144)
    (by decide) (by decide) r146 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r148 : phi ps148 1608331 = 125398 :=
  next_row (p:=857) (ps:=ps147) (q:=1876) (v:=141)
    (by decide) (by decide) r147 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r149 : phi ps149 1608331 = 125259 :=
  next_row (p:=859) (ps:=ps148) (q:=1872) (v:=139)
    (by decide) (by decide) r148 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r150 : phi ps150 1608331 = 125123 :=
  next_row (p:=863) (ps:=ps149) (q:=1863) (v:=136)
    (by decide) (by decide) r149 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r151 : phi ps151 1608331 = 124990 :=
  next_row (p:=877) (ps:=ps150) (q:=1833) (v:=133)
    (by decide) (by decide) r150 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r152 : phi ps152 1608331 = 124859 :=
  next_row (p:=881) (ps:=ps151) (q:=1825) (v:=131)
    (by decide) (by decide) r151 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r153 : phi ps153 1608331 = 124730 :=
  next_row (p:=883) (ps:=ps152) (q:=1821) (v:=129)
    (by decide) (by decide) r152 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r154 : phi ps154 1608331 = 124602 :=
  next_row (p:=887) (ps:=ps153) (q:=1813) (v:=128)
    (by decide) (by decide) r153 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r155 : phi ps155 1608331 = 124481 :=
  next_row (p:=907) (ps:=ps154) (q:=1773) (v:=121)
    (by decide) (by decide) r154 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r156 : phi ps156 1608331 = 124361 :=
  next_row (p:=911) (ps:=ps155) (q:=1765) (v:=120)
    (by decide) (by decide) r155 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r157 : phi ps157 1608331 = 124244 :=
  next_row (p:=919) (ps:=ps156) (q:=1750) (v:=117)
    (by decide) (by decide) r156 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r158 : phi ps158 1608331 = 124131 :=
  next_row (p:=929) (ps:=ps157) (q:=1731) (v:=113)
    (by decide) (by decide) r157 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r159 : phi ps159 1608331 = 124021 :=
  next_row (p:=937) (ps:=ps158) (q:=1716) (v:=110)
    (by decide) (by decide) r158 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r160 : phi ps160 1608331 = 123912 :=
  next_row (p:=941) (ps:=ps159) (q:=1709) (v:=109)
    (by decide) (by decide) r159 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r161 : phi ps161 1608331 = 123806 :=
  next_row (p:=947) (ps:=ps160) (q:=1698) (v:=106)
    (by decide) (by decide) r160 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r162 : phi ps162 1608331 = 123703 :=
  next_row (p:=953) (ps:=ps161) (q:=1687) (v:=103)
    (by decide) (by decide) r161 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r163 : phi ps163 1608331 = 123603 :=
  next_row (p:=967) (ps:=ps162) (q:=1663) (v:=100)
    (by decide) (by decide) r162 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r164 : phi ps164 1608331 = 123506 :=
  next_row (p:=971) (ps:=ps163) (q:=1656) (v:=97)
    (by decide) (by decide) r163 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r165 : phi ps165 1608331 = 123410 :=
  next_row (p:=977) (ps:=ps164) (q:=1646) (v:=96)
    (by decide) (by decide) r164 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r166 : phi ps166 1608331 = 123316 :=
  next_row (p:=983) (ps:=ps165) (q:=1636) (v:=94)
    (by decide) (by decide) r165 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r167 : phi ps167 1608331 = 123224 :=
  next_row (p:=991) (ps:=ps166) (q:=1622) (v:=92)
    (by decide) (by decide) r166 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r168 : phi ps168 1608331 = 123135 :=
  next_row (p:=997) (ps:=ps167) (q:=1613) (v:=89)
    (by decide) (by decide) r167 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r169 : phi ps169 1608331 = 123052 :=
  next_row (p:=1009) (ps:=ps168) (q:=1593) (v:=83)
    (by decide) (by decide) r168 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r170 : phi ps170 1608331 = 122970 :=
  next_row (p:=1013) (ps:=ps169) (q:=1587) (v:=82)
    (by decide) (by decide) r169 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r171 : phi ps171 1608331 = 122891 :=
  next_row (p:=1019) (ps:=ps170) (q:=1578) (v:=79)
    (by decide) (by decide) r170 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r172 : phi ps172 1608331 = 122813 :=
  next_row (p:=1021) (ps:=ps171) (q:=1575) (v:=78)
    (by decide) (by decide) r171 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r173 : phi ps173 1608331 = 122738 :=
  next_row (p:=1031) (ps:=ps172) (q:=1559) (v:=75)
    (by decide) (by decide) r172 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r174 : phi ps174 1608331 = 122665 :=
  next_row (p:=1033) (ps:=ps173) (q:=1556) (v:=73)
    (by decide) (by decide) r173 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r175 : phi ps175 1608331 = 122595 :=
  next_row (p:=1039) (ps:=ps174) (q:=1547) (v:=70)
    (by decide) (by decide) r174 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r176 : phi ps176 1608331 = 122527 :=
  next_row (p:=1049) (ps:=ps175) (q:=1533) (v:=68)
    (by decide) (by decide) r175 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r177 : phi ps177 1608331 = 122461 :=
  next_row (p:=1051) (ps:=ps176) (q:=1530) (v:=66)
    (by decide) (by decide) r176 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r178 : phi ps178 1608331 = 122397 :=
  next_row (p:=1061) (ps:=ps177) (q:=1515) (v:=64)
    (by decide) (by decide) r177 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r179 : phi ps179 1608331 = 122334 :=
  next_row (p:=1063) (ps:=ps178) (q:=1513) (v:=63)
    (by decide) (by decide) r178 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r180 : phi ps180 1608331 = 122273 :=
  next_row (p:=1069) (ps:=ps179) (q:=1504) (v:=61)
    (by decide) (by decide) r179 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r181 : phi ps181 1608331 = 122219 :=
  next_row (p:=1087) (ps:=ps180) (q:=1479) (v:=54)
    (by decide) (by decide) r180 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r182 : phi ps182 1608331 = 122166 :=
  next_row (p:=1091) (ps:=ps181) (q:=1474) (v:=53)
    (by decide) (by decide) r181 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r183 : phi ps183 1608331 = 122114 :=
  next_row (p:=1093) (ps:=ps182) (q:=1471) (v:=52)
    (by decide) (by decide) r182 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r184 : phi ps184 1608331 = 122064 :=
  next_row (p:=1097) (ps:=ps183) (q:=1466) (v:=50)
    (by decide) (by decide) r183 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r185 : phi ps185 1608331 = 122016 :=
  next_row (p:=1103) (ps:=ps184) (q:=1458) (v:=48)
    (by decide) (by decide) r184 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r186 : phi ps186 1608331 = 121971 :=
  next_row (p:=1109) (ps:=ps185) (q:=1450) (v:=45)
    (by decide) (by decide) r185 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r187 : phi ps187 1608331 = 121928 :=
  next_row (p:=1117) (ps:=ps186) (q:=1439) (v:=43)
    (by decide) (by decide) r186 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r188 : phi ps188 1608331 = 121888 :=
  next_row (p:=1123) (ps:=ps187) (q:=1432) (v:=40)
    (by decide) (by decide) r187 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r189 : phi ps189 1608331 = 121851 :=
  next_row (p:=1129) (ps:=ps188) (q:=1424) (v:=37)
    (by decide) (by decide) r188 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r190 : phi ps190 1608331 = 121818 :=
  next_row (p:=1151) (ps:=ps189) (q:=1397) (v:=33)
    (by decide) (by decide) r189 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r191 : phi ps191 1608331 = 121786 :=
  next_row (p:=1153) (ps:=ps190) (q:=1394) (v:=32)
    (by decide) (by decide) r190 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r192 : phi ps192 1608331 = 121755 :=
  next_row (p:=1163) (ps:=ps191) (q:=1382) (v:=31)
    (by decide) (by decide) r191 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r193 : phi ps193 1608331 = 121726 :=
  next_row (p:=1171) (ps:=ps192) (q:=1373) (v:=29)
    (by decide) (by decide) r192 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r194 : phi ps194 1608331 = 121700 :=
  next_row (p:=1181) (ps:=ps193) (q:=1361) (v:=26)
    (by decide) (by decide) r193 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r195 : phi ps195 1608331 = 121676 :=
  next_row (p:=1187) (ps:=ps194) (q:=1354) (v:=24)
    (by decide) (by decide) r194 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r196 : phi ps196 1608331 = 121653 :=
  next_row (p:=1193) (ps:=ps195) (q:=1348) (v:=23)
    (by decide) (by decide) r195 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r197 : phi ps197 1608331 = 121631 :=
  next_row (p:=1201) (ps:=ps196) (q:=1339) (v:=22)
    (by decide) (by decide) r196 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r198 : phi ps198 1608331 = 121611 :=
  next_row (p:=1213) (ps:=ps197) (q:=1325) (v:=20)
    (by decide) (by decide) r197 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r199 : phi ps199 1608331 = 121592 :=
  next_row (p:=1217) (ps:=ps198) (q:=1321) (v:=19)
    (by decide) (by decide) r198 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r200 : phi ps200 1608331 = 121576 :=
  next_row (p:=1223) (ps:=ps199) (q:=1315) (v:=16)
    (by decide) (by decide) r199 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r201 : phi ps201 1608331 = 121561 :=
  next_row (p:=1229) (ps:=ps200) (q:=1308) (v:=15)
    (by decide) (by decide) r200 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r202 : phi ps202 1608331 = 121548 :=
  next_row (p:=1231) (ps:=ps201) (q:=1306) (v:=13)
    (by decide) (by decide) r201 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r203 : phi ps203 1608331 = 121538 :=
  next_row (p:=1237) (ps:=ps202) (q:=1300) (v:=10)
    (by decide) (by decide) r202 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r204 : phi ps204 1608331 = 121532 :=
  next_row (p:=1249) (ps:=ps203) (q:=1287) (v:=6)
    (by decide) (by decide) r203 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r205 : phi ps205 1608331 = 121529 :=
  next_row (p:=1259) (ps:=ps204) (q:=1277) (v:=3)
    (by decide) (by decide) r204 (by decide +kernel) (by decide)

set_option maxRecDepth 20000 in
theorem rank : Nat.primeCounting 1608331 = 121733 :=
  of_rows (t:=1608331) (c:=121733) (a:=121529) (p:=1268) (ps:=ps205) (b:=205) (by decide) (by decide) (by decide)
    list1268 (by decide) r205 (by decide)
end A247824Rank1608331
