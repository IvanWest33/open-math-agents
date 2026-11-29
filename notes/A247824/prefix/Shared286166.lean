import QuickLists

/-! Exact inclusive prime count at 286166. Each row removes multiples of one more prime. -/
namespace A247824Rank286166
open A247824Legendre A247824PrimeLists
private theorem r0 : phi ps0 286166 = 286166 := rfl

set_option maxRecDepth 8000 in
private theorem r1 : phi ps1 286166 = 143083 :=
  next_row (p:=2) (ps:=ps0) (q:=143083) (v:=143083)
    (by decide) (by decide) r0 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r2 : phi ps2 286166 = 95389 :=
  next_row (p:=3) (ps:=ps1) (q:=95388) (v:=47694)
    (by decide) (by decide) r1 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r3 : phi ps3 286166 = 76311 :=
  next_row (p:=5) (ps:=ps2) (q:=57233) (v:=19078)
    (by decide) (by decide) r2 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r4 : phi ps4 286166 = 65409 :=
  next_row (p:=7) (ps:=ps3) (q:=40880) (v:=10902)
    (by decide) (by decide) r3 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r5 : phi ps5 286166 = 59463 :=
  next_row (p:=11) (ps:=ps4) (q:=26015) (v:=5946)
    (by decide) (by decide) r4 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r6 : phi ps6 286166 = 54890 :=
  next_row (p:=13) (ps:=ps5) (q:=22012) (v:=4573)
    (by decide) (by decide) r5 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r7 : phi ps7 286166 = 51661 :=
  next_row (p:=17) (ps:=ps6) (q:=16833) (v:=3229)
    (by decide) (by decide) r6 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 286166 = 48942 :=
  next_row (p:=19) (ps:=ps7) (q:=15061) (v:=2719)
    (by decide) (by decide) r7 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r9 : phi ps9 286166 = 46814 :=
  next_row (p:=23) (ps:=ps8) (q:=12442) (v:=2128)
    (by decide) (by decide) r8 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r10 : phi ps10 286166 = 45199 :=
  next_row (p:=29) (ps:=ps9) (q:=9867) (v:=1615)
    (by decide) (by decide) r9 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r11 : phi ps11 286166 = 43749 :=
  next_row (p:=31) (ps:=ps10) (q:=9231) (v:=1450)
    (by decide) (by decide) r10 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r12 : phi ps12 286166 = 42579 :=
  next_row (p:=37) (ps:=ps11) (q:=7734) (v:=1170)
    (by decide) (by decide) r11 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r13 : phi ps13 286166 = 41556 :=
  next_row (p:=41) (ps:=ps12) (q:=6979) (v:=1023)
    (by decide) (by decide) r12 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r14 : phi ps14 286166 = 40610 :=
  next_row (p:=43) (ps:=ps13) (q:=6655) (v:=946)
    (by decide) (by decide) r13 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r15 : phi ps15 286166 = 39766 :=
  next_row (p:=47) (ps:=ps14) (q:=6088) (v:=844)
    (by decide) (by decide) r14 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 286166 = 39036 :=
  next_row (p:=53) (ps:=ps15) (q:=5399) (v:=730)
    (by decide) (by decide) r15 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r17 : phi ps17 286166 = 38388 :=
  next_row (p:=59) (ps:=ps16) (q:=4850) (v:=648)
    (by decide) (by decide) r16 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r18 : phi ps18 286166 = 37765 :=
  next_row (p:=61) (ps:=ps17) (q:=4691) (v:=623)
    (by decide) (by decide) r17 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r19 : phi ps19 286166 = 37196 :=
  next_row (p:=67) (ps:=ps18) (q:=4271) (v:=569)
    (by decide) (by decide) r18 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r20 : phi ps20 286166 = 36657 :=
  next_row (p:=71) (ps:=ps19) (q:=4030) (v:=539)
    (by decide) (by decide) r19 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r21 : phi ps21 286166 = 36133 :=
  next_row (p:=73) (ps:=ps20) (q:=3920) (v:=524)
    (by decide) (by decide) r20 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r22 : phi ps22 286166 = 35647 :=
  next_row (p:=79) (ps:=ps21) (q:=3622) (v:=486)
    (by decide) (by decide) r21 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r23 : phi ps23 286166 = 35187 :=
  next_row (p:=83) (ps:=ps22) (q:=3447) (v:=460)
    (by decide) (by decide) r22 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 286166 = 34755 :=
  next_row (p:=89) (ps:=ps23) (q:=3215) (v:=432)
    (by decide) (by decide) r23 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r25 : phi ps25 286166 = 34354 :=
  next_row (p:=97) (ps:=ps24) (q:=2950) (v:=401)
    (by decide) (by decide) r24 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r26 : phi ps26 286166 = 33967 :=
  next_row (p:=101) (ps:=ps25) (q:=2833) (v:=387)
    (by decide) (by decide) r25 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r27 : phi ps27 286166 = 33588 :=
  next_row (p:=103) (ps:=ps26) (q:=2778) (v:=379)
    (by decide) (by decide) r26 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r28 : phi ps28 286166 = 33227 :=
  next_row (p:=107) (ps:=ps27) (q:=2674) (v:=361)
    (by decide) (by decide) r27 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r29 : phi ps29 286166 = 32873 :=
  next_row (p:=109) (ps:=ps28) (q:=2625) (v:=354)
    (by decide) (by decide) r28 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r30 : phi ps30 286166 = 32531 :=
  next_row (p:=113) (ps:=ps29) (q:=2532) (v:=342)
    (by decide) (by decide) r29 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r31 : phi ps31 286166 = 32225 :=
  next_row (p:=127) (ps:=ps30) (q:=2253) (v:=306)
    (by decide) (by decide) r30 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 286166 = 31928 :=
  next_row (p:=131) (ps:=ps31) (q:=2184) (v:=297)
    (by decide) (by decide) r31 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r33 : phi ps33 286166 = 31644 :=
  next_row (p:=137) (ps:=ps32) (q:=2088) (v:=284)
    (by decide) (by decide) r32 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r34 : phi ps34 286166 = 31366 :=
  next_row (p:=139) (ps:=ps33) (q:=2058) (v:=278)
    (by decide) (by decide) r33 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r35 : phi ps35 286166 = 31106 :=
  next_row (p:=149) (ps:=ps34) (q:=1920) (v:=260)
    (by decide) (by decide) r34 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r36 : phi ps36 286166 = 30850 :=
  next_row (p:=151) (ps:=ps35) (q:=1895) (v:=256)
    (by decide) (by decide) r35 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r37 : phi ps37 286166 = 30605 :=
  next_row (p:=157) (ps:=ps36) (q:=1822) (v:=245)
    (by decide) (by decide) r36 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r38 : phi ps38 286166 = 30368 :=
  next_row (p:=163) (ps:=ps37) (q:=1755) (v:=237)
    (by decide) (by decide) r37 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r39 : phi ps39 286166 = 30138 :=
  next_row (p:=167) (ps:=ps38) (q:=1713) (v:=230)
    (by decide) (by decide) r38 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 286166 = 29917 :=
  next_row (p:=173) (ps:=ps39) (q:=1654) (v:=221)
    (by decide) (by decide) r39 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r41 : phi ps41 286166 = 29705 :=
  next_row (p:=179) (ps:=ps40) (q:=1598) (v:=212)
    (by decide) (by decide) r40 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r42 : phi ps42 286166 = 29496 :=
  next_row (p:=181) (ps:=ps41) (q:=1581) (v:=209)
    (by decide) (by decide) r41 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r43 : phi ps43 286166 = 29299 :=
  next_row (p:=191) (ps:=ps42) (q:=1498) (v:=197)
    (by decide) (by decide) r42 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r44 : phi ps44 286166 = 29107 :=
  next_row (p:=193) (ps:=ps43) (q:=1482) (v:=192)
    (by decide) (by decide) r43 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r45 : phi ps45 286166 = 28920 :=
  next_row (p:=197) (ps:=ps44) (q:=1452) (v:=187)
    (by decide) (by decide) r44 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r46 : phi ps46 286166 = 28737 :=
  next_row (p:=199) (ps:=ps45) (q:=1438) (v:=183)
    (by decide) (by decide) r45 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r47 : phi ps47 286166 = 28565 :=
  next_row (p:=211) (ps:=ps46) (q:=1356) (v:=172)
    (by decide) (by decide) r46 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 286166 = 28403 :=
  next_row (p:=223) (ps:=ps47) (q:=1283) (v:=162)
    (by decide) (by decide) r47 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r49 : phi ps49 286166 = 28245 :=
  next_row (p:=227) (ps:=ps48) (q:=1260) (v:=158)
    (by decide) (by decide) r48 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r50 : phi ps50 286166 = 28089 :=
  next_row (p:=229) (ps:=ps49) (q:=1249) (v:=156)
    (by decide) (by decide) r49 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r51 : phi ps51 286166 = 27938 :=
  next_row (p:=233) (ps:=ps50) (q:=1228) (v:=151)
    (by decide) (by decide) r50 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r52 : phi ps52 286166 = 27792 :=
  next_row (p:=239) (ps:=ps51) (q:=1197) (v:=146)
    (by decide) (by decide) r51 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r53 : phi ps53 286166 = 27648 :=
  next_row (p:=241) (ps:=ps52) (q:=1187) (v:=144)
    (by decide) (by decide) r52 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r54 : phi ps54 286166 = 27511 :=
  next_row (p:=251) (ps:=ps53) (q:=1140) (v:=137)
    (by decide) (by decide) r53 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r55 : phi ps55 286166 = 27378 :=
  next_row (p:=257) (ps:=ps54) (q:=1113) (v:=133)
    (by decide) (by decide) r54 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 286166 = 27251 :=
  next_row (p:=263) (ps:=ps55) (q:=1088) (v:=127)
    (by decide) (by decide) r55 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r57 : phi ps57 286166 = 27127 :=
  next_row (p:=269) (ps:=ps56) (q:=1063) (v:=124)
    (by decide) (by decide) r56 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r58 : phi ps58 286166 = 27006 :=
  next_row (p:=271) (ps:=ps57) (q:=1055) (v:=121)
    (by decide) (by decide) r57 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r59 : phi ps59 286166 = 26889 :=
  next_row (p:=277) (ps:=ps58) (q:=1033) (v:=117)
    (by decide) (by decide) r58 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r60 : phi ps60 286166 = 26777 :=
  next_row (p:=281) (ps:=ps59) (q:=1018) (v:=112)
    (by decide) (by decide) r59 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r61 : phi ps61 286166 = 26667 :=
  next_row (p:=283) (ps:=ps60) (q:=1011) (v:=110)
    (by decide) (by decide) r60 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r62 : phi ps62 286166 = 26563 :=
  next_row (p:=293) (ps:=ps61) (q:=976) (v:=104)
    (by decide) (by decide) r61 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r63 : phi ps63 286166 = 26466 :=
  next_row (p:=307) (ps:=ps62) (q:=932) (v:=97)
    (by decide) (by decide) r62 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 286166 = 26371 :=
  next_row (p:=311) (ps:=ps63) (q:=920) (v:=95)
    (by decide) (by decide) r63 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r65 : phi ps65 286166 = 26278 :=
  next_row (p:=313) (ps:=ps64) (q:=914) (v:=93)
    (by decide) (by decide) r64 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r66 : phi ps66 286166 = 26188 :=
  next_row (p:=317) (ps:=ps65) (q:=902) (v:=90)
    (by decide) (by decide) r65 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r67 : phi ps67 286166 = 26103 :=
  next_row (p:=331) (ps:=ps66) (q:=864) (v:=85)
    (by decide) (by decide) r66 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r68 : phi ps68 286166 = 26023 :=
  next_row (p:=337) (ps:=ps67) (q:=849) (v:=80)
    (by decide) (by decide) r67 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r69 : phi ps69 286166 = 25947 :=
  next_row (p:=347) (ps:=ps68) (q:=824) (v:=76)
    (by decide) (by decide) r68 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r70 : phi ps70 286166 = 25874 :=
  next_row (p:=349) (ps:=ps69) (q:=819) (v:=73)
    (by decide) (by decide) r69 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r71 : phi ps71 286166 = 25803 :=
  next_row (p:=353) (ps:=ps70) (q:=810) (v:=71)
    (by decide) (by decide) r70 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 286166 = 25734 :=
  next_row (p:=359) (ps:=ps71) (q:=797) (v:=69)
    (by decide) (by decide) r71 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r73 : phi ps73 286166 = 25668 :=
  next_row (p:=367) (ps:=ps72) (q:=779) (v:=66)
    (by decide) (by decide) r72 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r74 : phi ps74 286166 = 25605 :=
  next_row (p:=373) (ps:=ps73) (q:=767) (v:=63)
    (by decide) (by decide) r73 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r75 : phi ps75 286166 = 25545 :=
  next_row (p:=379) (ps:=ps74) (q:=755) (v:=60)
    (by decide) (by decide) r74 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r76 : phi ps76 286166 = 25487 :=
  next_row (p:=383) (ps:=ps75) (q:=747) (v:=58)
    (by decide) (by decide) r75 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r77 : phi ps77 286166 = 25432 :=
  next_row (p:=389) (ps:=ps76) (q:=735) (v:=55)
    (by decide) (by decide) r76 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r78 : phi ps78 286166 = 25380 :=
  next_row (p:=397) (ps:=ps77) (q:=720) (v:=52)
    (by decide) (by decide) r77 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r79 : phi ps79 286166 = 25330 :=
  next_row (p:=401) (ps:=ps78) (q:=713) (v:=50)
    (by decide) (by decide) r78 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 286166 = 25283 :=
  next_row (p:=409) (ps:=ps79) (q:=699) (v:=47)
    (by decide) (by decide) r79 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r81 : phi ps81 286166 = 25239 :=
  next_row (p:=419) (ps:=ps80) (q:=682) (v:=44)
    (by decide) (by decide) r80 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r82 : phi ps82 286166 = 25196 :=
  next_row (p:=421) (ps:=ps81) (q:=679) (v:=43)
    (by decide) (by decide) r81 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r83 : phi ps83 286166 = 25156 :=
  next_row (p:=431) (ps:=ps82) (q:=663) (v:=40)
    (by decide) (by decide) r82 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r84 : phi ps84 286166 = 25118 :=
  next_row (p:=433) (ps:=ps83) (q:=660) (v:=38)
    (by decide) (by decide) r83 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r85 : phi ps85 286166 = 25083 :=
  next_row (p:=439) (ps:=ps84) (q:=651) (v:=35)
    (by decide) (by decide) r84 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r86 : phi ps86 286166 = 25050 :=
  next_row (p:=443) (ps:=ps85) (q:=645) (v:=33)
    (by decide) (by decide) r85 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r87 : phi ps87 286166 = 25020 :=
  next_row (p:=449) (ps:=ps86) (q:=637) (v:=30)
    (by decide) (by decide) r86 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 286166 = 24992 :=
  next_row (p:=457) (ps:=ps87) (q:=626) (v:=28)
    (by decide) (by decide) r87 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r89 : phi ps89 286166 = 24965 :=
  next_row (p:=461) (ps:=ps88) (q:=620) (v:=27)
    (by decide) (by decide) r88 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r90 : phi ps90 286166 = 24940 :=
  next_row (p:=463) (ps:=ps89) (q:=618) (v:=25)
    (by decide) (by decide) r89 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r91 : phi ps91 286166 = 24918 :=
  next_row (p:=467) (ps:=ps90) (q:=612) (v:=22)
    (by decide) (by decide) r90 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r92 : phi ps92 286166 = 24900 :=
  next_row (p:=479) (ps:=ps91) (q:=597) (v:=18)
    (by decide) (by decide) r91 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r93 : phi ps93 286166 = 24884 :=
  next_row (p:=487) (ps:=ps92) (q:=587) (v:=16)
    (by decide) (by decide) r92 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r94 : phi ps94 286166 = 24870 :=
  next_row (p:=491) (ps:=ps93) (q:=582) (v:=14)
    (by decide) (by decide) r93 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r95 : phi ps95 286166 = 24858 :=
  next_row (p:=499) (ps:=ps94) (q:=573) (v:=12)
    (by decide) (by decide) r94 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 286166 = 24849 :=
  next_row (p:=503) (ps:=ps95) (q:=568) (v:=9)
    (by decide) (by decide) r95 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r97 : phi ps97 286166 = 24842 :=
  next_row (p:=509) (ps:=ps96) (q:=562) (v:=7)
    (by decide) (by decide) r96 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r98 : phi ps98 286166 = 24837 :=
  next_row (p:=521) (ps:=ps97) (q:=549) (v:=5)
    (by decide) (by decide) r97 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r99 : phi ps99 286166 = 24833 :=
  next_row (p:=523) (ps:=ps98) (q:=547) (v:=4)
    (by decide) (by decide) r98 (by decide +kernel) (by decide)

set_option maxRecDepth 20000 in
theorem rank : Nat.primeCounting 286166 = 24931 :=
  of_rows (t:=286166) (c:=24931) (a:=24833) (p:=534) (ps:=ps99) (b:=99) (by decide) (by decide) (by decide)
    list534 (by decide) r99 (by decide)
end A247824Rank286166
