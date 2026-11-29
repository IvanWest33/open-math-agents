import QuickLists

/-! Exact inclusive prime count at 685062. Each row removes multiples of one more prime. -/
namespace A247824Rank685062
open A247824Legendre A247824PrimeLists
private theorem r0 : phi ps0 685062 = 685062 := rfl

set_option maxRecDepth 8000 in
private theorem r1 : phi ps1 685062 = 342531 :=
  next_row (p:=2) (ps:=ps0) (q:=342531) (v:=342531)
    (by decide) (by decide) r0 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r2 : phi ps2 685062 = 228354 :=
  next_row (p:=3) (ps:=ps1) (q:=228354) (v:=114177)
    (by decide) (by decide) r1 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r3 : phi ps3 685062 = 182683 :=
  next_row (p:=5) (ps:=ps2) (q:=137012) (v:=45671)
    (by decide) (by decide) r2 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r4 : phi ps4 685062 = 156586 :=
  next_row (p:=7) (ps:=ps3) (q:=97866) (v:=26097)
    (by decide) (by decide) r3 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r5 : phi ps5 685062 = 142351 :=
  next_row (p:=11) (ps:=ps4) (q:=62278) (v:=14235)
    (by decide) (by decide) r4 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r6 : phi ps6 685062 = 131400 :=
  next_row (p:=13) (ps:=ps5) (q:=52697) (v:=10951)
    (by decide) (by decide) r5 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r7 : phi ps7 685062 = 123669 :=
  next_row (p:=17) (ps:=ps6) (q:=40297) (v:=7731)
    (by decide) (by decide) r6 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 685062 = 117161 :=
  next_row (p:=19) (ps:=ps7) (q:=36055) (v:=6508)
    (by decide) (by decide) r7 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r9 : phi ps9 685062 = 112067 :=
  next_row (p:=23) (ps:=ps8) (q:=29785) (v:=5094)
    (by decide) (by decide) r8 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r10 : phi ps10 685062 = 108200 :=
  next_row (p:=29) (ps:=ps9) (q:=23622) (v:=3867)
    (by decide) (by decide) r9 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r11 : phi ps11 685062 = 104708 :=
  next_row (p:=31) (ps:=ps10) (q:=22098) (v:=3492)
    (by decide) (by decide) r10 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r12 : phi ps12 685062 = 101880 :=
  next_row (p:=37) (ps:=ps11) (q:=18515) (v:=2828)
    (by decide) (by decide) r11 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r13 : phi ps13 685062 = 99407 :=
  next_row (p:=41) (ps:=ps12) (q:=16708) (v:=2473)
    (by decide) (by decide) r12 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r14 : phi ps14 685062 = 97115 :=
  next_row (p:=43) (ps:=ps13) (q:=15931) (v:=2292)
    (by decide) (by decide) r13 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r15 : phi ps15 685062 = 95082 :=
  next_row (p:=47) (ps:=ps14) (q:=14575) (v:=2033)
    (by decide) (by decide) r14 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 685062 = 93323 :=
  next_row (p:=53) (ps:=ps15) (q:=12925) (v:=1759)
    (by decide) (by decide) r15 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r17 : phi ps17 685062 = 91783 :=
  next_row (p:=59) (ps:=ps16) (q:=11611) (v:=1540)
    (by decide) (by decide) r16 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r18 : phi ps18 685062 = 90319 :=
  next_row (p:=61) (ps:=ps17) (q:=11230) (v:=1464)
    (by decide) (by decide) r17 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r19 : phi ps19 685062 = 89006 :=
  next_row (p:=67) (ps:=ps18) (q:=10224) (v:=1313)
    (by decide) (by decide) r18 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r20 : phi ps20 685062 = 87785 :=
  next_row (p:=71) (ps:=ps19) (q:=9648) (v:=1221)
    (by decide) (by decide) r19 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r21 : phi ps21 685062 = 86612 :=
  next_row (p:=73) (ps:=ps20) (q:=9384) (v:=1173)
    (by decide) (by decide) r20 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r22 : phi ps22 685062 = 85538 :=
  next_row (p:=79) (ps:=ps21) (q:=8671) (v:=1074)
    (by decide) (by decide) r21 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r23 : phi ps23 685062 = 84520 :=
  next_row (p:=83) (ps:=ps22) (q:=8253) (v:=1018)
    (by decide) (by decide) r22 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 685062 = 83566 :=
  next_row (p:=89) (ps:=ps23) (q:=7697) (v:=954)
    (by decide) (by decide) r23 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r25 : phi ps25 685062 = 82682 :=
  next_row (p:=97) (ps:=ps24) (q:=7062) (v:=884)
    (by decide) (by decide) r24 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r26 : phi ps26 685062 = 81833 :=
  next_row (p:=101) (ps:=ps25) (q:=6782) (v:=849)
    (by decide) (by decide) r25 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r27 : phi ps27 685062 = 81002 :=
  next_row (p:=103) (ps:=ps26) (q:=6651) (v:=831)
    (by decide) (by decide) r26 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r28 : phi ps28 685062 = 80194 :=
  next_row (p:=107) (ps:=ps27) (q:=6402) (v:=808)
    (by decide) (by decide) r27 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r29 : phi ps29 685062 = 79404 :=
  next_row (p:=109) (ps:=ps28) (q:=6284) (v:=790)
    (by decide) (by decide) r28 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r30 : phi ps30 685062 = 78642 :=
  next_row (p:=113) (ps:=ps29) (q:=6062) (v:=762)
    (by decide) (by decide) r29 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r31 : phi ps31 685062 = 77960 :=
  next_row (p:=127) (ps:=ps30) (q:=5394) (v:=682)
    (by decide) (by decide) r30 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 685062 = 77296 :=
  next_row (p:=131) (ps:=ps31) (q:=5229) (v:=664)
    (by decide) (by decide) r31 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r33 : phi ps33 685062 = 76658 :=
  next_row (p:=137) (ps:=ps32) (q:=5000) (v:=638)
    (by decide) (by decide) r32 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r34 : phi ps34 685062 = 76033 :=
  next_row (p:=139) (ps:=ps33) (q:=4928) (v:=625)
    (by decide) (by decide) r33 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r35 : phi ps35 685062 = 75444 :=
  next_row (p:=149) (ps:=ps34) (q:=4597) (v:=589)
    (by decide) (by decide) r34 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r36 : phi ps36 685062 = 74863 :=
  next_row (p:=151) (ps:=ps35) (q:=4536) (v:=581)
    (by decide) (by decide) r35 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r37 : phi ps37 685062 = 74302 :=
  next_row (p:=157) (ps:=ps36) (q:=4363) (v:=561)
    (by decide) (by decide) r36 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r38 : phi ps38 685062 = 73763 :=
  next_row (p:=163) (ps:=ps37) (q:=4202) (v:=539)
    (by decide) (by decide) r37 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r39 : phi ps39 685062 = 73235 :=
  next_row (p:=167) (ps:=ps38) (q:=4102) (v:=528)
    (by decide) (by decide) r38 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 685062 = 72725 :=
  next_row (p:=173) (ps:=ps39) (q:=3959) (v:=510)
    (by decide) (by decide) r39 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r41 : phi ps41 685062 = 72233 :=
  next_row (p:=179) (ps:=ps40) (q:=3827) (v:=492)
    (by decide) (by decide) r40 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r42 : phi ps42 685062 = 71747 :=
  next_row (p:=181) (ps:=ps41) (q:=3784) (v:=486)
    (by decide) (by decide) r41 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r43 : phi ps43 685062 = 71286 :=
  next_row (p:=191) (ps:=ps42) (q:=3586) (v:=461)
    (by decide) (by decide) r42 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r44 : phi ps44 685062 = 70831 :=
  next_row (p:=193) (ps:=ps43) (q:=3549) (v:=455)
    (by decide) (by decide) r43 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r45 : phi ps45 685062 = 70387 :=
  next_row (p:=197) (ps:=ps44) (q:=3477) (v:=444)
    (by decide) (by decide) r44 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r46 : phi ps46 685062 = 69950 :=
  next_row (p:=199) (ps:=ps45) (q:=3442) (v:=437)
    (by decide) (by decide) r45 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r47 : phi ps47 685062 = 69538 :=
  next_row (p:=211) (ps:=ps46) (q:=3246) (v:=412)
    (by decide) (by decide) r46 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 685062 = 69145 :=
  next_row (p:=223) (ps:=ps47) (q:=3072) (v:=393)
    (by decide) (by decide) r47 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r49 : phi ps49 685062 = 68760 :=
  next_row (p:=227) (ps:=ps48) (q:=3017) (v:=385)
    (by decide) (by decide) r48 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r50 : phi ps50 685062 = 68379 :=
  next_row (p:=229) (ps:=ps49) (q:=2991) (v:=381)
    (by decide) (by decide) r49 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r51 : phi ps51 685062 = 68004 :=
  next_row (p:=233) (ps:=ps50) (q:=2940) (v:=375)
    (by decide) (by decide) r50 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r52 : phi ps52 685062 = 67638 :=
  next_row (p:=239) (ps:=ps51) (q:=2866) (v:=366)
    (by decide) (by decide) r51 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r53 : phi ps53 685062 = 67277 :=
  next_row (p:=241) (ps:=ps52) (q:=2842) (v:=361)
    (by decide) (by decide) r52 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r54 : phi ps54 685062 = 66931 :=
  next_row (p:=251) (ps:=ps53) (q:=2729) (v:=346)
    (by decide) (by decide) r53 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r55 : phi ps55 685062 = 66598 :=
  next_row (p:=257) (ps:=ps54) (q:=2665) (v:=333)
    (by decide) (by decide) r54 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 685062 = 66274 :=
  next_row (p:=263) (ps:=ps55) (q:=2604) (v:=324)
    (by decide) (by decide) r55 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r57 : phi ps57 685062 = 65957 :=
  next_row (p:=269) (ps:=ps56) (q:=2546) (v:=317)
    (by decide) (by decide) r56 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r58 : phi ps58 685062 = 65644 :=
  next_row (p:=271) (ps:=ps57) (q:=2527) (v:=313)
    (by decide) (by decide) r57 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r59 : phi ps59 685062 = 65335 :=
  next_row (p:=277) (ps:=ps58) (q:=2473) (v:=309)
    (by decide) (by decide) r58 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r60 : phi ps60 685062 = 65032 :=
  next_row (p:=281) (ps:=ps59) (q:=2437) (v:=303)
    (by decide) (by decide) r59 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r61 : phi ps61 685062 = 64732 :=
  next_row (p:=283) (ps:=ps60) (q:=2420) (v:=300)
    (by decide) (by decide) r60 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r62 : phi ps62 685062 = 64447 :=
  next_row (p:=293) (ps:=ps61) (q:=2338) (v:=285)
    (by decide) (by decide) r61 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r63 : phi ps63 685062 = 64177 :=
  next_row (p:=307) (ps:=ps62) (q:=2231) (v:=270)
    (by decide) (by decide) r62 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 685062 = 63912 :=
  next_row (p:=311) (ps:=ps63) (q:=2202) (v:=265)
    (by decide) (by decide) r63 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r65 : phi ps65 685062 = 63648 :=
  next_row (p:=313) (ps:=ps64) (q:=2188) (v:=264)
    (by decide) (by decide) r64 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r66 : phi ps66 685062 = 63386 :=
  next_row (p:=317) (ps:=ps65) (q:=2161) (v:=262)
    (by decide) (by decide) r65 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r67 : phi ps67 685062 = 63139 :=
  next_row (p:=331) (ps:=ps66) (q:=2069) (v:=247)
    (by decide) (by decide) r66 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r68 : phi ps68 685062 = 62897 :=
  next_row (p:=337) (ps:=ps67) (q:=2032) (v:=242)
    (by decide) (by decide) r67 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r69 : phi ps69 685062 = 62666 :=
  next_row (p:=347) (ps:=ps68) (q:=1974) (v:=231)
    (by decide) (by decide) r68 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r70 : phi ps70 685062 = 62437 :=
  next_row (p:=349) (ps:=ps69) (q:=1962) (v:=229)
    (by decide) (by decide) r69 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r71 : phi ps71 685062 = 62211 :=
  next_row (p:=353) (ps:=ps70) (q:=1940) (v:=226)
    (by decide) (by decide) r70 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 685062 = 61989 :=
  next_row (p:=359) (ps:=ps71) (q:=1908) (v:=222)
    (by decide) (by decide) r71 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r73 : phi ps73 685062 = 61776 :=
  next_row (p:=367) (ps:=ps72) (q:=1866) (v:=213)
    (by decide) (by decide) r72 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r74 : phi ps74 685062 = 61566 :=
  next_row (p:=373) (ps:=ps73) (q:=1836) (v:=210)
    (by decide) (by decide) r73 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r75 : phi ps75 685062 = 61360 :=
  next_row (p:=379) (ps:=ps74) (q:=1807) (v:=206)
    (by decide) (by decide) r74 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r76 : phi ps76 685062 = 61157 :=
  next_row (p:=383) (ps:=ps75) (q:=1788) (v:=203)
    (by decide) (by decide) r75 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r77 : phi ps77 685062 = 60958 :=
  next_row (p:=389) (ps:=ps76) (q:=1761) (v:=199)
    (by decide) (by decide) r76 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r78 : phi ps78 685062 = 60765 :=
  next_row (p:=397) (ps:=ps77) (q:=1725) (v:=193)
    (by decide) (by decide) r77 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r79 : phi ps79 685062 = 60576 :=
  next_row (p:=401) (ps:=ps78) (q:=1708) (v:=189)
    (by decide) (by decide) r78 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 685062 = 60391 :=
  next_row (p:=409) (ps:=ps79) (q:=1674) (v:=185)
    (by decide) (by decide) r79 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r81 : phi ps81 685062 = 60212 :=
  next_row (p:=419) (ps:=ps80) (q:=1634) (v:=179)
    (by decide) (by decide) r80 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r82 : phi ps82 685062 = 60034 :=
  next_row (p:=421) (ps:=ps81) (q:=1627) (v:=178)
    (by decide) (by decide) r81 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r83 : phi ps83 685062 = 59865 :=
  next_row (p:=431) (ps:=ps82) (q:=1589) (v:=169)
    (by decide) (by decide) r82 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r84 : phi ps84 685062 = 59698 :=
  next_row (p:=433) (ps:=ps83) (q:=1582) (v:=167)
    (by decide) (by decide) r83 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r85 : phi ps85 685062 = 59535 :=
  next_row (p:=439) (ps:=ps84) (q:=1560) (v:=163)
    (by decide) (by decide) r84 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r86 : phi ps86 685062 = 59376 :=
  next_row (p:=443) (ps:=ps85) (q:=1546) (v:=159)
    (by decide) (by decide) r85 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r87 : phi ps87 685062 = 59220 :=
  next_row (p:=449) (ps:=ps86) (q:=1525) (v:=156)
    (by decide) (by decide) r86 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 685062 = 59067 :=
  next_row (p:=457) (ps:=ps87) (q:=1499) (v:=153)
    (by decide) (by decide) r87 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r89 : phi ps89 685062 = 58919 :=
  next_row (p:=461) (ps:=ps88) (q:=1486) (v:=148)
    (by decide) (by decide) r88 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r90 : phi ps90 685062 = 58774 :=
  next_row (p:=463) (ps:=ps89) (q:=1479) (v:=145)
    (by decide) (by decide) r89 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r91 : phi ps91 685062 = 58631 :=
  next_row (p:=467) (ps:=ps90) (q:=1466) (v:=143)
    (by decide) (by decide) r90 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r92 : phi ps92 685062 = 58495 :=
  next_row (p:=479) (ps:=ps91) (q:=1430) (v:=136)
    (by decide) (by decide) r91 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r93 : phi ps93 685062 = 58364 :=
  next_row (p:=487) (ps:=ps92) (q:=1406) (v:=131)
    (by decide) (by decide) r92 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r94 : phi ps94 685062 = 58235 :=
  next_row (p:=491) (ps:=ps93) (q:=1395) (v:=129)
    (by decide) (by decide) r93 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r95 : phi ps95 685062 = 58109 :=
  next_row (p:=499) (ps:=ps94) (q:=1372) (v:=126)
    (by decide) (by decide) r94 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 685062 = 57985 :=
  next_row (p:=503) (ps:=ps95) (q:=1361) (v:=124)
    (by decide) (by decide) r95 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r97 : phi ps97 685062 = 57863 :=
  next_row (p:=509) (ps:=ps96) (q:=1345) (v:=122)
    (by decide) (by decide) r96 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r98 : phi ps98 685062 = 57745 :=
  next_row (p:=521) (ps:=ps97) (q:=1314) (v:=118)
    (by decide) (by decide) r97 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r99 : phi ps99 685062 = 57628 :=
  next_row (p:=523) (ps:=ps98) (q:=1309) (v:=117)
    (by decide) (by decide) r98 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r100 : phi ps100 685062 = 57521 :=
  next_row (p:=541) (ps:=ps99) (q:=1266) (v:=107)
    (by decide) (by decide) r99 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r101 : phi ps101 685062 = 57416 :=
  next_row (p:=547) (ps:=ps100) (q:=1252) (v:=105)
    (by decide) (by decide) r100 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r102 : phi ps102 685062 = 57315 :=
  next_row (p:=557) (ps:=ps101) (q:=1229) (v:=101)
    (by decide) (by decide) r101 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r103 : phi ps103 685062 = 57218 :=
  next_row (p:=563) (ps:=ps102) (q:=1216) (v:=97)
    (by decide) (by decide) r102 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 685062 = 57123 :=
  next_row (p:=569) (ps:=ps103) (q:=1203) (v:=95)
    (by decide) (by decide) r103 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r105 : phi ps105 685062 = 57030 :=
  next_row (p:=571) (ps:=ps104) (q:=1199) (v:=93)
    (by decide) (by decide) r104 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r106 : phi ps106 685062 = 56939 :=
  next_row (p:=577) (ps:=ps105) (q:=1187) (v:=91)
    (by decide) (by decide) r105 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r107 : phi ps107 685062 = 56852 :=
  next_row (p:=587) (ps:=ps106) (q:=1167) (v:=87)
    (by decide) (by decide) r106 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r108 : phi ps108 685062 = 56767 :=
  next_row (p:=593) (ps:=ps107) (q:=1155) (v:=85)
    (by decide) (by decide) r107 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r109 : phi ps109 685062 = 56685 :=
  next_row (p:=599) (ps:=ps108) (q:=1143) (v:=82)
    (by decide) (by decide) r108 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r110 : phi ps110 685062 = 56604 :=
  next_row (p:=601) (ps:=ps109) (q:=1139) (v:=81)
    (by decide) (by decide) r109 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r111 : phi ps111 685062 = 56525 :=
  next_row (p:=607) (ps:=ps110) (q:=1128) (v:=79)
    (by decide) (by decide) r110 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 685062 = 56448 :=
  next_row (p:=613) (ps:=ps111) (q:=1117) (v:=77)
    (by decide) (by decide) r111 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r113 : phi ps113 685062 = 56373 :=
  next_row (p:=617) (ps:=ps112) (q:=1110) (v:=75)
    (by decide) (by decide) r112 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r114 : phi ps114 685062 = 56300 :=
  next_row (p:=619) (ps:=ps113) (q:=1106) (v:=73)
    (by decide) (by decide) r113 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r115 : phi ps115 685062 = 56233 :=
  next_row (p:=631) (ps:=ps114) (q:=1085) (v:=67)
    (by decide) (by decide) r114 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r116 : phi ps116 685062 = 56168 :=
  next_row (p:=641) (ps:=ps115) (q:=1068) (v:=65)
    (by decide) (by decide) r115 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r117 : phi ps117 685062 = 56104 :=
  next_row (p:=643) (ps:=ps116) (q:=1065) (v:=64)
    (by decide) (by decide) r116 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r118 : phi ps118 685062 = 56043 :=
  next_row (p:=647) (ps:=ps117) (q:=1058) (v:=61)
    (by decide) (by decide) r117 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r119 : phi ps119 685062 = 55984 :=
  next_row (p:=653) (ps:=ps118) (q:=1049) (v:=59)
    (by decide) (by decide) r118 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 685062 = 55927 :=
  next_row (p:=659) (ps:=ps119) (q:=1039) (v:=57)
    (by decide) (by decide) r119 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r121 : phi ps121 685062 = 55872 :=
  next_row (p:=661) (ps:=ps120) (q:=1036) (v:=55)
    (by decide) (by decide) r120 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r122 : phi ps122 685062 = 55822 :=
  next_row (p:=673) (ps:=ps121) (q:=1017) (v:=50)
    (by decide) (by decide) r121 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r123 : phi ps123 685062 = 55774 :=
  next_row (p:=677) (ps:=ps122) (q:=1011) (v:=48)
    (by decide) (by decide) r122 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r124 : phi ps124 685062 = 55728 :=
  next_row (p:=683) (ps:=ps123) (q:=1003) (v:=46)
    (by decide) (by decide) r123 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r125 : phi ps125 685062 = 55684 :=
  next_row (p:=691) (ps:=ps124) (q:=991) (v:=44)
    (by decide) (by decide) r124 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r126 : phi ps126 685062 = 55643 :=
  next_row (p:=701) (ps:=ps125) (q:=977) (v:=41)
    (by decide) (by decide) r125 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r127 : phi ps127 685062 = 55606 :=
  next_row (p:=709) (ps:=ps126) (q:=966) (v:=37)
    (by decide) (by decide) r126 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 685062 = 55571 :=
  next_row (p:=719) (ps:=ps127) (q:=952) (v:=35)
    (by decide) (by decide) r127 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r129 : phi ps129 685062 = 55538 :=
  next_row (p:=727) (ps:=ps128) (q:=942) (v:=33)
    (by decide) (by decide) r128 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r130 : phi ps130 685062 = 55508 :=
  next_row (p:=733) (ps:=ps129) (q:=934) (v:=30)
    (by decide) (by decide) r129 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r131 : phi ps131 685062 = 55480 :=
  next_row (p:=739) (ps:=ps130) (q:=927) (v:=28)
    (by decide) (by decide) r130 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r132 : phi ps132 685062 = 55453 :=
  next_row (p:=743) (ps:=ps131) (q:=922) (v:=27)
    (by decide) (by decide) r131 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r133 : phi ps133 685062 = 55428 :=
  next_row (p:=751) (ps:=ps132) (q:=912) (v:=25)
    (by decide) (by decide) r132 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r134 : phi ps134 685062 = 55406 :=
  next_row (p:=757) (ps:=ps133) (q:=904) (v:=22)
    (by decide) (by decide) r133 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r135 : phi ps135 685062 = 55385 :=
  next_row (p:=761) (ps:=ps134) (q:=900) (v:=21)
    (by decide) (by decide) r134 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 685062 = 55365 :=
  next_row (p:=769) (ps:=ps135) (q:=890) (v:=20)
    (by decide) (by decide) r135 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r137 : phi ps137 685062 = 55347 :=
  next_row (p:=773) (ps:=ps136) (q:=886) (v:=18)
    (by decide) (by decide) r136 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r138 : phi ps138 685062 = 55333 :=
  next_row (p:=787) (ps:=ps137) (q:=870) (v:=14)
    (by decide) (by decide) r137 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r139 : phi ps139 685062 = 55321 :=
  next_row (p:=797) (ps:=ps138) (q:=859) (v:=12)
    (by decide) (by decide) r138 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r140 : phi ps140 685062 = 55313 :=
  next_row (p:=809) (ps:=ps139) (q:=846) (v:=8)
    (by decide) (by decide) r139 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r141 : phi ps141 685062 = 55306 :=
  next_row (p:=811) (ps:=ps140) (q:=844) (v:=7)
    (by decide) (by decide) r140 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r142 : phi ps142 685062 = 55301 :=
  next_row (p:=821) (ps:=ps141) (q:=834) (v:=5)
    (by decide) (by decide) r141 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r143 : phi ps143 685062 = 55297 :=
  next_row (p:=823) (ps:=ps142) (q:=832) (v:=4)
    (by decide) (by decide) r142 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 685062 = 55295 :=
  next_row (p:=827) (ps:=ps143) (q:=828) (v:=2)
    (by decide) (by decide) r143 (by decide +kernel) (by decide)

set_option maxRecDepth 20000 in
theorem rank : Nat.primeCounting 685062 = 55438 :=
  of_rows (t:=685062) (c:=55438) (a:=55295) (p:=827) (ps:=ps144) (b:=144) (by decide) (by decide) (by decide)
    list827 (by decide) r144 (by decide)
end A247824Rank685062
