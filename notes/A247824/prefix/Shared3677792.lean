import QuickLists

/-! Exact inclusive prime count at 3677792. Each row removes multiples of one more prime. -/
namespace A247824Rank3677792
open A247824Legendre A247824PrimeLists
private theorem r0 : phi ps0 3677792 = 3677792 := rfl

set_option maxRecDepth 8000 in
private theorem r1 : phi ps1 3677792 = 1838896 :=
  next_row (p:=2) (ps:=ps0) (q:=1838896) (v:=1838896)
    (by decide) (by decide) r0 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r2 : phi ps2 3677792 = 1225931 :=
  next_row (p:=3) (ps:=ps1) (q:=1225930) (v:=612965)
    (by decide) (by decide) r1 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r3 : phi ps3 3677792 = 980745 :=
  next_row (p:=5) (ps:=ps2) (q:=735558) (v:=245186)
    (by decide) (by decide) r2 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r4 : phi ps4 3677792 = 840639 :=
  next_row (p:=7) (ps:=ps3) (q:=525398) (v:=140106)
    (by decide) (by decide) r3 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r5 : phi ps5 3677792 = 764217 :=
  next_row (p:=11) (ps:=ps4) (q:=334344) (v:=76422)
    (by decide) (by decide) r4 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r6 : phi ps6 3677792 = 705430 :=
  next_row (p:=13) (ps:=ps5) (q:=282907) (v:=58787)
    (by decide) (by decide) r5 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r7 : phi ps7 3677792 = 663934 :=
  next_row (p:=17) (ps:=ps6) (q:=216340) (v:=41496)
    (by decide) (by decide) r6 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r8 : phi ps8 3677792 = 628991 :=
  next_row (p:=19) (ps:=ps7) (q:=193568) (v:=34943)
    (by decide) (by decide) r7 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r9 : phi ps9 3677792 = 601643 :=
  next_row (p:=23) (ps:=ps8) (q:=159904) (v:=27348)
    (by decide) (by decide) r8 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r10 : phi ps10 3677792 = 580893 :=
  next_row (p:=29) (ps:=ps9) (q:=126820) (v:=20750)
    (by decide) (by decide) r9 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r11 : phi ps11 3677792 = 562145 :=
  next_row (p:=31) (ps:=ps10) (q:=118638) (v:=18748)
    (by decide) (by decide) r10 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r12 : phi ps12 3677792 = 546931 :=
  next_row (p:=37) (ps:=ps11) (q:=99399) (v:=15214)
    (by decide) (by decide) r11 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r13 : phi ps13 3677792 = 533568 :=
  next_row (p:=41) (ps:=ps12) (q:=89702) (v:=13363)
    (by decide) (by decide) r12 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r14 : phi ps14 3677792 = 521139 :=
  next_row (p:=43) (ps:=ps13) (q:=85530) (v:=12429)
    (by decide) (by decide) r13 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r15 : phi ps15 3677792 = 510031 :=
  next_row (p:=47) (ps:=ps14) (q:=78250) (v:=11108)
    (by decide) (by decide) r14 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r16 : phi ps16 3677792 = 500407 :=
  next_row (p:=53) (ps:=ps15) (q:=69392) (v:=9624)
    (by decide) (by decide) r15 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r17 : phi ps17 3677792 = 491947 :=
  next_row (p:=59) (ps:=ps16) (q:=62335) (v:=8460)
    (by decide) (by decide) r16 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r18 : phi ps18 3677792 = 483921 :=
  next_row (p:=61) (ps:=ps17) (q:=60291) (v:=8026)
    (by decide) (by decide) r17 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r19 : phi ps19 3677792 = 476763 :=
  next_row (p:=67) (ps:=ps18) (q:=54892) (v:=7158)
    (by decide) (by decide) r18 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r20 : phi ps20 3677792 = 470135 :=
  next_row (p:=71) (ps:=ps19) (q:=51799) (v:=6628)
    (by decide) (by decide) r19 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r21 : phi ps21 3677792 = 463798 :=
  next_row (p:=73) (ps:=ps20) (q:=50380) (v:=6337)
    (by decide) (by decide) r20 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r22 : phi ps22 3677792 = 458049 :=
  next_row (p:=79) (ps:=ps21) (q:=46554) (v:=5749)
    (by decide) (by decide) r21 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r23 : phi ps23 3677792 = 452658 :=
  next_row (p:=83) (ps:=ps22) (q:=44310) (v:=5391)
    (by decide) (by decide) r22 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r24 : phi ps24 3677792 = 447713 :=
  next_row (p:=89) (ps:=ps23) (q:=41323) (v:=4945)
    (by decide) (by decide) r23 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r25 : phi ps25 3677792 = 443238 :=
  next_row (p:=97) (ps:=ps24) (q:=37915) (v:=4475)
    (by decide) (by decide) r24 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r26 : phi ps26 3677792 = 438998 :=
  next_row (p:=101) (ps:=ps25) (q:=36413) (v:=4240)
    (by decide) (by decide) r25 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r27 : phi ps27 3677792 = 434888 :=
  next_row (p:=103) (ps:=ps26) (q:=35706) (v:=4110)
    (by decide) (by decide) r26 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r28 : phi ps28 3677792 = 430971 :=
  next_row (p:=107) (ps:=ps27) (q:=34371) (v:=3917)
    (by decide) (by decide) r27 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r29 : phi ps29 3677792 = 427164 :=
  next_row (p:=109) (ps:=ps28) (q:=33741) (v:=3807)
    (by decide) (by decide) r28 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r30 : phi ps30 3677792 = 423530 :=
  next_row (p:=113) (ps:=ps29) (q:=32546) (v:=3634)
    (by decide) (by decide) r29 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r31 : phi ps31 3677792 = 420316 :=
  next_row (p:=127) (ps:=ps30) (q:=28958) (v:=3214)
    (by decide) (by decide) r30 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r32 : phi ps32 3677792 = 417219 :=
  next_row (p:=131) (ps:=ps31) (q:=28074) (v:=3097)
    (by decide) (by decide) r31 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r33 : phi ps33 3677792 = 414267 :=
  next_row (p:=137) (ps:=ps32) (q:=26845) (v:=2952)
    (by decide) (by decide) r32 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r34 : phi ps34 3677792 = 411370 :=
  next_row (p:=139) (ps:=ps33) (q:=26458) (v:=2897)
    (by decide) (by decide) r33 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r35 : phi ps35 3677792 = 408662 :=
  next_row (p:=149) (ps:=ps34) (q:=24683) (v:=2708)
    (by decide) (by decide) r34 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r36 : phi ps36 3677792 = 405991 :=
  next_row (p:=151) (ps:=ps35) (q:=24356) (v:=2671)
    (by decide) (by decide) r35 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r37 : phi ps37 3677792 = 403418 :=
  next_row (p:=157) (ps:=ps36) (q:=23425) (v:=2573)
    (by decide) (by decide) r36 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r38 : phi ps38 3677792 = 400933 :=
  next_row (p:=163) (ps:=ps37) (q:=22563) (v:=2485)
    (by decide) (by decide) r37 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r39 : phi ps39 3677792 = 398504 :=
  next_row (p:=167) (ps:=ps38) (q:=22022) (v:=2429)
    (by decide) (by decide) r38 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r40 : phi ps40 3677792 = 396154 :=
  next_row (p:=173) (ps:=ps39) (q:=21258) (v:=2350)
    (by decide) (by decide) r39 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r41 : phi ps41 3677792 = 393875 :=
  next_row (p:=179) (ps:=ps40) (q:=20546) (v:=2279)
    (by decide) (by decide) r40 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r42 : phi ps42 3677792 = 391622 :=
  next_row (p:=181) (ps:=ps41) (q:=20319) (v:=2253)
    (by decide) (by decide) r41 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r43 : phi ps43 3677792 = 389480 :=
  next_row (p:=191) (ps:=ps42) (q:=19255) (v:=2142)
    (by decide) (by decide) r42 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r44 : phi ps44 3677792 = 387358 :=
  next_row (p:=193) (ps:=ps43) (q:=19055) (v:=2122)
    (by decide) (by decide) r43 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r45 : phi ps45 3677792 = 385270 :=
  next_row (p:=197) (ps:=ps44) (q:=18668) (v:=2088)
    (by decide) (by decide) r44 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r46 : phi ps46 3677792 = 383197 :=
  next_row (p:=199) (ps:=ps45) (q:=18481) (v:=2073)
    (by decide) (by decide) r45 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r47 : phi ps47 3677792 = 381238 :=
  next_row (p:=211) (ps:=ps46) (q:=17430) (v:=1959)
    (by decide) (by decide) r46 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r48 : phi ps48 3677792 = 379373 :=
  next_row (p:=223) (ps:=ps47) (q:=16492) (v:=1865)
    (by decide) (by decide) r47 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r49 : phi ps49 3677792 = 377537 :=
  next_row (p:=227) (ps:=ps48) (q:=16201) (v:=1836)
    (by decide) (by decide) r48 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r50 : phi ps50 3677792 = 375719 :=
  next_row (p:=229) (ps:=ps49) (q:=16060) (v:=1818)
    (by decide) (by decide) r49 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r51 : phi ps51 3677792 = 373928 :=
  next_row (p:=233) (ps:=ps50) (q:=15784) (v:=1791)
    (by decide) (by decide) r50 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r52 : phi ps52 3677792 = 372180 :=
  next_row (p:=239) (ps:=ps51) (q:=15388) (v:=1748)
    (by decide) (by decide) r51 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r53 : phi ps53 3677792 = 370451 :=
  next_row (p:=241) (ps:=ps52) (q:=15260) (v:=1729)
    (by decide) (by decide) r52 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r54 : phi ps54 3677792 = 368788 :=
  next_row (p:=251) (ps:=ps53) (q:=14652) (v:=1663)
    (by decide) (by decide) r53 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r55 : phi ps55 3677792 = 367163 :=
  next_row (p:=257) (ps:=ps54) (q:=14310) (v:=1625)
    (by decide) (by decide) r54 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r56 : phi ps56 3677792 = 365567 :=
  next_row (p:=263) (ps:=ps55) (q:=13984) (v:=1596)
    (by decide) (by decide) r55 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r57 : phi ps57 3677792 = 364008 :=
  next_row (p:=269) (ps:=ps56) (q:=13672) (v:=1559)
    (by decide) (by decide) r56 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r58 : phi ps58 3677792 = 362459 :=
  next_row (p:=271) (ps:=ps57) (q:=13571) (v:=1549)
    (by decide) (by decide) r57 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r59 : phi ps59 3677792 = 360939 :=
  next_row (p:=277) (ps:=ps58) (q:=13277) (v:=1520)
    (by decide) (by decide) r58 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r60 : phi ps60 3677792 = 359441 :=
  next_row (p:=281) (ps:=ps59) (q:=13088) (v:=1498)
    (by decide) (by decide) r59 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r61 : phi ps61 3677792 = 357953 :=
  next_row (p:=283) (ps:=ps60) (q:=12995) (v:=1488)
    (by decide) (by decide) r60 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r62 : phi ps62 3677792 = 356514 :=
  next_row (p:=293) (ps:=ps61) (q:=12552) (v:=1439)
    (by decide) (by decide) r61 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r63 : phi ps63 3677792 = 355139 :=
  next_row (p:=307) (ps:=ps62) (q:=11979) (v:=1375)
    (by decide) (by decide) r62 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r64 : phi ps64 3677792 = 353784 :=
  next_row (p:=311) (ps:=ps63) (q:=11825) (v:=1355)
    (by decide) (by decide) r63 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r65 : phi ps65 3677792 = 352438 :=
  next_row (p:=313) (ps:=ps64) (q:=11750) (v:=1346)
    (by decide) (by decide) r64 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r66 : phi ps66 3677792 = 351106 :=
  next_row (p:=317) (ps:=ps65) (q:=11601) (v:=1332)
    (by decide) (by decide) r65 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r67 : phi ps67 3677792 = 349826 :=
  next_row (p:=331) (ps:=ps66) (q:=11111) (v:=1280)
    (by decide) (by decide) r66 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r68 : phi ps68 3677792 = 348565 :=
  next_row (p:=337) (ps:=ps67) (q:=10913) (v:=1261)
    (by decide) (by decide) r67 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r69 : phi ps69 3677792 = 347340 :=
  next_row (p:=347) (ps:=ps68) (q:=10598) (v:=1225)
    (by decide) (by decide) r68 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r70 : phi ps70 3677792 = 346120 :=
  next_row (p:=349) (ps:=ps69) (q:=10538) (v:=1220)
    (by decide) (by decide) r69 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r71 : phi ps71 3677792 = 344915 :=
  next_row (p:=353) (ps:=ps70) (q:=10418) (v:=1205)
    (by decide) (by decide) r70 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r72 : phi ps72 3677792 = 343730 :=
  next_row (p:=359) (ps:=ps71) (q:=10244) (v:=1185)
    (by decide) (by decide) r71 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r73 : phi ps73 3677792 = 342570 :=
  next_row (p:=367) (ps:=ps72) (q:=10021) (v:=1160)
    (by decide) (by decide) r72 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r74 : phi ps74 3677792 = 341425 :=
  next_row (p:=373) (ps:=ps73) (q:=9860) (v:=1145)
    (by decide) (by decide) r73 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r75 : phi ps75 3677792 = 340301 :=
  next_row (p:=379) (ps:=ps74) (q:=9703) (v:=1124)
    (by decide) (by decide) r74 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r76 : phi ps76 3677792 = 339190 :=
  next_row (p:=383) (ps:=ps75) (q:=9602) (v:=1111)
    (by decide) (by decide) r75 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r77 : phi ps77 3677792 = 338095 :=
  next_row (p:=389) (ps:=ps76) (q:=9454) (v:=1095)
    (by decide) (by decide) r76 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r78 : phi ps78 3677792 = 337024 :=
  next_row (p:=397) (ps:=ps77) (q:=9263) (v:=1071)
    (by decide) (by decide) r77 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r79 : phi ps79 3677792 = 335965 :=
  next_row (p:=401) (ps:=ps78) (q:=9171) (v:=1059)
    (by decide) (by decide) r78 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r80 : phi ps80 3677792 = 334927 :=
  next_row (p:=409) (ps:=ps79) (q:=8992) (v:=1038)
    (by decide) (by decide) r79 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r81 : phi ps81 3677792 = 333913 :=
  next_row (p:=419) (ps:=ps80) (q:=8777) (v:=1014)
    (by decide) (by decide) r80 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r82 : phi ps82 3677792 = 332905 :=
  next_row (p:=421) (ps:=ps81) (q:=8735) (v:=1008)
    (by decide) (by decide) r81 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r83 : phi ps83 3677792 = 331923 :=
  next_row (p:=431) (ps:=ps82) (q:=8533) (v:=982)
    (by decide) (by decide) r82 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r84 : phi ps84 3677792 = 330946 :=
  next_row (p:=433) (ps:=ps83) (q:=8493) (v:=977)
    (by decide) (by decide) r83 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r85 : phi ps85 3677792 = 329980 :=
  next_row (p:=439) (ps:=ps84) (q:=8377) (v:=966)
    (by decide) (by decide) r84 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r86 : phi ps86 3677792 = 329022 :=
  next_row (p:=443) (ps:=ps85) (q:=8302) (v:=958)
    (by decide) (by decide) r85 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r87 : phi ps87 3677792 = 328079 :=
  next_row (p:=449) (ps:=ps86) (q:=8191) (v:=943)
    (by decide) (by decide) r86 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r88 : phi ps88 3677792 = 327154 :=
  next_row (p:=457) (ps:=ps87) (q:=8047) (v:=925)
    (by decide) (by decide) r87 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r89 : phi ps89 3677792 = 326235 :=
  next_row (p:=461) (ps:=ps88) (q:=7977) (v:=919)
    (by decide) (by decide) r88 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r90 : phi ps90 3677792 = 325320 :=
  next_row (p:=463) (ps:=ps89) (q:=7943) (v:=915)
    (by decide) (by decide) r89 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r91 : phi ps91 3677792 = 324415 :=
  next_row (p:=467) (ps:=ps90) (q:=7875) (v:=905)
    (by decide) (by decide) r90 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r92 : phi ps92 3677792 = 323532 :=
  next_row (p:=479) (ps:=ps91) (q:=7678) (v:=883)
    (by decide) (by decide) r91 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r93 : phi ps93 3677792 = 322665 :=
  next_row (p:=487) (ps:=ps92) (q:=7551) (v:=867)
    (by decide) (by decide) r92 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r94 : phi ps94 3677792 = 321808 :=
  next_row (p:=491) (ps:=ps93) (q:=7490) (v:=857)
    (by decide) (by decide) r93 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r95 : phi ps95 3677792 = 320963 :=
  next_row (p:=499) (ps:=ps94) (q:=7370) (v:=845)
    (by decide) (by decide) r94 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r96 : phi ps96 3677792 = 320125 :=
  next_row (p:=503) (ps:=ps95) (q:=7311) (v:=838)
    (by decide) (by decide) r95 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r97 : phi ps97 3677792 = 319297 :=
  next_row (p:=509) (ps:=ps96) (q:=7225) (v:=828)
    (by decide) (by decide) r96 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r98 : phi ps98 3677792 = 318486 :=
  next_row (p:=521) (ps:=ps97) (q:=7059) (v:=811)
    (by decide) (by decide) r97 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r99 : phi ps99 3677792 = 317679 :=
  next_row (p:=523) (ps:=ps98) (q:=7032) (v:=807)
    (by decide) (by decide) r98 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r100 : phi ps100 3677792 = 316902 :=
  next_row (p:=541) (ps:=ps99) (q:=6798) (v:=777)
    (by decide) (by decide) r99 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r101 : phi ps101 3677792 = 316134 :=
  next_row (p:=547) (ps:=ps100) (q:=6723) (v:=768)
    (by decide) (by decide) r100 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r102 : phi ps102 3677792 = 315381 :=
  next_row (p:=557) (ps:=ps101) (q:=6602) (v:=753)
    (by decide) (by decide) r101 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r103 : phi ps103 3677792 = 314638 :=
  next_row (p:=563) (ps:=ps102) (q:=6532) (v:=743)
    (by decide) (by decide) r102 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r104 : phi ps104 3677792 = 313902 :=
  next_row (p:=569) (ps:=ps103) (q:=6463) (v:=736)
    (by decide) (by decide) r103 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r105 : phi ps105 3677792 = 313169 :=
  next_row (p:=571) (ps:=ps104) (q:=6440) (v:=733)
    (by decide) (by decide) r104 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r106 : phi ps106 3677792 = 312442 :=
  next_row (p:=577) (ps:=ps105) (q:=6373) (v:=727)
    (by decide) (by decide) r105 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r107 : phi ps107 3677792 = 311733 :=
  next_row (p:=587) (ps:=ps106) (q:=6265) (v:=709)
    (by decide) (by decide) r106 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r108 : phi ps108 3677792 = 311033 :=
  next_row (p:=593) (ps:=ps107) (q:=6202) (v:=700)
    (by decide) (by decide) r107 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r109 : phi ps109 3677792 = 310340 :=
  next_row (p:=599) (ps:=ps108) (q:=6139) (v:=693)
    (by decide) (by decide) r108 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r110 : phi ps110 3677792 = 309651 :=
  next_row (p:=601) (ps:=ps109) (q:=6119) (v:=689)
    (by decide) (by decide) r109 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r111 : phi ps111 3677792 = 308970 :=
  next_row (p:=607) (ps:=ps110) (q:=6058) (v:=681)
    (by decide) (by decide) r110 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r112 : phi ps112 3677792 = 308297 :=
  next_row (p:=613) (ps:=ps111) (q:=5999) (v:=673)
    (by decide) (by decide) r111 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r113 : phi ps113 3677792 = 307627 :=
  next_row (p:=617) (ps:=ps112) (q:=5960) (v:=670)
    (by decide) (by decide) r112 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r114 : phi ps114 3677792 = 306959 :=
  next_row (p:=619) (ps:=ps113) (q:=5941) (v:=668)
    (by decide) (by decide) r113 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r115 : phi ps115 3677792 = 306307 :=
  next_row (p:=631) (ps:=ps114) (q:=5828) (v:=652)
    (by decide) (by decide) r114 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r116 : phi ps116 3677792 = 305667 :=
  next_row (p:=641) (ps:=ps115) (q:=5737) (v:=640)
    (by decide) (by decide) r115 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r117 : phi ps117 3677792 = 305029 :=
  next_row (p:=643) (ps:=ps116) (q:=5719) (v:=638)
    (by decide) (by decide) r116 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r118 : phi ps118 3677792 = 304397 :=
  next_row (p:=647) (ps:=ps117) (q:=5684) (v:=632)
    (by decide) (by decide) r117 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r119 : phi ps119 3677792 = 303775 :=
  next_row (p:=653) (ps:=ps118) (q:=5632) (v:=622)
    (by decide) (by decide) r118 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r120 : phi ps120 3677792 = 303157 :=
  next_row (p:=659) (ps:=ps119) (q:=5580) (v:=618)
    (by decide) (by decide) r119 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r121 : phi ps121 3677792 = 302542 :=
  next_row (p:=661) (ps:=ps120) (q:=5563) (v:=615)
    (by decide) (by decide) r120 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r122 : phi ps122 3677792 = 301941 :=
  next_row (p:=673) (ps:=ps121) (q:=5464) (v:=601)
    (by decide) (by decide) r121 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r123 : phi ps123 3677792 = 301345 :=
  next_row (p:=677) (ps:=ps122) (q:=5432) (v:=596)
    (by decide) (by decide) r122 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r124 : phi ps124 3677792 = 300758 :=
  next_row (p:=683) (ps:=ps123) (q:=5384) (v:=587)
    (by decide) (by decide) r123 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r125 : phi ps125 3677792 = 300177 :=
  next_row (p:=691) (ps:=ps124) (q:=5322) (v:=581)
    (by decide) (by decide) r124 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r126 : phi ps126 3677792 = 299604 :=
  next_row (p:=701) (ps:=ps125) (q:=5246) (v:=573)
    (by decide) (by decide) r125 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r127 : phi ps127 3677792 = 299039 :=
  next_row (p:=709) (ps:=ps126) (q:=5187) (v:=565)
    (by decide) (by decide) r126 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r128 : phi ps128 3677792 = 298481 :=
  next_row (p:=719) (ps:=ps127) (q:=5115) (v:=558)
    (by decide) (by decide) r127 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r129 : phi ps129 3677792 = 297932 :=
  next_row (p:=727) (ps:=ps128) (q:=5058) (v:=549)
    (by decide) (by decide) r128 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r130 : phi ps130 3677792 = 297388 :=
  next_row (p:=733) (ps:=ps129) (q:=5017) (v:=544)
    (by decide) (by decide) r129 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r131 : phi ps131 3677792 = 296851 :=
  next_row (p:=739) (ps:=ps130) (q:=4976) (v:=537)
    (by decide) (by decide) r130 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r132 : phi ps132 3677792 = 296320 :=
  next_row (p:=743) (ps:=ps131) (q:=4949) (v:=531)
    (by decide) (by decide) r131 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r133 : phi ps133 3677792 = 295797 :=
  next_row (p:=751) (ps:=ps132) (q:=4897) (v:=523)
    (by decide) (by decide) r132 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r134 : phi ps134 3677792 = 295279 :=
  next_row (p:=757) (ps:=ps133) (q:=4858) (v:=518)
    (by decide) (by decide) r133 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r135 : phi ps135 3677792 = 294762 :=
  next_row (p:=761) (ps:=ps134) (q:=4832) (v:=517)
    (by decide) (by decide) r134 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r136 : phi ps136 3677792 = 294255 :=
  next_row (p:=769) (ps:=ps135) (q:=4782) (v:=507)
    (by decide) (by decide) r135 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r137 : phi ps137 3677792 = 293750 :=
  next_row (p:=773) (ps:=ps136) (q:=4757) (v:=505)
    (by decide) (by decide) r136 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r138 : phi ps138 3677792 = 293254 :=
  next_row (p:=787) (ps:=ps137) (q:=4673) (v:=496)
    (by decide) (by decide) r137 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r139 : phi ps139 3677792 = 292768 :=
  next_row (p:=797) (ps:=ps138) (q:=4614) (v:=486)
    (by decide) (by decide) r138 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r140 : phi ps140 3677792 = 292291 :=
  next_row (p:=809) (ps:=ps139) (q:=4546) (v:=477)
    (by decide) (by decide) r139 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r141 : phi ps141 3677792 = 291815 :=
  next_row (p:=811) (ps:=ps140) (q:=4534) (v:=476)
    (by decide) (by decide) r140 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r142 : phi ps142 3677792 = 291348 :=
  next_row (p:=821) (ps:=ps141) (q:=4479) (v:=467)
    (by decide) (by decide) r141 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r143 : phi ps143 3677792 = 290882 :=
  next_row (p:=823) (ps:=ps142) (q:=4468) (v:=466)
    (by decide) (by decide) r142 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r144 : phi ps144 3677792 = 290420 :=
  next_row (p:=827) (ps:=ps143) (q:=4447) (v:=462)
    (by decide) (by decide) r143 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r145 : phi ps145 3677792 = 289961 :=
  next_row (p:=829) (ps:=ps144) (q:=4436) (v:=459)
    (by decide) (by decide) r144 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r146 : phi ps146 3677792 = 289508 :=
  next_row (p:=839) (ps:=ps145) (q:=4383) (v:=453)
    (by decide) (by decide) r145 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r147 : phi ps147 3677792 = 289063 :=
  next_row (p:=853) (ps:=ps146) (q:=4311) (v:=445)
    (by decide) (by decide) r146 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r148 : phi ps148 3677792 = 288620 :=
  next_row (p:=857) (ps:=ps147) (q:=4291) (v:=443)
    (by decide) (by decide) r147 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r149 : phi ps149 3677792 = 288180 :=
  next_row (p:=859) (ps:=ps148) (q:=4281) (v:=440)
    (by decide) (by decide) r148 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r150 : phi ps150 3677792 = 287743 :=
  next_row (p:=863) (ps:=ps149) (q:=4261) (v:=437)
    (by decide) (by decide) r149 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r151 : phi ps151 3677792 = 287318 :=
  next_row (p:=877) (ps:=ps150) (q:=4193) (v:=425)
    (by decide) (by decide) r150 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r152 : phi ps152 3677792 = 286895 :=
  next_row (p:=881) (ps:=ps151) (q:=4174) (v:=423)
    (by decide) (by decide) r151 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r153 : phi ps153 3677792 = 286473 :=
  next_row (p:=883) (ps:=ps152) (q:=4165) (v:=422)
    (by decide) (by decide) r152 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r154 : phi ps154 3677792 = 286055 :=
  next_row (p:=887) (ps:=ps153) (q:=4146) (v:=418)
    (by decide) (by decide) r153 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r155 : phi ps155 3677792 = 285649 :=
  next_row (p:=907) (ps:=ps154) (q:=4054) (v:=406)
    (by decide) (by decide) r154 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r156 : phi ps156 3677792 = 285246 :=
  next_row (p:=911) (ps:=ps155) (q:=4037) (v:=403)
    (by decide) (by decide) r155 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r157 : phi ps157 3677792 = 284850 :=
  next_row (p:=919) (ps:=ps156) (q:=4001) (v:=396)
    (by decide) (by decide) r156 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r158 : phi ps158 3677792 = 284458 :=
  next_row (p:=929) (ps:=ps157) (q:=3958) (v:=392)
    (by decide) (by decide) r157 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r159 : phi ps159 3677792 = 284071 :=
  next_row (p:=937) (ps:=ps158) (q:=3925) (v:=387)
    (by decide) (by decide) r158 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r160 : phi ps160 3677792 = 283689 :=
  next_row (p:=941) (ps:=ps159) (q:=3908) (v:=382)
    (by decide) (by decide) r159 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r161 : phi ps161 3677792 = 283310 :=
  next_row (p:=947) (ps:=ps160) (q:=3883) (v:=379)
    (by decide) (by decide) r160 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r162 : phi ps162 3677792 = 282935 :=
  next_row (p:=953) (ps:=ps161) (q:=3859) (v:=375)
    (by decide) (by decide) r161 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r163 : phi ps163 3677792 = 282567 :=
  next_row (p:=967) (ps:=ps162) (q:=3803) (v:=368)
    (by decide) (by decide) r162 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r164 : phi ps164 3677792 = 282203 :=
  next_row (p:=971) (ps:=ps163) (q:=3787) (v:=364)
    (by decide) (by decide) r163 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r165 : phi ps165 3677792 = 281843 :=
  next_row (p:=977) (ps:=ps164) (q:=3764) (v:=360)
    (by decide) (by decide) r164 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r166 : phi ps166 3677792 = 281485 :=
  next_row (p:=983) (ps:=ps165) (q:=3741) (v:=358)
    (by decide) (by decide) r165 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r167 : phi ps167 3677792 = 281132 :=
  next_row (p:=991) (ps:=ps166) (q:=3711) (v:=353)
    (by decide) (by decide) r166 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r168 : phi ps168 3677792 = 280784 :=
  next_row (p:=997) (ps:=ps167) (q:=3688) (v:=348)
    (by decide) (by decide) r167 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r169 : phi ps169 3677792 = 280441 :=
  next_row (p:=1009) (ps:=ps168) (q:=3644) (v:=343)
    (by decide) (by decide) r168 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r170 : phi ps170 3677792 = 280102 :=
  next_row (p:=1013) (ps:=ps169) (q:=3630) (v:=339)
    (by decide) (by decide) r169 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r171 : phi ps171 3677792 = 279767 :=
  next_row (p:=1019) (ps:=ps170) (q:=3609) (v:=335)
    (by decide) (by decide) r170 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r172 : phi ps172 3677792 = 279434 :=
  next_row (p:=1021) (ps:=ps171) (q:=3602) (v:=333)
    (by decide) (by decide) r171 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r173 : phi ps173 3677792 = 279106 :=
  next_row (p:=1031) (ps:=ps172) (q:=3567) (v:=328)
    (by decide) (by decide) r172 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r174 : phi ps174 3677792 = 278779 :=
  next_row (p:=1033) (ps:=ps173) (q:=3560) (v:=327)
    (by decide) (by decide) r173 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r175 : phi ps175 3677792 = 278457 :=
  next_row (p:=1039) (ps:=ps174) (q:=3539) (v:=322)
    (by decide) (by decide) r174 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r176 : phi ps176 3677792 = 278142 :=
  next_row (p:=1049) (ps:=ps175) (q:=3505) (v:=315)
    (by decide) (by decide) r175 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r177 : phi ps177 3677792 = 277828 :=
  next_row (p:=1051) (ps:=ps176) (q:=3499) (v:=314)
    (by decide) (by decide) r176 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r178 : phi ps178 3677792 = 277519 :=
  next_row (p:=1061) (ps:=ps177) (q:=3466) (v:=309)
    (by decide) (by decide) r177 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r179 : phi ps179 3677792 = 277213 :=
  next_row (p:=1063) (ps:=ps178) (q:=3459) (v:=306)
    (by decide) (by decide) r178 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r180 : phi ps180 3677792 = 276910 :=
  next_row (p:=1069) (ps:=ps179) (q:=3440) (v:=303)
    (by decide) (by decide) r179 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r181 : phi ps181 3677792 = 276613 :=
  next_row (p:=1087) (ps:=ps180) (q:=3383) (v:=297)
    (by decide) (by decide) r180 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r182 : phi ps182 3677792 = 276318 :=
  next_row (p:=1091) (ps:=ps181) (q:=3371) (v:=295)
    (by decide) (by decide) r181 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r183 : phi ps183 3677792 = 276025 :=
  next_row (p:=1093) (ps:=ps182) (q:=3364) (v:=293)
    (by decide) (by decide) r182 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r184 : phi ps184 3677792 = 275735 :=
  next_row (p:=1097) (ps:=ps183) (q:=3352) (v:=290)
    (by decide) (by decide) r183 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r185 : phi ps185 3677792 = 275448 :=
  next_row (p:=1103) (ps:=ps184) (q:=3334) (v:=287)
    (by decide) (by decide) r184 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r186 : phi ps186 3677792 = 275166 :=
  next_row (p:=1109) (ps:=ps185) (q:=3316) (v:=282)
    (by decide) (by decide) r185 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r187 : phi ps187 3677792 = 274889 :=
  next_row (p:=1117) (ps:=ps186) (q:=3292) (v:=277)
    (by decide) (by decide) r186 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r188 : phi ps188 3677792 = 274613 :=
  next_row (p:=1123) (ps:=ps187) (q:=3274) (v:=276)
    (by decide) (by decide) r187 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r189 : phi ps189 3677792 = 274340 :=
  next_row (p:=1129) (ps:=ps188) (q:=3257) (v:=273)
    (by decide) (by decide) r188 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r190 : phi ps190 3677792 = 274076 :=
  next_row (p:=1151) (ps:=ps189) (q:=3195) (v:=264)
    (by decide) (by decide) r189 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r191 : phi ps191 3677792 = 273814 :=
  next_row (p:=1153) (ps:=ps190) (q:=3189) (v:=262)
    (by decide) (by decide) r190 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r192 : phi ps192 3677792 = 273558 :=
  next_row (p:=1163) (ps:=ps191) (q:=3162) (v:=256)
    (by decide) (by decide) r191 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r193 : phi ps193 3677792 = 273303 :=
  next_row (p:=1171) (ps:=ps192) (q:=3140) (v:=255)
    (by decide) (by decide) r192 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r194 : phi ps194 3677792 = 273052 :=
  next_row (p:=1181) (ps:=ps193) (q:=3114) (v:=251)
    (by decide) (by decide) r193 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r195 : phi ps195 3677792 = 272803 :=
  next_row (p:=1187) (ps:=ps194) (q:=3098) (v:=249)
    (by decide) (by decide) r194 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r196 : phi ps196 3677792 = 272557 :=
  next_row (p:=1193) (ps:=ps195) (q:=3082) (v:=246)
    (by decide) (by decide) r195 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r197 : phi ps197 3677792 = 272314 :=
  next_row (p:=1201) (ps:=ps196) (q:=3062) (v:=243)
    (by decide) (by decide) r196 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r198 : phi ps198 3677792 = 272076 :=
  next_row (p:=1213) (ps:=ps197) (q:=3031) (v:=238)
    (by decide) (by decide) r197 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r199 : phi ps199 3677792 = 271840 :=
  next_row (p:=1217) (ps:=ps198) (q:=3022) (v:=236)
    (by decide) (by decide) r198 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r200 : phi ps200 3677792 = 271607 :=
  next_row (p:=1223) (ps:=ps199) (q:=3007) (v:=233)
    (by decide) (by decide) r199 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r201 : phi ps201 3677792 = 271377 :=
  next_row (p:=1229) (ps:=ps200) (q:=2992) (v:=230)
    (by decide) (by decide) r200 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r202 : phi ps202 3677792 = 271148 :=
  next_row (p:=1231) (ps:=ps201) (q:=2987) (v:=229)
    (by decide) (by decide) r201 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r203 : phi ps203 3677792 = 270920 :=
  next_row (p:=1237) (ps:=ps202) (q:=2973) (v:=228)
    (by decide) (by decide) r202 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r204 : phi ps204 3677792 = 270698 :=
  next_row (p:=1249) (ps:=ps203) (q:=2944) (v:=222)
    (by decide) (by decide) r203 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r205 : phi ps205 3677792 = 270479 :=
  next_row (p:=1259) (ps:=ps204) (q:=2921) (v:=219)
    (by decide) (by decide) r204 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r206 : phi ps206 3677792 = 270266 :=
  next_row (p:=1277) (ps:=ps205) (q:=2880) (v:=213)
    (by decide) (by decide) r205 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r207 : phi ps207 3677792 = 270055 :=
  next_row (p:=1279) (ps:=ps206) (q:=2875) (v:=211)
    (by decide) (by decide) r206 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r208 : phi ps208 3677792 = 269845 :=
  next_row (p:=1283) (ps:=ps207) (q:=2866) (v:=210)
    (by decide) (by decide) r207 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r209 : phi ps209 3677792 = 269638 :=
  next_row (p:=1289) (ps:=ps208) (q:=2853) (v:=207)
    (by decide) (by decide) r208 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r210 : phi ps210 3677792 = 269433 :=
  next_row (p:=1291) (ps:=ps209) (q:=2848) (v:=205)
    (by decide) (by decide) r209 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r211 : phi ps211 3677792 = 269231 :=
  next_row (p:=1297) (ps:=ps210) (q:=2835) (v:=202)
    (by decide) (by decide) r210 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r212 : phi ps212 3677792 = 269031 :=
  next_row (p:=1301) (ps:=ps211) (q:=2826) (v:=200)
    (by decide) (by decide) r211 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r213 : phi ps213 3677792 = 268832 :=
  next_row (p:=1303) (ps:=ps212) (q:=2822) (v:=199)
    (by decide) (by decide) r212 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r214 : phi ps214 3677792 = 268635 :=
  next_row (p:=1307) (ps:=ps213) (q:=2813) (v:=197)
    (by decide) (by decide) r213 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r215 : phi ps215 3677792 = 268444 :=
  next_row (p:=1319) (ps:=ps214) (q:=2788) (v:=191)
    (by decide) (by decide) r214 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r216 : phi ps216 3677792 = 268254 :=
  next_row (p:=1321) (ps:=ps215) (q:=2784) (v:=190)
    (by decide) (by decide) r215 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r217 : phi ps217 3677792 = 268066 :=
  next_row (p:=1327) (ps:=ps216) (q:=2771) (v:=188)
    (by decide) (by decide) r216 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r218 : phi ps218 3677792 = 267889 :=
  next_row (p:=1361) (ps:=ps217) (q:=2702) (v:=177)
    (by decide) (by decide) r217 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r219 : phi ps219 3677792 = 267715 :=
  next_row (p:=1367) (ps:=ps218) (q:=2690) (v:=174)
    (by decide) (by decide) r218 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r220 : phi ps220 3677792 = 267545 :=
  next_row (p:=1373) (ps:=ps219) (q:=2678) (v:=170)
    (by decide) (by decide) r219 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r221 : phi ps221 3677792 = 267378 :=
  next_row (p:=1381) (ps:=ps220) (q:=2663) (v:=167)
    (by decide) (by decide) r220 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r222 : phi ps222 3677792 = 267217 :=
  next_row (p:=1399) (ps:=ps221) (q:=2628) (v:=161)
    (by decide) (by decide) r221 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r223 : phi ps223 3677792 = 267059 :=
  next_row (p:=1409) (ps:=ps222) (q:=2610) (v:=158)
    (by decide) (by decide) r222 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r224 : phi ps224 3677792 = 266905 :=
  next_row (p:=1423) (ps:=ps223) (q:=2584) (v:=154)
    (by decide) (by decide) r223 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r225 : phi ps225 3677792 = 266753 :=
  next_row (p:=1427) (ps:=ps224) (q:=2577) (v:=152)
    (by decide) (by decide) r224 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r226 : phi ps226 3677792 = 266602 :=
  next_row (p:=1429) (ps:=ps225) (q:=2573) (v:=151)
    (by decide) (by decide) r225 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r227 : phi ps227 3677792 = 266452 :=
  next_row (p:=1433) (ps:=ps226) (q:=2566) (v:=150)
    (by decide) (by decide) r226 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r228 : phi ps228 3677792 = 266304 :=
  next_row (p:=1439) (ps:=ps227) (q:=2555) (v:=148)
    (by decide) (by decide) r227 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r229 : phi ps229 3677792 = 266160 :=
  next_row (p:=1447) (ps:=ps228) (q:=2541) (v:=144)
    (by decide) (by decide) r228 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r230 : phi ps230 3677792 = 266018 :=
  next_row (p:=1451) (ps:=ps229) (q:=2534) (v:=142)
    (by decide) (by decide) r229 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r231 : phi ps231 3677792 = 265877 :=
  next_row (p:=1453) (ps:=ps230) (q:=2531) (v:=141)
    (by decide) (by decide) r230 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r232 : phi ps232 3677792 = 265739 :=
  next_row (p:=1459) (ps:=ps231) (q:=2520) (v:=138)
    (by decide) (by decide) r231 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r233 : phi ps233 3677792 = 265603 :=
  next_row (p:=1471) (ps:=ps232) (q:=2500) (v:=136)
    (by decide) (by decide) r232 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r234 : phi ps234 3677792 = 265468 :=
  next_row (p:=1481) (ps:=ps233) (q:=2483) (v:=135)
    (by decide) (by decide) r233 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r235 : phi ps235 3677792 = 265334 :=
  next_row (p:=1483) (ps:=ps234) (q:=2479) (v:=134)
    (by decide) (by decide) r234 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r236 : phi ps236 3677792 = 265202 :=
  next_row (p:=1487) (ps:=ps235) (q:=2473) (v:=132)
    (by decide) (by decide) r235 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r237 : phi ps237 3677792 = 265072 :=
  next_row (p:=1489) (ps:=ps236) (q:=2469) (v:=130)
    (by decide) (by decide) r236 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r238 : phi ps238 3677792 = 264944 :=
  next_row (p:=1493) (ps:=ps237) (q:=2463) (v:=128)
    (by decide) (by decide) r237 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r239 : phi ps239 3677792 = 264818 :=
  next_row (p:=1499) (ps:=ps238) (q:=2453) (v:=126)
    (by decide) (by decide) r238 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r240 : phi ps240 3677792 = 264696 :=
  next_row (p:=1511) (ps:=ps239) (q:=2434) (v:=122)
    (by decide) (by decide) r239 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r241 : phi ps241 3677792 = 264577 :=
  next_row (p:=1523) (ps:=ps240) (q:=2414) (v:=119)
    (by decide) (by decide) r240 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r242 : phi ps242 3677792 = 264460 :=
  next_row (p:=1531) (ps:=ps241) (q:=2402) (v:=117)
    (by decide) (by decide) r241 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r243 : phi ps243 3677792 = 264347 :=
  next_row (p:=1543) (ps:=ps242) (q:=2383) (v:=113)
    (by decide) (by decide) r242 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r244 : phi ps244 3677792 = 264238 :=
  next_row (p:=1549) (ps:=ps243) (q:=2374) (v:=109)
    (by decide) (by decide) r243 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r245 : phi ps245 3677792 = 264131 :=
  next_row (p:=1553) (ps:=ps244) (q:=2368) (v:=107)
    (by decide) (by decide) r244 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r246 : phi ps246 3677792 = 264025 :=
  next_row (p:=1559) (ps:=ps245) (q:=2359) (v:=106)
    (by decide) (by decide) r245 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r247 : phi ps247 3677792 = 263922 :=
  next_row (p:=1567) (ps:=ps246) (q:=2347) (v:=103)
    (by decide) (by decide) r246 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r248 : phi ps248 3677792 = 263821 :=
  next_row (p:=1571) (ps:=ps247) (q:=2341) (v:=101)
    (by decide) (by decide) r247 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r249 : phi ps249 3677792 = 263724 :=
  next_row (p:=1579) (ps:=ps248) (q:=2329) (v:=97)
    (by decide) (by decide) r248 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r250 : phi ps250 3677792 = 263628 :=
  next_row (p:=1583) (ps:=ps249) (q:=2323) (v:=96)
    (by decide) (by decide) r249 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r251 : phi ps251 3677792 = 263535 :=
  next_row (p:=1597) (ps:=ps250) (q:=2302) (v:=93)
    (by decide) (by decide) r250 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r252 : phi ps252 3677792 = 263443 :=
  next_row (p:=1601) (ps:=ps251) (q:=2297) (v:=92)
    (by decide) (by decide) r251 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r253 : phi ps253 3677792 = 263354 :=
  next_row (p:=1607) (ps:=ps252) (q:=2288) (v:=89)
    (by decide) (by decide) r252 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r254 : phi ps254 3677792 = 263267 :=
  next_row (p:=1609) (ps:=ps253) (q:=2285) (v:=87)
    (by decide) (by decide) r253 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r255 : phi ps255 3677792 = 263182 :=
  next_row (p:=1613) (ps:=ps254) (q:=2280) (v:=85)
    (by decide) (by decide) r254 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r256 : phi ps256 3677792 = 263099 :=
  next_row (p:=1619) (ps:=ps255) (q:=2271) (v:=83)
    (by decide) (by decide) r255 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r257 : phi ps257 3677792 = 263018 :=
  next_row (p:=1621) (ps:=ps256) (q:=2268) (v:=81)
    (by decide) (by decide) r256 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r258 : phi ps258 3677792 = 262939 :=
  next_row (p:=1627) (ps:=ps257) (q:=2260) (v:=79)
    (by decide) (by decide) r257 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r259 : phi ps259 3677792 = 262862 :=
  next_row (p:=1637) (ps:=ps258) (q:=2246) (v:=77)
    (by decide) (by decide) r258 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r260 : phi ps260 3677792 = 262790 :=
  next_row (p:=1657) (ps:=ps259) (q:=2219) (v:=72)
    (by decide) (by decide) r259 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r261 : phi ps261 3677792 = 262720 :=
  next_row (p:=1663) (ps:=ps260) (q:=2211) (v:=70)
    (by decide) (by decide) r260 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r262 : phi ps262 3677792 = 262652 :=
  next_row (p:=1667) (ps:=ps261) (q:=2206) (v:=68)
    (by decide) (by decide) r261 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r263 : phi ps263 3677792 = 262585 :=
  next_row (p:=1669) (ps:=ps262) (q:=2203) (v:=67)
    (by decide) (by decide) r262 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r264 : phi ps264 3677792 = 262521 :=
  next_row (p:=1693) (ps:=ps263) (q:=2172) (v:=64)
    (by decide) (by decide) r263 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r265 : phi ps265 3677792 = 262458 :=
  next_row (p:=1697) (ps:=ps264) (q:=2167) (v:=63)
    (by decide) (by decide) r264 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r266 : phi ps266 3677792 = 262396 :=
  next_row (p:=1699) (ps:=ps265) (q:=2164) (v:=62)
    (by decide) (by decide) r265 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r267 : phi ps267 3677792 = 262337 :=
  next_row (p:=1709) (ps:=ps266) (q:=2152) (v:=59)
    (by decide) (by decide) r266 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r268 : phi ps268 3677792 = 262281 :=
  next_row (p:=1721) (ps:=ps267) (q:=2137) (v:=56)
    (by decide) (by decide) r267 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r269 : phi ps269 3677792 = 262227 :=
  next_row (p:=1723) (ps:=ps268) (q:=2134) (v:=54)
    (by decide) (by decide) r268 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r270 : phi ps270 3677792 = 262176 :=
  next_row (p:=1733) (ps:=ps269) (q:=2122) (v:=51)
    (by decide) (by decide) r269 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r271 : phi ps271 3677792 = 262127 :=
  next_row (p:=1741) (ps:=ps270) (q:=2112) (v:=49)
    (by decide) (by decide) r270 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r272 : phi ps272 3677792 = 262080 :=
  next_row (p:=1747) (ps:=ps271) (q:=2105) (v:=47)
    (by decide) (by decide) r271 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r273 : phi ps273 3677792 = 262035 :=
  next_row (p:=1753) (ps:=ps272) (q:=2097) (v:=45)
    (by decide) (by decide) r272 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r274 : phi ps274 3677792 = 261991 :=
  next_row (p:=1759) (ps:=ps273) (q:=2090) (v:=44)
    (by decide) (by decide) r273 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r275 : phi ps275 3677792 = 261952 :=
  next_row (p:=1777) (ps:=ps274) (q:=2069) (v:=39)
    (by decide) (by decide) r274 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r276 : phi ps276 3677792 = 261916 :=
  next_row (p:=1783) (ps:=ps275) (q:=2062) (v:=36)
    (by decide) (by decide) r275 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r277 : phi ps277 3677792 = 261881 :=
  next_row (p:=1787) (ps:=ps276) (q:=2058) (v:=35)
    (by decide) (by decide) r276 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r278 : phi ps278 3677792 = 261847 :=
  next_row (p:=1789) (ps:=ps277) (q:=2055) (v:=34)
    (by decide) (by decide) r277 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r279 : phi ps279 3677792 = 261815 :=
  next_row (p:=1801) (ps:=ps278) (q:=2042) (v:=32)
    (by decide) (by decide) r278 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r280 : phi ps280 3677792 = 261785 :=
  next_row (p:=1811) (ps:=ps279) (q:=2030) (v:=30)
    (by decide) (by decide) r279 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r281 : phi ps281 3677792 = 261758 :=
  next_row (p:=1823) (ps:=ps280) (q:=2017) (v:=27)
    (by decide) (by decide) r280 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r282 : phi ps282 3677792 = 261734 :=
  next_row (p:=1831) (ps:=ps281) (q:=2008) (v:=24)
    (by decide) (by decide) r281 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r283 : phi ps283 3677792 = 261715 :=
  next_row (p:=1847) (ps:=ps282) (q:=1991) (v:=19)
    (by decide) (by decide) r282 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r284 : phi ps284 3677792 = 261699 :=
  next_row (p:=1861) (ps:=ps283) (q:=1976) (v:=16)
    (by decide) (by decide) r283 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r285 : phi ps285 3677792 = 261685 :=
  next_row (p:=1867) (ps:=ps284) (q:=1969) (v:=14)
    (by decide) (by decide) r284 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r286 : phi ps286 3677792 = 261672 :=
  next_row (p:=1871) (ps:=ps285) (q:=1965) (v:=13)
    (by decide) (by decide) r285 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r287 : phi ps287 3677792 = 261660 :=
  next_row (p:=1873) (ps:=ps286) (q:=1963) (v:=12)
    (by decide) (by decide) r286 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r288 : phi ps288 3677792 = 261649 :=
  next_row (p:=1877) (ps:=ps287) (q:=1959) (v:=11)
    (by decide) (by decide) r287 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r289 : phi ps289 3677792 = 261639 :=
  next_row (p:=1879) (ps:=ps288) (q:=1957) (v:=10)
    (by decide) (by decide) r288 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r290 : phi ps290 3677792 = 261632 :=
  next_row (p:=1889) (ps:=ps289) (q:=1946) (v:=7)
    (by decide) (by decide) r289 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r291 : phi ps291 3677792 = 261626 :=
  next_row (p:=1901) (ps:=ps290) (q:=1934) (v:=6)
    (by decide) (by decide) r290 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r292 : phi ps292 3677792 = 261623 :=
  next_row (p:=1907) (ps:=ps291) (q:=1928) (v:=3)
    (by decide) (by decide) r291 (by decide +kernel) (by decide)

set_option maxRecDepth 8000 in
private theorem r293 : phi ps293 3677792 = 261621 :=
  next_row (p:=1913) (ps:=ps292) (q:=1922) (v:=2)
    (by decide) (by decide) r292 (by decide +kernel) (by decide)

set_option maxRecDepth 20000 in
theorem rank : Nat.primeCounting 3677792 = 261913 :=
  of_rows (t:=3677792) (c:=261913) (a:=261621) (p:=1917) (ps:=ps293) (b:=293) (by decide) (by decide) (by decide)
    list1917 (by decide) r293 (by decide)
end A247824Rank3677792
