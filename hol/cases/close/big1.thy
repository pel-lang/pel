theorem t: !(Q:(num -> ((num -> num) -> bool))) (R:(num -> bool)) (W:(num -> bool)) (cz0_0:num) (cz0_1:num) (cz0_10:num) (cz0_11:num) (cz0_12:num) (cz0_13:num) (cz0_14:num) (cz0_15:num) (cz0_16:num) (cz0_17:num) (cz0_18:num) (cz0_2:num) (cz0_9:num) (f:(num -> instr)) (g1:(num -> num)) (g444:(num -> num)) (g446:(num -> num)) (h:(num -> num)) (h1:(num -> num)) (h282:(num -> num)) (h444:(num -> num)) (h446:(num -> num)) (hs2:(num -> num)) (hs4:(num -> num)) (hs440:(num -> num)) (hs441:(num -> num)) (hs445:(num -> num)) (hs447:(num -> num)) (hs546:(num -> num)) (hs549:(num -> num)) (hs9:(num -> num)) (k1:(num -> num)) (k282:(num -> num)) (k444:(num -> num)) (k446:(num -> num)) (n:num) (pp282:num) (q:num) (r:(num -> num)) (sp:num) (v_input:(num -> num)) .
  (installed pel_main_code f q) ==>
  (q + pel_main_size < WORD) ==>
  (meets f (q + pel_main_size) n (pickm pel_valid_writes pel_value_writes) (pick pel_valid_spec pel_value_spec)) ==>
  (fine r h) ==>
  (stack R W r (n + 96 + 160)) ==>
  (pel_main_spec (safe R r (n + 96 + 160)) (safe W r (n + 96 + 160)) r h Q) ==>
  (r 31 = sp + 96 + 160) ==>
  (r 0 + r 1 < WORD) ==>
  (r 2 + r 3 < WORD) ==>
  (r 1 <= r 3) ==>
  (f (q + 56) = Spadd 5 96) ==>
  (f (q + 60) = Movz 6 19) ==>
  (f (q + 64) = Movz 4 0) ==>
  (f (q + 68) = Mov 19 0) ==>
  (f (q + 72) = Mov 20 1) ==>
  (f (q + 76) = Mov 21 2) ==>
  (f (q + 80) = Mov 22 3) ==>
  (f (q + 84) = Mov 24 5) ==>
  (f (q + 88) = Mov 25 6) ==>
  (f (q + 92) = Mov 7 4) ==>
  (f (q + 96) = Blr 29) ==>
  (f (q + 100) = Mov 10 0) ==>
  (f (q + 104) = Mov 0 19) ==>
  (f (q + 108) = Mov 1 20) ==>
  (f (q + 112) = Mov 2 21) ==>
  (f (q + 116) = Mov 3 22) ==>
  (f (q + 120) = Mov 5 24) ==>
  (f (q + 124) = Mov 6 25) ==>
  (f (q + 128) = Mov 7 10) ==>
  (f (q + 132) = Movz 10 0) ==>
  (f (q + 136) = Strq 7 5 10) ==>
  (f (q + 140) = Movz 10 0) ==>
  (f (q + 144) = Ldrq 10 5 10) ==>
  (f (q + 148) = Movz 11 0) ==>
  (f (q + 152) = Cmp 10 11) ==>
  (f (q + 156) = Bne 16) ==>
  (f (q + 160) = Movz 10 0) ==>
  (f (q + 164) = Mov 4 10) ==>
  (f (q + 168) = Branch 1884) ==>
  (f (q + 172) = Movz 10 1) ==>
  (f (q + 176) = Mov 11 1) ==>
  (f (q + 180) = Strq 1 5 10) ==>
  (f (q + 184) = Movz 10 1) ==>
  (f (q + 188) = Ldrq 10 5 10) ==>
  (f (q + 192) = Movz 11 0) ==>
  (f (q + 196) = Cmp 10 11) ==>
  (f (q + 200) = CsetEq 10) ==>
  (f (q + 204) = Cbz 10 16) ==>
  (f (q + 208) = Movz 10 0) ==>
  (f (q + 212) = Mov 4 10) ==>
  (f (q + 216) = Branch 1836) ==>
  (f (q + 220) = Movz 10 2) ==>
  (f (q + 224) = Movz 11 1) ==>
  (f (q + 228) = Ldrq 11 5 11) ==>
  (f (q + 232) = Movz 12 4) ==>
  (f (q + 236) = Udiv 11 11 12) ==>
  (f (q + 240) = Strq 11 5 10) ==>
  (f (q + 244) = Movz 10 3) ==>
  (f (q + 248) = Movz 11 0) ==>
  (f (q + 252) = Strq 11 5 10) ==>
  (f (q + 256) = Movz 10 3) ==>
  (f (q + 260) = Ldrq 10 5 10) ==>
  (f (q + 264) = Addi 10 10 1) ==>
  (f (q + 268) = Movz 11 2) ==>
  (f (q + 272) = Ldrq 11 5 11) ==>
  (f (q + 276) = Cmp 10 11) ==>
  (f (q + 280) = CsetLo 10) ==>
  (f (q + 284) = Cbz 10 636) ==>
  (f (q + 288) = Movz 4 1) ==>
  (f (q + 292) = Movz 10 4) ==>
  (f (q + 296) = Movz 11 3) ==>
  (f (q + 300) = Ldrq 11 5 11) ==>
  (f (q + 304) = Mul 10 10 11) ==>
  (f (q + 308) = Ldrb 8 0 10) ==>
  (f (q + 312) = Mov 19 0) ==>
  (f (q + 316) = Mov 20 1) ==>
  (f (q + 320) = Mov 21 2) ==>
  (f (q + 324) = Mov 22 3) ==>
  (f (q + 328) = Mov 24 5) ==>
  (f (q + 332) = Mov 25 6) ==>
  (f (q + 336) = Mov 0 8) ==>
  (f (q + 340) = Mov 7 4) ==>
  (f (q + 344) = Blr 29) ==>
  (f (q + 348) = Mov 10 0) ==>
  (f (q + 352) = Mov 0 19) ==>
  (f (q + 356) = Mov 1 20) ==>
  (f (q + 360) = Mov 2 21) ==>
  (f (q + 364) = Mov 3 22) ==>
  (f (q + 368) = Mov 5 24) ==>
  (f (q + 372) = Mov 6 25) ==>
  (f (q + 376) = Mov 7 10) ==>
  (f (q + 380) = Movz 10 4) ==>
  (f (q + 384) = Strq 7 5 10) ==>
  (f (q + 388) = Movz 4 1) ==>
  (f (q + 392) = Movz 10 4) ==>
  (f (q + 396) = Movz 11 3) ==>
  (f (q + 400) = Ldrq 11 5 11) ==>
  (f (q + 404) = Mul 10 10 11) ==>
  (f (q + 408) = Addi 10 10 1) ==>
  (f (q + 412) = Ldrb 8 0 10) ==>
  (f (q + 416) = Mov 19 0) ==>
  (f (q + 420) = Mov 20 1) ==>
  (f (q + 424) = Mov 21 2) ==>
  (f (q + 428) = Mov 22 3) ==>
  (f (q + 432) = Mov 24 5) ==>
  (f (q + 436) = Mov 25 6) ==>
  (f (q + 440) = Mov 0 8) ==>
  (f (q + 444) = Mov 7 4) ==>
  (f (q + 448) = Blr 29) ==>
  (f (q + 452) = Mov 10 0) ==>
  (f (q + 456) = Mov 0 19) ==>
  (f (q + 460) = Mov 1 20) ==>
  (f (q + 464) = Mov 2 21) ==>
  (f (q + 468) = Mov 3 22) ==>
  (f (q + 472) = Mov 5 24) ==>
  (f (q + 476) = Mov 6 25) ==>
  (f (q + 480) = Mov 7 10) ==>
  (f (q + 484) = Movz 10 5) ==>
  (f (q + 488) = Strq 7 5 10) ==>
  (f (q + 492) = Movz 4 1) ==>
  (f (q + 496) = Movz 10 4) ==>
  (f (q + 500) = Movz 11 3) ==>
  (f (q + 504) = Ldrq 11 5 11) ==>
  (f (q + 508) = Mul 10 10 11) ==>
  (f (q + 512) = Addi 10 10 2) ==>
  (f (q + 516) = Ldrb 8 0 10) ==>
  (f (q + 520) = Mov 19 0) ==>
  (f (q + 524) = Mov 20 1) ==>
  (f (q + 528) = Mov 21 2) ==>
  (f (q + 532) = Mov 22 3) ==>
  (f (q + 536) = Mov 24 5) ==>
  (f (q + 540) = Mov 25 6) ==>
  (f (q + 544) = Mov 0 8) ==>
  (f (q + 548) = Mov 7 4) ==>
  (f (q + 552) = Blr 29) ==>
  (f (q + 556) = Mov 10 0) ==>
  (f (q + 560) = Mov 0 19) ==>
  (f (q + 564) = Mov 1 20) ==>
  (f (q + 568) = Mov 2 21) ==>
  (f (q + 572) = Mov 3 22) ==>
  (f (q + 576) = Mov 5 24) ==>
  (f (q + 580) = Mov 6 25) ==>
  (f (q + 584) = Mov 7 10) ==>
  (f (q + 588) = Movz 10 6) ==>
  (f (q + 592) = Strq 7 5 10) ==>
  (f (q + 596) = Movz 4 1) ==>
  (f (q + 600) = Movz 10 4) ==>
  (f (q + 604) = Movz 11 3) ==>
  (f (q + 608) = Ldrq 11 5 11) ==>
  (f (q + 612) = Mul 10 10 11) ==>
  (f (q + 616) = Addi 10 10 3) ==>
  (f (q + 620) = Ldrb 8 0 10) ==>
  (f (q + 624) = Mov 19 0) ==>
  (f (q + 628) = Mov 20 1) ==>
  (f (q + 632) = Mov 21 2) ==>
  (f (q + 636) = Mov 22 3) ==>
  (f (q + 640) = Mov 24 5) ==>
  (f (q + 644) = Mov 25 6) ==>
  (f (q + 648) = Mov 0 8) ==>
  (f (q + 652) = Mov 7 4) ==>
  (f (q + 656) = Blr 29) ==>
  (f (q + 660) = Mov 10 0) ==>
  (f (q + 664) = Mov 0 19) ==>
  (f (q + 668) = Mov 1 20) ==>
  (f (q + 672) = Mov 2 21) ==>
  (f (q + 676) = Mov 3 22) ==>
  (f (q + 680) = Mov 5 24) ==>
  (f (q + 684) = Mov 6 25) ==>
  (f (q + 688) = Mov 7 10) ==>
  (f (q + 692) = Movz 10 7) ==>
  (f (q + 696) = Mov 11 7) ==>
  (f (q + 700) = Strq 7 5 10) ==>
  (f (q + 704) = Movz 10 8) ==>
  (f (q + 708) = Movz 11 4) ==>
  (f (q + 712) = Ldrq 11 5 11) ==>
  (f (q + 716) = Movz 12 64) ==>
  (f (q + 720) = Movz 13 4096) ==>
  (f (q + 724) = Mul 12 12 13) ==>
  (f (q + 728) = Mul 11 11 12) ==>
  (f (q + 732) = Movz 12 5) ==>
  (f (q + 736) = Ldrq 12 5 12) ==>
  (f (q + 740) = Movz 13 4096) ==>
  (f (q + 744) = Mul 12 12 13) ==>
  (f (q + 748) = Add 11 11 12) ==>
  (f (q + 752) = Movz 12 6) ==>
  (f (q + 756) = Ldrq 12 5 12) ==>
  (f (q + 760) = Movz 13 64) ==>
  (f (q + 764) = Mul 12 12 13) ==>
  (f (q + 768) = Add 11 11 12) ==>
  (f (q + 772) = Movz 12 7) ==>
  (f (q + 776) = Ldrq 12 5 12) ==>
  (f (q + 780) = Add 11 11 12) ==>
  (f (q + 784) = Strq 11 5 10) ==>
  (f (q + 788) = Movz 10 3) ==>
  (f (q + 792) = Movz 11 3) ==>
  (f (q + 796) = Ldrq 11 5 11) ==>
  (f (q + 800) = Mul 10 10 11) ==>
  (f (q + 804) = Movz 11 8) ==>
  (f (q + 808) = Ldrq 11 5 11) ==>
  (f (q + 812) = Lsr8 11 11) ==>
  (f (q + 816) = Lsr8 11 11) ==>
  (f (q + 820) = Strb 11 2 10) ==>
  (f (q + 824) = Movz 10 3) ==>
  (f (q + 828) = Movz 11 3) ==>
  (f (q + 832) = Ldrq 11 5 11) ==>
  (f (q + 836) = Mul 10 10 11) ==>
  (f (q + 840) = Addi 10 10 1) ==>
  (f (q + 844) = Movz 11 8) ==>
  (f (q + 848) = Ldrq 11 5 11) ==>
  (f (q + 852) = Lsr8 11 11) ==>
  (f (q + 856) = Strb 11 2 10) ==>
  (f (q + 860) = Movz 10 3) ==>
  (f (q + 864) = Movz 11 3) ==>
  (f (q + 868) = Ldrq 11 5 11) ==>
  (f (q + 872) = Mul 10 10 11) ==>
  (f (q + 876) = Addi 10 10 2) ==>
  (f (q + 880) = Movz 11 8) ==>
  (f (q + 884) = Ldrq 11 5 11) ==>
  (f (q + 888) = Strb 11 2 10) ==>
  (f (q + 892) = Movz 10 3) ==>
  (f (q + 896) = Movz 11 3) ==>
  (f (q + 900) = Ldrq 11 5 11) ==>
  (f (q + 904) = Movz 12 1) ==>
  (f (q + 908) = Add 11 11 12) ==>
  (f (q + 912) = Strq 11 5 10) ==>
  (f (q + 916) = Branch 18446744073709550956) ==>
  (f (q + 920) = Movz 10 9) ==>
  (f (q + 924) = Movz 11 4) ==>
  (f (q + 928) = Movz 12 3) ==>
  (f (q + 932) = Ldrq 12 5 12) ==>
  (f (q + 936) = Mul 11 11 12) ==>
  (f (q + 940) = Addi 11 11 2) ==>
  (f (q + 944) = Ldrb 11 0 11) ==>
  (f (q + 948) = Strq 11 5 10) ==>
  (f (q + 952) = Movz 10 10) ==>
  (f (q + 956) = Movz 11 4) ==>
  (f (q + 960) = Movz 12 3) ==>
  (f (q + 964) = Ldrq 12 5 12) ==>
  (f (q + 968) = Mul 11 11 12) ==>
  (f (q + 972) = Movz 12 3) ==>
  (f (q + 976) = Add 11 11 12) ==>
  (f (q + 980) = Ldrb 11 0 11) ==>
  (f (q + 984) = Strq 11 5 10) ==>
  (f (q + 988) = Movz 4 1) ==>
  (f (q + 992) = Movz 10 4) ==>
  (f (q + 996) = Movz 11 3) ==>
  (f (q + 1000) = Ldrq 11 5 11) ==>
  (f (q + 1004) = Mul 10 10 11) ==>
  (f (q + 1008) = Ldrb 8 0 10) ==>
  (f (q + 1012) = Mov 19 0) ==>
  (f (q + 1016) = Mov 20 1) ==>
  (f (q + 1020) = Mov 21 2) ==>
  (f (q + 1024) = Mov 22 3) ==>
  (f (q + 1028) = Mov 24 5) ==>
  (f (q + 1032) = Mov 25 6) ==>
  (f (q + 1036) = Mov 0 8) ==>
  (f (q + 1040) = Mov 7 4) ==>
  (f (q + 1044) = Blr 29) ==>
  (f (q + 1048) = Mov 10 0) ==>
  (f (q + 1052) = Mov 0 19) ==>
  (f (q + 1056) = Mov 1 20) ==>
  (f (q + 1060) = Mov 2 21) ==>
  (f (q + 1064) = Mov 3 22) ==>
  (f (q + 1068) = Mov 5 24) ==>
  (f (q + 1072) = Mov 6 25) ==>
  (f (q + 1076) = Mov 7 10) ==>
  (f (q + 1080) = Movz 10 11) ==>
  (f (q + 1084) = Strq 7 5 10) ==>
  (f (q + 1088) = Movz 4 1) ==>
  (f (q + 1092) = Movz 10 4) ==>
  (f (q + 1096) = Movz 11 3) ==>
  (f (q + 1100) = Ldrq 11 5 11) ==>
  (f (q + 1104) = Mul 10 10 11) ==>
  (f (q + 1108) = Addi 10 10 1) ==>
  (f (q + 1112) = Ldrb 8 0 10) ==>
  (f (q + 1116) = Mov 19 0) ==>
  (f (q + 1120) = Mov 20 1) ==>
  (f (q + 1124) = Mov 21 2) ==>
  (f (q + 1128) = Mov 22 3) ==>
  (f (q + 1132) = Mov 24 5) ==>
  (f (q + 1136) = Mov 25 6) ==>
  (f (q + 1140) = Mov 0 8) ==>
  (f (q + 1144) = Mov 7 4) ==>
  (f (q + 1148) = Blr 29) ==>
  (f (q + 1152) = Mov 10 0) ==>
  (f (q + 1156) = Mov 0 19) ==>
  (f (q + 1160) = Mov 1 20) ==>
  (f (q + 1164) = Mov 2 21) ==>
  (f (q + 1168) = Mov 3 22) ==>
  (f (q + 1172) = Mov 5 24) ==>
  (f (q + 1176) = Mov 6 25) ==>
  (f (q + 1180) = Mov 7 10) ==>
  (f (q + 1184) = Movz 10 12) ==>
  (f (q + 1188) = Mov 11 7) ==>
  (f (q + 1192) = Strq 7 5 10) ==>
  (f (q + 1196) = Movz 10 10) ==>
  (f (q + 1200) = Ldrq 10 5 10) ==>
  (f (q + 1204) = Movz 11 61) ==>
  (f (q + 1208) = Cmp 10 11) ==>
  (f (q + 1212) = CsetEq 10) ==>
  (f (q + 1216) = Movz 11 0) ==>
  (f (q + 1220) = Cmp 10 11) ==>
  (f (q + 1224) = CsetEq 10) ==>
  (f (q + 1228) = Cbz 10 404) ==>
  (f (q + 1232) = Movz 4 1) ==>
  (f (q + 1236) = Movz 10 9) ==>
  (f (q + 1240) = Ldrq 8 5 10) ==>
  (f (q + 1244) = Mov 19 0) ==>
  (f (q + 1248) = Mov 20 1) ==>
  (f (q + 1252) = Mov 21 2) ==>
  (f (q + 1256) = Mov 22 3) ==>
  (f (q + 1260) = Mov 24 5) ==>
  (f (q + 1264) = Mov 25 6) ==>
  (f (q + 1268) = Mov 0 8) ==>
  (f (q + 1272) = Mov 7 4) ==>
  (f (q + 1276) = Blr 29) ==>
  (f (q + 1280) = Mov 10 0) ==>
  (f (q + 1284) = Mov 0 19) ==>
  (f (q + 1288) = Mov 1 20) ==>
  (f (q + 1292) = Mov 2 21) ==>
  (f (q + 1296) = Mov 3 22) ==>
  (f (q + 1300) = Mov 5 24) ==>
  (f (q + 1304) = Mov 6 25) ==>
  (f (q + 1308) = Mov 7 10) ==>
  (f (q + 1312) = Movz 10 13) ==>
  (f (q + 1316) = Strq 7 5 10) ==>
  (f (q + 1320) = Movz 4 1) ==>
  (f (q + 1324) = Movz 10 10) ==>
  (f (q + 1328) = Ldrq 8 5 10) ==>
  (f (q + 1332) = Mov 19 0) ==>
  (f (q + 1336) = Mov 20 1) ==>
  (f (q + 1340) = Mov 21 2) ==>
  (f (q + 1344) = Mov 22 3) ==>
  (f (q + 1348) = Mov 24 5) ==>
  (f (q + 1352) = Mov 25 6) ==>
  (f (q + 1356) = Mov 0 8) ==>
  (f (q + 1360) = Mov 7 4) ==>
  (f (q + 1364) = Blr 29) ==>
  (f (q + 1368) = Mov 10 0) ==>
  (f (q + 1372) = Mov 0 19) ==>
  (f (q + 1376) = Mov 1 20) ==>
  (f (q + 1380) = Mov 2 21) ==>
  (f (q + 1384) = Mov 3 22) ==>
  (f (q + 1388) = Mov 5 24) ==>
  (f (q + 1392) = Mov 6 25) ==>
  (f (q + 1396) = Mov 7 10) ==>
  (f (q + 1400) = Movz 10 14) ==>
  (f (q + 1404) = Mov 11 7) ==>
  (f (q + 1408) = Strq 7 5 10) ==>
  (f (q + 1412) = Movz 10 15) ==>
  (f (q + 1416) = Movz 11 11) ==>
  (f (q + 1420) = Ldrq 11 5 11) ==>
  (f (q + 1424) = Movz 12 64) ==>
  (f (q + 1428) = Movz 13 4096) ==>
  (f (q + 1432) = Mul 12 12 13) ==>
  (f (q + 1436) = Mul 11 11 12) ==>
  (f (q + 1440) = Movz 12 12) ==>
  (f (q + 1444) = Ldrq 12 5 12) ==>
  (f (q + 1448) = Movz 13 4096) ==>
  (f (q + 1452) = Mul 12 12 13) ==>
  (f (q + 1456) = Add 11 11 12) ==>
  (f (q + 1460) = Movz 12 13) ==>
  (f (q + 1464) = Ldrq 12 5 12) ==>
  (f (q + 1468) = Movz 13 64) ==>
  (f (q + 1472) = Mul 12 12 13) ==>
  (f (q + 1476) = Add 11 11 12) ==>
  (f (q + 1480) = Movz 12 14) ==>
  (f (q + 1484) = Ldrq 12 5 12) ==>
  (f (q + 1488) = Add 11 11 12) ==>
  (f (q + 1492) = Strq 11 5 10) ==>
  (f (q + 1496) = Movz 10 3) ==>
  (f (q + 1500) = Movz 11 3) ==>
  (f (q + 1504) = Ldrq 11 5 11) ==>
  (f (q + 1508) = Mul 10 10 11) ==>
  (f (q + 1512) = Movz 11 15) ==>
  (f (q + 1516) = Ldrq 11 5 11) ==>
  (f (q + 1520) = Lsr8 11 11) ==>
  (f (q + 1524) = Lsr8 11 11) ==>
  (f (q + 1528) = Strb 11 2 10) ==>
  (f (q + 1532) = Movz 10 3) ==>
  (f (q + 1536) = Movz 11 3) ==>
  (f (q + 1540) = Ldrq 11 5 11) ==>
  (f (q + 1544) = Mul 10 10 11) ==>
  (f (q + 1548) = Addi 10 10 1) ==>
  (f (q + 1552) = Movz 11 15) ==>
  (f (q + 1556) = Ldrq 11 5 11) ==>
  (f (q + 1560) = Lsr8 11 11) ==>
  (f (q + 1564) = Strb 11 2 10) ==>
  (f (q + 1568) = Movz 10 3) ==>
  (f (q + 1572) = Movz 11 3) ==>
  (f (q + 1576) = Ldrq 11 5 11) ==>
  (f (q + 1580) = Mul 10 10 11) ==>
  (f (q + 1584) = Addi 10 10 2) ==>
  (f (q + 1588) = Movz 11 15) ==>
  (f (q + 1592) = Ldrq 11 5 11) ==>
  (f (q + 1596) = Strb 11 2 10) ==>
  (f (q + 1600) = Movz 10 3) ==>
  (f (q + 1604) = Movz 11 3) ==>
  (f (q + 1608) = Ldrq 11 5 11) ==>
  (f (q + 1612) = Mul 10 10 11) ==>
  (f (q + 1616) = Movz 11 3) ==>
  (f (q + 1620) = Add 10 10 11) ==>
  (f (q + 1624) = Mov 4 10) ==>
  (f (q + 1628) = Branch 424) ==>
  (f (q + 1632) = Movz 10 9) ==>
  (f (q + 1636) = Ldrq 10 5 10) ==>
  (f (q + 1640) = Movz 11 61) ==>
  (f (q + 1644) = Cmp 10 11) ==>
  (f (q + 1648) = CsetEq 10) ==>
  (f (q + 1652) = Movz 11 0) ==>
  (f (q + 1656) = Cmp 10 11) ==>
  (f (q + 1660) = CsetEq 10) ==>
  (f (q + 1664) = Cbz 10 272) ==>
  (f (q + 1668) = Movz 4 1) ==>
  (f (q + 1672) = Movz 10 9) ==>
  (f (q + 1676) = Ldrq 8 5 10) ==>
  (f (q + 1680) = Mov 19 0) ==>
  (f (q + 1684) = Mov 20 1) ==>
  (f (q + 1688) = Mov 21 2) ==>
  (f (q + 1692) = Mov 22 3) ==>
  (f (q + 1696) = Mov 24 5) ==>
  (f (q + 1700) = Mov 25 6) ==>
  (f (q + 1704) = Mov 0 8) ==>
  (f (q + 1708) = Mov 7 4) ==>
  (f (q + 1712) = Blr 29) ==>
  (f (q + 1716) = Mov 10 0) ==>
  (f (q + 1720) = Mov 0 19) ==>
  (f (q + 1724) = Mov 1 20) ==>
  (f (q + 1728) = Mov 2 21) ==>
  (f (q + 1732) = Mov 3 22) ==>
  (f (q + 1736) = Mov 5 24) ==>
  (f (q + 1740) = Mov 6 25) ==>
  (f (q + 1744) = Mov 7 10) ==>
  (f (q + 1748) = Movz 10 16) ==>
  (f (q + 1752) = Mov 11 7) ==>
  (f (q + 1756) = Strq 7 5 10) ==>
  (f (q + 1760) = Movz 10 17) ==>
  (f (q + 1764) = Movz 11 11) ==>
  (f (q + 1768) = Ldrq 11 5 11) ==>
  (f (q + 1772) = Movz 12 64) ==>
  (f (q + 1776) = Movz 13 4096) ==>
  (f (q + 1780) = Mul 12 12 13) ==>
  (f (q + 1784) = Mul 11 11 12) ==>
  (f (q + 1788) = Movz 12 12) ==>
  (f (q + 1792) = Ldrq 12 5 12) ==>
  (f (q + 1796) = Movz 13 4096) ==>
  (f (q + 1800) = Mul 12 12 13) ==>
  (f (q + 1804) = Add 11 11 12) ==>
  (f (q + 1808) = Movz 12 16) ==>
  (f (q + 1812) = Ldrq 12 5 12) ==>
  (f (q + 1816) = Movz 13 64) ==>
  (f (q + 1820) = Mul 12 12 13) ==>
  (f (q + 1824) = Add 11 11 12) ==>
  (f (q + 1828) = Strq 11 5 10) ==>
  (f (q + 1832) = Movz 10 3) ==>
  (f (q + 1836) = Movz 11 3) ==>
  (f (q + 1840) = Ldrq 11 5 11) ==>
  (f (q + 1844) = Mul 10 10 11) ==>
  (f (q + 1848) = Movz 11 17) ==>
  (f (q + 1852) = Ldrq 11 5 11) ==>
  (f (q + 1856) = Lsr8 11 11) ==>
  (f (q + 1860) = Lsr8 11 11) ==>
  (f (q + 1864) = Strb 11 2 10) ==>
  (f (q + 1868) = Movz 10 3) ==>
  (f (q + 1872) = Movz 11 3) ==>
  (f (q + 1876) = Ldrq 11 5 11) ==>
  (f (q + 1880) = Mul 10 10 11) ==>
  (f (q + 1884) = Addi 10 10 1) ==>
  (f (q + 1888) = Movz 11 17) ==>
  (f (q + 1892) = Ldrq 11 5 11) ==>
  (f (q + 1896) = Lsr8 11 11) ==>
  (f (q + 1900) = Strb 11 2 10) ==>
  (f (q + 1904) = Movz 10 3) ==>
  (f (q + 1908) = Movz 11 3) ==>
  (f (q + 1912) = Ldrq 11 5 11) ==>
  (f (q + 1916) = Mul 10 10 11) ==>
  (f (q + 1920) = Movz 11 2) ==>
  (f (q + 1924) = Add 10 10 11) ==>
  (f (q + 1928) = Mov 4 10) ==>
  (f (q + 1932) = Branch 120) ==>
  (f (q + 1936) = Movz 10 18) ==>
  (f (q + 1940) = Movz 11 11) ==>
  (f (q + 1944) = Ldrq 11 5 11) ==>
  (f (q + 1948) = Movz 12 64) ==>
  (f (q + 1952) = Movz 13 4096) ==>
  (f (q + 1956) = Mul 12 12 13) ==>
  (f (q + 1960) = Mul 11 11 12) ==>
  (f (q + 1964) = Movz 12 12) ==>
  (f (q + 1968) = Ldrq 12 5 12) ==>
  (f (q + 1972) = Movz 13 4096) ==>
  (f (q + 1976) = Mul 12 12 13) ==>
  (f (q + 1980) = Add 11 11 12) ==>
  (f (q + 1984) = Strq 11 5 10) ==>
  (f (q + 1988) = Movz 10 3) ==>
  (f (q + 1992) = Movz 11 3) ==>
  (f (q + 1996) = Ldrq 11 5 11) ==>
  (f (q + 2000) = Mul 10 10 11) ==>
  (f (q + 2004) = Movz 11 18) ==>
  (f (q + 2008) = Ldrq 11 5 11) ==>
  (f (q + 2012) = Lsr8 11 11) ==>
  (f (q + 2016) = Lsr8 11 11) ==>
  (f (q + 2020) = Strb 11 2 10) ==>
  (f (q + 2024) = Movz 10 3) ==>
  (f (q + 2028) = Movz 11 3) ==>
  (f (q + 2032) = Ldrq 11 5 11) ==>
  (f (q + 2036) = Mul 10 10 11) ==>
  (f (q + 2040) = Movz 11 1) ==>
  (f (q + 2044) = Add 10 10 11) ==>
  (f (q + 2048) = Mov 4 10) ==>
  (q + 2052 < WORD) ==>
  (fine r h) ==>
  (r 31 < WORD) ==>
  (WADD sp 96 = sp + 96) ==>
  (lens r 0 = r 1) ==>
  (lens r 2 = r 3) ==>
  (sp + 96 + 8 * 19 < WORD) ==>
  (q + 4 + 48 + 4 = q + 56) ==>
  (pel_valid_ensures (g1 1) v_input (k1 7)) ==>
  (fine k1 h1) ==>
  (stack R W k1 n) ==>
  (k1 0 = r 0) ==>
  (k1 1 = r 1) ==>
  (k1 2 = r 2) ==>
  (k1 3 = r 3) ==>
  (k1 5 = sp + 96) ==>
  (k1 6 = 19) ==>
  (k1 31 = sp) ==>
  (g1 0 = r 0) ==>
  (g1 1 = r 1) ==>
  (g1 2 = r 2) ==>
  (g1 3 = r 3) ==>
  (g1 4 = 0) ==>
  (g1 5 = sp + 96) ==>
  (g1 6 = 19) ==>
  (g1 7 = 0) ==>
  (pel_valid_ensures (r 1) v_input (k1 7)) ==>
  (q + 68 + mlen (Move 19 0 (Move 20 1 (Move 21 2 (Move 22 3 (Move 24 5 (Move 25 6 (Move 7 4 Stay))))))) + 4 + mlen (Move 10 0 (Move 0 19 (Move 1 20 (Move 2 21 (Move 3 22 (Move 5 24 (Move 6 25 (Move 7 10 Stay)))))))) = q + 132) ==>
  (sp + 96 + 8 < WORD) ==>
  (store 8 h1 (sp + 96) (k1 7) = hs2) ==>
  (load 8 hs2 (sp + 96) = k1 7) ==>
  (fine (UPDATE k1 10 0) hs2) ==>
  (WADD (q + 156) 16 = q + 172) ==>
  (~k1 7 = 0) ==>
  (sp + 96 + 8 + 8 < WORD) ==>
  (store 8 hs2 (sp + 96 + 8) (r 1) = hs4) ==>
  (load 8 hs4 (sp + 96 + 8) = r 1) ==>
  (fine (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE k1 10 0) 10 0) 10 (k1 7)) 11 0) 10 1) 11 (r 1)) hs4) ==>
  (spec_dec_len (r 1) v_input = DIFF (3 * DIV (r 1) 4) (spec_pads (r 1) v_input)) ==>
  (WADD (q + 204) 16 = q + 220) ==>
  (~r 1 = 0) ==>
  (WDIV (r 1) 4 = DIV (r 1) 4) ==>
  (sp + 96 + 16 + 8 < WORD) ==>
  (store 8 hs4 (sp + 96 + 16) (DIV (r 1) 4) = hs9) ==>
  (load 8 hs9 (sp + 96 + 16) = DIV (r 1) 4) ==>
  (fine (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE k1 10 0) 10 0) 10 (k1 7)) 11 0) 10 1) 11 (r 1)) 10 1) 10 (r 1)) 11 0) 10 0) 10 2) 11 1) 11 (r 1)) 12 4) 11 (DIV (r 1) 4)) hs9) ==>
  (load 8 hs9 (sp + 96) = k1 7) ==>
  (load 8 hs9 (sp + 96 + 8) = r 1) ==>
  (4 * DIV (r 1) 4 = r 1) ==>
  (sp + 96 + 24 + 8 < WORD) ==>
  (cz0_0 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96) <= cz0_0) ==>
  (cz0_1 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 8) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 8) <= cz0_1) ==>
  (cz0_2 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 16) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 16) <= cz0_2) ==>
  (cz0_9 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 72) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 72) <= cz0_9) ==>
  (cz0_10 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 80) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 80) <= cz0_10) ==>
  (cz0_11 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 88) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 88) <= cz0_11) ==>
  (cz0_12 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 96) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 96) <= cz0_12) ==>
  (cz0_13 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 104) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 104) <= cz0_13) ==>
  (cz0_14 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 112) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 112) <= cz0_14) ==>
  (cz0_15 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 120) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 120) <= cz0_15) ==>
  (cz0_16 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 128) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 128) <= cz0_16) ==>
  (cz0_17 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 136) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 136) <= cz0_17) ==>
  (cz0_18 <= load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 144) /\ load 8 (store 8 hs9 (sp + 96 + 24) 0) (sp + 96 + 144) <= cz0_18) ==>
  (pp282 = q + 256) ==>
  (fine k282 h282) ==>
  (stack R W k282 n) ==>
  (k282 31 = sp) ==>
  (k282 0 = r 0) ==>
  (k282 1 = r 1) ==>
  (k282 2 = r 2) ==>
  (k282 3 = r 3) ==>
  (k282 5 = sp + 96) ==>
  (k282 6 = 19) ==>
  (load 8 h282 (sp + 96) = cz0_0) ==>
  (load 8 h282 (sp + 96 + 8) = cz0_1) ==>
  (load 8 h282 (sp + 96 + 16) = cz0_2) ==>
  (load 8 h282 (sp + 96 + 72) = cz0_9) ==>
  (load 8 h282 (sp + 96 + 80) = cz0_10) ==>
  (load 8 h282 (sp + 96 + 88) = cz0_11) ==>
  (load 8 h282 (sp + 96 + 96) = cz0_12) ==>
  (load 8 h282 (sp + 96 + 104) = cz0_13) ==>
  (load 8 h282 (sp + 96 + 112) = cz0_14) ==>
  (load 8 h282 (sp + 96 + 120) = cz0_15) ==>
  (load 8 h282 (sp + 96 + 128) = cz0_16) ==>
  (load 8 h282 (sp + 96 + 136) = cz0_17) ==>
  (load 8 h282 (sp + 96 + 144) = cz0_18) ==>
  (load 8 h282 (sp + 96 + 24) + 1 <= load 8 h282 (sp + 96 + 16)) ==>
  (load 8 h282 (sp + 96 + 8) = r 1) ==>
  (4 * load 8 h282 (sp + 96 + 16) = load 8 h282 (sp + 96 + 8)) ==>
  (k282 31 = sp) ==>
  (k282 0 = r 0) ==>
  (k282 1 = r 1) ==>
  (k282 2 = r 2) ==>
  (k282 3 = r 3) ==>
  (k282 5 = sp + 96) ==>
  (k282 6 = 19) ==>
  (load 8 h282 (sp + 96 + 72) = cz0_9) ==>
  (WADD (load 8 h282 (sp + 96 + 24)) 1 = load 8 h282 (sp + 96 + 24) + 1) ==>
  (WADD (q + 284) 636 = q + 920) ==>
  (cz0_2 <= load 8 h282 (sp + 96 + 24) + 1) ==>
  (load 8 h282 (sp + 96 + 24) + 1 = cz0_2) ==>
  (4 * load 8 h282 (sp + 96 + 24) + 4 = cz0_1) ==>
  (spec_val 61 = 64) ==>
  (spec_dec_len (r 1) v_input = DIFF (3 * DIV (r 1) 4) (spec_pads (r 1) v_input)) ==>
  (WMUL 4 (load 8 h282 (sp + 96 + 24)) = 4 * load 8 h282 (sp + 96 + 24)) ==>
  (WADD (4 * load 8 h282 (sp + 96 + 24)) 2 = 4 * load 8 h282 (sp + 96 + 24) + 2) ==>
  (WADD (r 0) (4 * load 8 h282 (sp + 96 + 24) + 2) = r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2)) ==>
  (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2) < WORD) ==>
  (R (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2))) ==>
  (h282 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2)) < 256) ==>
  (sp + 96 + 72 + 8 < WORD) ==>
  (store 8 h282 (sp + 96 + 72) (h282 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2))) = hs440) ==>
  (load 8 hs440 (sp + 96 + 72) = h282 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2))) ==>
  (fine (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE k282 10 3) 10 (load 8 h282 (sp + 96 + 24))) 10 cz0_2) 11 2) 11 cz0_2) 10 0) 10 9) 11 4) 12 3) 12 (load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24) + 2)) 11 (h282 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2)))) hs440) ==>
  (load 8 hs440 (sp + 96 + 80) = cz0_10) ==>
  (WADD (4 * load 8 h282 (sp + 96 + 24)) 3 = 4 * load 8 h282 (sp + 96 + 24) + 3) ==>
  (WADD (r 0) (4 * load 8 h282 (sp + 96 + 24) + 3) = r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3)) ==>
  (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3) < WORD) ==>
  (R (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3))) ==>
  (hs440 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3)) < 256) ==>
  (sp + 96 + 80 + 8 < WORD) ==>
  (store 8 hs440 (sp + 96 + 80) (hs440 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3))) = hs441) ==>
  (load 8 hs441 (sp + 96 + 80) = hs440 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3))) ==>
  (fine (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE k282 10 3) 10 (load 8 h282 (sp + 96 + 24))) 10 cz0_2) 11 2) 11 cz0_2) 10 0) 10 9) 11 4) 12 3) 12 (load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24) + 2)) 11 (h282 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2)))) 10 10) 11 4) 12 3) 12 (load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24))) 12 3) 11 (4 * load 8 h282 (sp + 96 + 24) + 3)) 11 (hs440 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3)))) hs441) ==>
  (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24))) < 64) ==>
  (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) < 64) ==>
  (WADD (r 0) (4 * load 8 h282 (sp + 96 + 24)) = r 0 + 4 * load 8 h282 (sp + 96 + 24)) ==>
  (r 0 + 4 * load 8 h282 (sp + 96 + 24) < WORD) ==>
  (R (r 0 + 4 * load 8 h282 (sp + 96 + 24))) ==>
  (hs441 (r 0 + 4 * load 8 h282 (sp + 96 + 24)) < 256) ==>
  (pel_value_ensures (g444 0) (k444 7)) ==>
  (fine k444 h444) ==>
  (stack R W k444 n) ==>
  (k444 29 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE k282 10 3) 10 (load 8 h282 (sp + 96 + 24))) 10 cz0_2) 11 2) 11 cz0_2) 10 0) 10 9) 11 4) 12 3) 12 (load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24) + 2)) 11 (h282 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2)))) 10 10) 11 4) 12 3) 12 (load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24))) 12 3) 11 (4 * load 8 h282 (sp + 96 + 24) + 3)) 11 (hs440 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3)))) 4 1) 10 4) 11 3) 11 (load 8 h282 (sp + 96 + 24))) 10 (4 * load 8 h282 (sp + 96 + 24))) 8 (hs441 (r 0 + 4 * load 8 h282 (sp + 96 + 24))) 29) ==>
  (k444 31 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE k282 10 3) 10 (load 8 h282 (sp + 96 + 24))) 10 cz0_2) 11 2) 11 cz0_2) 10 0) 10 9) 11 4) 12 3) 12 (load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24) + 2)) 11 (h282 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2)))) 10 10) 11 4) 12 3) 12 (load 8 h282 (sp + 96 + 24))) 11 (4 * load 8 h282 (sp + 96 + 24))) 12 3) 11 (4 * load 8 h282 (sp + 96 + 24) + 3)) 11 (hs440 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3)))) 4 1) 10 4) 11 3) 11 (load 8 h282 (sp + 96 + 24))) 10 (4 * load 8 h282 (sp + 96 + 24))) 8 (hs441 (r 0 + 4 * load 8 h282 (sp + 96 + 24))) 31) ==>
  (k444 0 = r 0) ==>
  (k444 1 = r 1) ==>
  (k444 2 = r 2) ==>
  (k444 3 = r 3) ==>
  (k444 5 = sp + 96) ==>
  (k444 6 = 19) ==>
  (k444 31 = sp) ==>
  (g444 0 = hs441 (r 0 + 4 * load 8 h282 (sp + 96 + 24))) ==>
  (g444 1 = r 1) ==>
  (g444 2 = r 2) ==>
  (g444 3 = r 3) ==>
  (g444 4 = 1) ==>
  (g444 5 = sp + 96) ==>
  (g444 6 = 19) ==>
  (g444 7 = 1) ==>
  (pel_value_ensures (hs441 (r 0 + 4 * load 8 h282 (sp + 96 + 24))) (k444 7)) ==>
  (load 8 h444 (sp + 96 + 88) = cz0_11) ==>
  (q + 1012 + mlen (Move 19 0 (Move 20 1 (Move 21 2 (Move 22 3 (Move 24 5 (Move 25 6 (Move 0 8 (Move 7 4 Stay)))))))) + 4 + mlen (Move 10 0 (Move 0 19 (Move 1 20 (Move 2 21 (Move 3 22 (Move 5 24 (Move 6 25 (Move 7 10 Stay)))))))) = q + 1080) ==>
  (sp + 96 + 88 + 8 < WORD) ==>
  (store 8 h444 (sp + 96 + 88) (k444 7) = hs445) ==>
  (load 8 hs445 (sp + 96 + 88) = k444 7) ==>
  (fine (UPDATE k444 10 11) hs445) ==>
  (WADD (4 * load 8 h282 (sp + 96 + 24)) 1 = 4 * load 8 h282 (sp + 96 + 24) + 1) ==>
  (WADD (r 0) (4 * load 8 h282 (sp + 96 + 24) + 1) = r 0 + (4 * load 8 h282 (sp + 96 + 24) + 1)) ==>
  (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 1) < WORD) ==>
  (R (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 1))) ==>
  (hs445 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 1)) < 256) ==>
  (pel_value_ensures (g446 0) (k446 7)) ==>
  (fine k446 h446) ==>
  (stack R W k446 n) ==>
  (k446 29 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE k444 10 11) 4 1) 10 4) 11 3) 11 (load 8 h282 (sp + 96 + 24))) 10 (4 * load 8 h282 (sp + 96 + 24))) 10 (4 * load 8 h282 (sp + 96 + 24) + 1)) 8 (hs445 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 1))) 29) ==>
  (k446 31 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE k444 10 11) 4 1) 10 4) 11 3) 11 (load 8 h282 (sp + 96 + 24))) 10 (4 * load 8 h282 (sp + 96 + 24))) 10 (4 * load 8 h282 (sp + 96 + 24) + 1)) 8 (hs445 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 1))) 31) ==>
  (k446 0 = r 0) ==>
  (k446 1 = r 1) ==>
  (k446 2 = r 2) ==>
  (k446 3 = r 3) ==>
  (k446 5 = sp + 96) ==>
  (k446 6 = 19) ==>
  (k446 31 = sp) ==>
  (g446 0 = hs445 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 1))) ==>
  (g446 1 = r 1) ==>
  (g446 2 = r 2) ==>
  (g446 3 = r 3) ==>
  (g446 4 = 1) ==>
  (g446 5 = sp + 96) ==>
  (g446 6 = 19) ==>
  (g446 7 = 1) ==>
  (pel_value_ensures (hs445 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 1))) (k446 7)) ==>
  (load 8 h446 (sp + 96 + 96) = cz0_12) ==>
  (q + 1116 + mlen (Move 19 0 (Move 20 1 (Move 21 2 (Move 22 3 (Move 24 5 (Move 25 6 (Move 0 8 (Move 7 4 Stay)))))))) + 4 + mlen (Move 10 0 (Move 0 19 (Move 1 20 (Move 2 21 (Move 3 22 (Move 5 24 (Move 6 25 (Move 7 10 Stay)))))))) = q + 1184) ==>
  (sp + 96 + 96 + 8 < WORD) ==>
  (store 8 h446 (sp + 96 + 96) (k446 7) = hs447) ==>
  (load 8 hs447 (sp + 96 + 96) = k446 7) ==>
  (fine (UPDATE (UPDATE k446 10 12) 11 (k446 7)) hs447) ==>
  (load 8 hs447 (sp + 96 + 144) = cz0_18) ==>
  (k444 7 < 64) ==>
  (k446 7 < 64) ==>
  (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24))) < 64 ==> spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24))) = spec_val (v_input (4 * load 8 h282 (sp + 96 + 24)))) ==>
  (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) < 64 ==> spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) = spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1))) ==>
  (spec_quad (r 1) v_input (load 8 h282 (sp + 96 + 24)) = spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24))) * 262144 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) * 4096 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 2)) * 64 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 3))) ==>
  (spec_dec64 (r 1) v_input (3 * load 8 h282 (sp + 96 + 24)) = DIV (spec_quad (r 1) v_input (load 8 h282 (sp + 96 + 24))) 65536) ==>
  (spec_dec64 (r 1) v_input (3 * load 8 h282 (sp + 96 + 24) + 1) = MOD (DIV (spec_quad (r 1) v_input (load 8 h282 (sp + 96 + 24))) 256) 256) ==>
  (spec_dec64 (r 1) v_input (3 * load 8 h282 (sp + 96 + 24) + 2) = MOD (spec_quad (r 1) v_input (load 8 h282 (sp + 96 + 24))) 256) ==>
  (WADD (q + 1228) 404 = q + 1632) ==>
  (hs440 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3)) = 61) ==>
  (hs440 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3)) = 61 ==> spec_bits 61 = 0) ==>
  (WADD (q + 1664) 272 = q + 1936) ==>
  (h282 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2)) = 61) ==>
  (h282 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2)) = 61 ==> spec_bits 61 = 0) ==>
  ((1 < r 1 /\ v_input (DIFF (r 1) 1) = 61) /\ v_input (DIFF (r 1) 2) = 61 ==> spec_pads (r 1) v_input = 2) ==>
  (k444 7 < 64) ==>
  (k446 7 < 64) ==>
  (WMUL 64 4096 = 262144) ==>
  (WMUL (k444 7) 262144 = k444 7 * 262144) ==>
  (WMUL (k446 7) 4096 = k446 7 * 4096) ==>
  (WADD (k444 7 * 262144) (k446 7 * 4096) = k444 7 * 262144 + k446 7 * 4096) ==>
  (k444 7 * 262144 + k446 7 * 4096 < WORD) ==>
  (sp + 96 + 144 + 8 < WORD) ==>
  (store 8 hs447 (sp + 96 + 144) (k444 7 * 262144 + k446 7 * 4096) = hs546) ==>
  (load 8 hs546 (sp + 96 + 144) = k444 7 * 262144 + k446 7 * 4096) ==>
  (fine (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE k446 10 12) 11 (k446 7)) 10 10) 10 61) 11 61) 10 1) 11 0) 10 0) 10 9) 10 61) 11 61) 10 1) 11 0) 10 0) 10 18) 11 11) 11 (k444 7)) 12 64) 13 4096) 12 262144) 11 (k444 7 * 262144)) 12 12) 12 (k446 7)) 13 4096) 12 (k446 7 * 4096)) 11 (k444 7 * 262144 + k446 7 * 4096)) hs546) ==>
  (k444 7 * 262144 + k446 7 * 4096 = spec_quad (r 1) v_input (load 8 h282 (sp + 96 + 24))) ==>
  (k444 7 * 262144 + k446 7 * 4096 < 16777216) ==>
  (WMUL 3 (load 8 h282 (sp + 96 + 24)) = 3 * load 8 h282 (sp + 96 + 24)) ==>
  (WADD (r 2) (3 * load 8 h282 (sp + 96 + 24)) = r 2 + 3 * load 8 h282 (sp + 96 + 24)) ==>
  (r 2 + 3 * load 8 h282 (sp + 96 + 24) < WORD) ==>
  (W (r 2 + 3 * load 8 h282 (sp + 96 + 24))) ==>
  (UPDATE hs546 (r 2 + 3 * load 8 h282 (sp + 96 + 24)) (MOD (DIV (DIV (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24))) * 262144 + spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) * 4096 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 2)) * 64 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 3))) 256) 256) 256) = hs549) ==>
  (hs549 (r 2 + 3 * load 8 h282 (sp + 96 + 24)) = MOD (DIV (DIV (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24))) * 262144 + spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) * 4096 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 2)) * 64 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 3))) 256) 256) 256) ==>
  (fine (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE k446 10 12) 11 (k446 7)) 10 10) 10 61) 11 61) 10 1) 11 0) 10 0) 10 9) 10 61) 11 61) 10 1) 11 0) 10 0) 10 18) 11 11) 11 (k444 7)) 12 64) 13 4096) 12 262144) 11 (k444 7 * 262144)) 12 12) 12 (k446 7)) 13 4096) 12 (k446 7 * 4096)) 11 (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24))) * 262144 + spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) * 4096 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 2)) * 64 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 3)))) 10 3) 11 3) 11 (load 8 h282 (sp + 96 + 24))) 10 (3 * load 8 h282 (sp + 96 + 24))) 11 18) 11 (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24))) * 262144 + spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) * 4096 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 2)) * 64 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 3)))) 11 (DIV (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24))) * 262144 + spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) * 4096 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 2)) * 64 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 3))) 256)) 11 (DIV (DIV (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24))) * 262144 + spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) * 4096 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 2)) * 64 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 3))) 256) 256)) hs549) ==>
  (load 8 hs549 (sp + 96) = cz0_0) ==>
  (load 8 hs549 (sp + 96 + 8) = cz0_1) ==>
  (load 8 hs549 (sp + 96 + 16) = cz0_2) ==>
  (load 8 hs549 (sp + 96 + 24) = load 8 h282 (sp + 96 + 24)) ==>
  (load 8 hs549 (sp + 96 + 32) = load 8 h282 (sp + 96 + 32)) ==>
  (load 8 hs549 (sp + 96 + 40) = load 8 h282 (sp + 96 + 40)) ==>
  (load 8 hs549 (sp + 96 + 48) = load 8 h282 (sp + 96 + 48)) ==>
  (load 8 hs549 (sp + 96 + 56) = load 8 h282 (sp + 96 + 56)) ==>
  (load 8 hs549 (sp + 96 + 64) = load 8 h282 (sp + 96 + 64)) ==>
  (load 8 hs549 (sp + 96 + 72) = h282 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 2))) ==>
  (load 8 hs549 (sp + 96 + 80) = hs440 (r 0 + (4 * load 8 h282 (sp + 96 + 24) + 3))) ==>
  (load 8 hs549 (sp + 96 + 88) = k444 7) ==>
  (load 8 hs549 (sp + 96 + 96) = k446 7) ==>
  (load 8 hs549 (sp + 96 + 104) = cz0_13) ==>
  (load 8 hs549 (sp + 96 + 112) = cz0_14) ==>
  (load 8 hs549 (sp + 96 + 120) = cz0_15) ==>
  (load 8 hs549 (sp + 96 + 128) = cz0_16) ==>
  (load 8 hs549 (sp + 96 + 136) = cz0_17) ==>
  (load 8 hs549 (sp + 96 + 144) = k444 7 * 262144 + k446 7 * 4096) ==>
  (MOD (DIV (DIV (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24))) * 262144 + spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) * 4096 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 2)) * 64 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 3))) 256) 256) 256 = DIV (spec_val (v_input (4 * load 8 h282 (sp + 96 + 24))) * 262144 + spec_val (v_input (4 * load 8 h282 (sp + 96 + 24) + 1)) * 4096 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 2)) * 64 + spec_bits (v_input (4 * load 8 h282 (sp + 96 + 24) + 3))) 65536)
proof intro; close qed
