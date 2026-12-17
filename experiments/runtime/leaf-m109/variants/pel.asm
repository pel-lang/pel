bench_floor:
0000  d65f03c0  ret

variants_count:
0000  3862680a  ldrb      w10, [x0, x2]
0004  d28000eb  mov       x11, #0x7
0008  eb0b015f  cmp       x10, x11
000c  54000101  b.ne      +0x2c
0010  9100104a  add       x10, x2, #0x4
0014  9100054b  add       x11, x10, #0x1
0018  386b680b  ldrb      w11, [x0, x11]
001c  d378dd6b  lsl       x11, x11, #8
0020  386a680a  ldrb      w10, [x0, x10]
0024  8b0a0163  add       x3, x11, x10
0028  14000004  b         +0x38
002c  d280020a  mov       x10, #0x10
0030  d282000b  mov       x11, #0x1000
0034  9b0b7d43  mul       x3, x10, x11
0038  aa0303e0  mov       x0, x3
003c  d65f03c0  ret

variants_select:
0000  9100104a  add       x10, x2, #0x4
0004  382a6803  strb      w3, [x0, x10]
0008  9100054a  add       x10, x10, #0x1
000c  d348fc6b  lsr       x11, x3, #8
0010  382a680b  strb      w11, [x0, x10]
0014  d28000eb  mov       x11, #0x7
0018  3822680b  strb      w11, [x0, x2]
001c  91002044  add       x4, x2, #0x8
0020  aa0403e0  mov       x0, x4
0024  d65f03c0  ret

variants_set_count:
0000  9100104a  add       x10, x2, #0x4
0004  382a6803  strb      w3, [x0, x10]
0008  9100054a  add       x10, x10, #0x1
000c  d348fc6b  lsr       x11, x3, #8
0010  382a680b  strb      w11, [x0, x10]
0014  91002044  add       x4, x2, #0x8
0018  aa0403e0  mov       x0, x4
001c  d65f03c0  ret

variants_code:
0000  d37df06b  lsl       x11, x3, #3
0004  8b0b004a  add       x10, x2, x11
0008  9100114a  add       x10, x10, #0x4
000c  386a680a  ldrb      w10, [x0, x10]
0010  d2801feb  mov       x11, #0xff
0014  eb0b015f  cmp       x10, x11
0018  540000e1  b.ne      +0x34
001c  d37df06b  lsl       x11, x3, #3
0020  8b0b004a  add       x10, x2, x11
0024  8b04014a  add       x10, x10, x4
0028  9100214a  add       x10, x10, #0x8
002c  386a6805  ldrb      w5, [x0, x10]
0030  14000002  b         +0x38
0034  d2802005  mov       x5, #0x100
0038  aa0503e0  mov       x0, x5
003c  d65f03c0  ret

variants_status:
0000  3862680a  ldrb      w10, [x0, x2]
0004  d280004b  mov       x11, #0x2
0008  eb0b015f  cmp       x10, x11
000c  54000060  b.eq      +0x18
0010  d2802023  mov       x3, #0x101
0014  1400000a  b         +0x3c
0018  9100044a  add       x10, x2, #0x1
001c  386a680a  ldrb      w10, [x0, x10]
0020  d280000b  mov       x11, #0x0
0024  eb0b015f  cmp       x10, x11
0028  54000060  b.eq      +0x34
002c  d2802003  mov       x3, #0x100
0030  14000003  b         +0x3c
0034  9100144a  add       x10, x2, #0x5
0038  386a6803  ldrb      w3, [x0, x10]
003c  aa0303e0  mov       x0, x3
0040  d65f03c0  ret

variants_assign:
0000  9100144a  add       x10, x2, #0x5
0004  d358fc6b  lsr       x11, x3, #24
0008  382a680b  strb      w11, [x0, x10]
000c  9100054b  add       x11, x10, #0x1
0010  d350fc6c  lsr       x12, x3, #16
0014  382b680c  strb      w12, [x0, x11]
0018  9100094b  add       x11, x10, #0x2
001c  d348fc6c  lsr       x12, x3, #8
0020  382b680c  strb      w12, [x0, x11]
0024  91000d4a  add       x10, x10, #0x3
0028  382a6803  strb      w3, [x0, x10]
002c  9100044a  add       x10, x2, #0x1
0030  d280054b  mov       x11, #0x2a
0034  382a680b  strb      w11, [x0, x10]
0038  91002444  add       x4, x2, #0x9
003c  aa0403e0  mov       x0, x4
0040  d65f03c0  ret
