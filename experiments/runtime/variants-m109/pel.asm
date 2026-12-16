bench_floor:
0000  d65f03c0  ret

variants_count:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000029d  adr       x29, 0x10000194c
0010  3862680a  ldrb      w10, [x0, x2]
0014  d28000eb  mov       x11, #0x7
0018  eb0b015f  cmp       x10, x11
001c  54000101  b.ne      +0x3c
0020  9100104a  add       x10, x2, #0x4
0024  9100054b  add       x11, x10, #0x1
0028  386b680b  ldrb      w11, [x0, x11]
002c  d378dd6b  lsl       x11, x11, #8
0030  386a680a  ldrb      w10, [x0, x10]
0034  8b0a0163  add       x3, x11, x10
0038  14000004  b         +0x48
003c  d280020a  mov       x10, #0x10
0040  d282000b  mov       x11, #0x1000
0044  9b0b7d43  mul       x3, x10, x11
0048  aa0303e0  mov       x0, x3
004c  f94003fd  ldr       x29, [sp]
0050  f94007fe  ldr       x30, [sp, #0x8]
0054  910183ff  add       sp, sp, #0x60
0058  d65f03c0  ret

variants_select:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001dd  adr       x29, 0x100001994
0010  9100104a  add       x10, x2, #0x4
0014  382a6803  strb      w3, [x0, x10]
0018  9100054a  add       x10, x10, #0x1
001c  d348fc6b  lsr       x11, x3, #8
0020  382a680b  strb      w11, [x0, x10]
0024  d28000eb  mov       x11, #0x7
0028  3822680b  strb      w11, [x0, x2]
002c  91002044  add       x4, x2, #0x8
0030  aa0403e0  mov       x0, x4
0034  f94003fd  ldr       x29, [sp]
0038  f94007fe  ldr       x30, [sp, #0x8]
003c  910183ff  add       sp, sp, #0x60
0040  d65f03c0  ret

variants_set_count:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000019d  adr       x29, 0x1000019dc
0010  9100104a  add       x10, x2, #0x4
0014  382a6803  strb      w3, [x0, x10]
0018  9100054a  add       x10, x10, #0x1
001c  d348fc6b  lsr       x11, x3, #8
0020  382a680b  strb      w11, [x0, x10]
0024  91002044  add       x4, x2, #0x8
0028  aa0403e0  mov       x0, x4
002c  f94003fd  ldr       x29, [sp]
0030  f94007fe  ldr       x30, [sp, #0x8]
0034  910183ff  add       sp, sp, #0x60
0038  d65f03c0  ret

variants_code:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000029d  adr       x29, 0x1000018ec
0010  d37df06b  lsl       x11, x3, #3
0014  8b0b004a  add       x10, x2, x11
0018  9100114a  add       x10, x10, #0x4
001c  386a680a  ldrb      w10, [x0, x10]
0020  d2801feb  mov       x11, #0xff
0024  eb0b015f  cmp       x10, x11
0028  540000e1  b.ne      +0x44
002c  d37df06b  lsl       x11, x3, #3
0030  8b0b004a  add       x10, x2, x11
0034  8b04014a  add       x10, x10, x4
0038  9100214a  add       x10, x10, #0x8
003c  386a6805  ldrb      w5, [x0, x10]
0040  14000002  b         +0x48
0044  d2802005  mov       x5, #0x100
0048  aa0503e0  mov       x0, x5
004c  f94003fd  ldr       x29, [sp]
0050  f94007fe  ldr       x30, [sp, #0x8]
0054  910183ff  add       sp, sp, #0x60
0058  d65f03c0  ret

variants_status:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100002bd  adr       x29, 0x100001a40
0010  3862680a  ldrb      w10, [x0, x2]
0014  d280004b  mov       x11, #0x2
0018  eb0b015f  cmp       x10, x11
001c  54000060  b.eq      +0x28
0020  d2802023  mov       x3, #0x101
0024  1400000a  b         +0x4c
0028  9100044a  add       x10, x2, #0x1
002c  386a680a  ldrb      w10, [x0, x10]
0030  d280000b  mov       x11, #0x0
0034  eb0b015f  cmp       x10, x11
0038  54000060  b.eq      +0x44
003c  d2802003  mov       x3, #0x100
0040  14000003  b         +0x4c
0044  9100144a  add       x10, x2, #0x5
0048  386a6803  ldrb      w3, [x0, x10]
004c  aa0303e0  mov       x0, x3
0050  f94003fd  ldr       x29, [sp]
0054  f94007fe  ldr       x30, [sp, #0x8]
0058  910183ff  add       sp, sp, #0x60
005c  d65f03c0  ret

variants_assign:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100002bd  adr       x29, 0x100001890
0010  9100144a  add       x10, x2, #0x5
0014  d358fc6b  lsr       x11, x3, #24
0018  382a680b  strb      w11, [x0, x10]
001c  9100054b  add       x11, x10, #0x1
0020  d350fc6c  lsr       x12, x3, #16
0024  382b680c  strb      w12, [x0, x11]
0028  9100094b  add       x11, x10, #0x2
002c  d348fc6c  lsr       x12, x3, #8
0030  382b680c  strb      w12, [x0, x11]
0034  91000d4a  add       x10, x10, #0x3
0038  382a6803  strb      w3, [x0, x10]
003c  9100044a  add       x10, x2, #0x1
0040  d280054b  mov       x11, #0x2a
0044  382a680b  strb      w11, [x0, x10]
0048  91002444  add       x4, x2, #0x9
004c  aa0403e0  mov       x0, x4
0050  f94003fd  ldr       x29, [sp]
0054  f94007fe  ldr       x30, [sp, #0x8]
0058  910183ff  add       sp, sp, #0x60
005c  d65f03c0  ret
