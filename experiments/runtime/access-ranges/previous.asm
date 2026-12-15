bench_floor:
0000  d65f03c0  ret

ranges_within8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000019fc
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  eb03005f  cmp       x2, x3
0038  54000162  b.hs      +0x64
003c  aa0403e7  mov       x7, x4
0040  d280000a  mov       x10, #0x0
0044  eb07015f  cmp       x10, x7
0048  54000202  b.hs      +0x88
004c  d10004e7  sub       x7, x7, #0x1
0050  8b07006a  add       x10, x3, x7
0054  8b07004b  add       x11, x2, x7
0058  386b680b  ldrb      w11, [x0, x11]
005c  382a680b  strb      w11, [x0, x10]
0060  17fffff8  b         +0x40
0064  d2800008  mov       x8, #0x0
0068  eb04011f  cmp       x8, x4
006c  540000e2  b.hs      +0x88
0070  8b08006a  add       x10, x3, x8
0074  8b08004b  add       x11, x2, x8
0078  386b680b  ldrb      w11, [x0, x11]
007c  382a680b  strb      w11, [x0, x10]
0080  91000508  add       x8, x8, #0x1
0084  17fffff9  b         +0x68
0088  aa0403e0  mov       x0, x4
008c  d65f03c0  ret

ranges_within64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000196c
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  eb03005f  cmp       x2, x3
0038  54000162  b.hs      +0x64
003c  aa0403e7  mov       x7, x4
0040  d280000a  mov       x10, #0x0
0044  eb07015f  cmp       x10, x7
0048  54000202  b.hs      +0x88
004c  d10004e7  sub       x7, x7, #0x1
0050  8b07006a  add       x10, x3, x7
0054  8b07004b  add       x11, x2, x7
0058  f86b780b  ldr       x11, [x0, x11, lsl #3]
005c  f82a780b  str       x11, [x0, x10, lsl #3]
0060  17fffff8  b         +0x40
0064  d2800008  mov       x8, #0x0
0068  eb04011f  cmp       x8, x4
006c  540000e2  b.hs      +0x88
0070  8b08006a  add       x10, x3, x8
0074  8b08004b  add       x11, x2, x8
0078  f86b780b  ldr       x11, [x0, x11, lsl #3]
007c  f82a780b  str       x11, [x0, x10, lsl #3]
0080  91000508  add       x8, x8, #0x1
0084  17fffff9  b         +0x68
0088  aa0403e0  mov       x0, x4
008c  d65f03c0  ret

ranges_from8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000190c
0010  d63f03a0  blr       x29
0014  aa0003e7  mov       x7, x0
0018  aa0703e0  mov       x0, x7
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d2800008  mov       x8, #0x0
0038  14000006  b         +0x50
003c  8b0800aa  add       x10, x5, x8
0040  8b08004b  add       x11, x2, x8
0044  386b680b  ldrb      w11, [x0, x11]
0048  382a686b  strb      w11, [x3, x10]
004c  91000508  add       x8, x8, #0x1
0050  eb06011f  cmp       x8, x6
0054  54ffff43  b.lo      +0x3c
0058  aa0603e0  mov       x0, x6
005c  d65f03c0  ret

ranges_from64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000018ac
0010  d63f03a0  blr       x29
0014  aa0003e7  mov       x7, x0
0018  aa0703e0  mov       x0, x7
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d2800008  mov       x8, #0x0
0038  14000006  b         +0x50
003c  8b0800aa  add       x10, x5, x8
0040  8b08004b  add       x11, x2, x8
0044  f86b780b  ldr       x11, [x0, x11, lsl #3]
0048  f82a786b  str       x11, [x3, x10, lsl #3]
004c  91000508  add       x8, x8, #0x1
0050  eb06011f  cmp       x8, x6
0054  54ffff43  b.lo      +0x3c
0058  aa0603e0  mov       x0, x6
005c  d65f03c0  ret

ranges_fill8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001bd  adr       x29, 0x100001850
0010  d280200b  mov       x11, #0x100
0014  9acb088c  udiv      x12, x4, x11
0018  9b0b7d8c  mul       x12, x12, x11
001c  cb0c0086  sub       x6, x4, x12
0020  aa0603e4  mov       x4, x6
0024  d63f03a0  blr       x29
0028  aa0003e5  mov       x5, x0
002c  aa0503e0  mov       x0, x5
0030  f94003fd  ldr       x29, [sp]
0034  f94007fe  ldr       x30, [sp, #0x8]
0038  910183ff  add       sp, sp, #0x60
003c  d65f03c0  ret
0040  14000001  b         +0x44
0044  14000001  b         +0x48
0048  d2800006  mov       x6, #0x0
004c  14000004  b         +0x5c
0050  8b06004a  add       x10, x2, x6
0054  382a6804  strb      w4, [x0, x10]
0058  910004c6  add       x6, x6, #0x1
005c  eb0300df  cmp       x6, x3
0060  54ffff83  b.lo      +0x50
0064  aa0303e0  mov       x0, x3
0068  d65f03c0  ret

ranges_fill64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000017dc
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d2800006  mov       x6, #0x0
0038  14000004  b         +0x48
003c  8b06004a  add       x10, x2, x6
0040  f82a7804  str       x4, [x0, x10, lsl #3]
0044  910004c6  add       x6, x6, #0x1
0048  eb0300df  cmp       x6, x3
004c  54ffff83  b.lo      +0x3c
0050  aa0303e0  mov       x0, x3
0054  d65f03c0  ret
