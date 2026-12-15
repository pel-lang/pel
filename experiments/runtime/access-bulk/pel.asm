bench_floor:
0000  d65f03c0  ret

ranges_within8:
0000  eb03005f  cmp       x2, x3
0004  54000282  b.hs      +0x54
0008  aa0403e7  mov       x7, x4
000c  d280000a  mov       x10, #0x0
0010  eb07015f  cmp       x10, x7
0014  54000422  b.hs      +0x98
0018  d280010c  mov       x12, #0x8
001c  eb0c00ff  cmp       x7, x12
0020  540000e3  b.lo      +0x3c
0024  d10020e7  sub       x7, x7, #0x8
0028  8b07006a  add       x10, x3, x7
002c  8b07004b  add       x11, x2, x7
0030  f86b680b  ldr       x11, [x0, x11]
0034  f82a680b  str       x11, [x0, x10]
0038  17fffff5  b         +0xc
003c  d10004e7  sub       x7, x7, #0x1
0040  8b07006a  add       x10, x3, x7
0044  8b07004b  add       x11, x2, x7
0048  386b680b  ldrb      w11, [x0, x11]
004c  382a680b  strb      w11, [x0, x10]
0050  17ffffef  b         +0xc
0054  d2800008  mov       x8, #0x0
0058  eb04011f  cmp       x8, x4
005c  540001e2  b.hs      +0x98
0060  8b08006a  add       x10, x3, x8
0064  8b08004b  add       x11, x2, x8
0068  d280010c  mov       x12, #0x8
006c  cb08008d  sub       x13, x4, x8
0070  eb0c01bf  cmp       x13, x12
0074  540000a3  b.lo      +0x88
0078  f86b680b  ldr       x11, [x0, x11]
007c  f82a680b  str       x11, [x0, x10]
0080  91002108  add       x8, x8, #0x8
0084  17fffff5  b         +0x58
0088  386b680b  ldrb      w11, [x0, x11]
008c  382a680b  strb      w11, [x0, x10]
0090  91000508  add       x8, x8, #0x1
0094  17fffff1  b         +0x58
0098  aa0403e0  mov       x0, x4
009c  d65f03c0  ret

ranges_within64:
0000  eb03005f  cmp       x2, x3
0004  54000162  b.hs      +0x30
0008  aa0403e7  mov       x7, x4
000c  d280000a  mov       x10, #0x0
0010  eb07015f  cmp       x10, x7
0014  54000202  b.hs      +0x54
0018  d10004e7  sub       x7, x7, #0x1
001c  8b07006a  add       x10, x3, x7
0020  8b07004b  add       x11, x2, x7
0024  f86b780b  ldr       x11, [x0, x11, lsl #3]
0028  f82a780b  str       x11, [x0, x10, lsl #3]
002c  17fffff8  b         +0xc
0030  d2800008  mov       x8, #0x0
0034  eb04011f  cmp       x8, x4
0038  540000e2  b.hs      +0x54
003c  8b08006a  add       x10, x3, x8
0040  8b08004b  add       x11, x2, x8
0044  f86b780b  ldr       x11, [x0, x11, lsl #3]
0048  f82a780b  str       x11, [x0, x10, lsl #3]
004c  91000508  add       x8, x8, #0x1
0050  17fffff9  b         +0x34
0054  aa0403e0  mov       x0, x4
0058  d65f03c0  ret

ranges_from8:
0000  d2800008  mov       x8, #0x0
0004  eb06011f  cmp       x8, x6
0008  540001e2  b.hs      +0x44
000c  8b0800aa  add       x10, x5, x8
0010  8b08004b  add       x11, x2, x8
0014  d280010c  mov       x12, #0x8
0018  cb0800cd  sub       x13, x6, x8
001c  eb0c01bf  cmp       x13, x12
0020  540000a3  b.lo      +0x34
0024  f86b680b  ldr       x11, [x0, x11]
0028  f82a686b  str       x11, [x3, x10]
002c  91002108  add       x8, x8, #0x8
0030  17fffff5  b         +0x4
0034  386b680b  ldrb      w11, [x0, x11]
0038  382a686b  strb      w11, [x3, x10]
003c  91000508  add       x8, x8, #0x1
0040  17fffff1  b         +0x4
0044  aa0603e0  mov       x0, x6
0048  d65f03c0  ret

ranges_from64:
0000  d2800008  mov       x8, #0x0
0004  14000006  b         +0x1c
0008  8b0800aa  add       x10, x5, x8
000c  8b08004b  add       x11, x2, x8
0010  f86b780b  ldr       x11, [x0, x11, lsl #3]
0014  f82a786b  str       x11, [x3, x10, lsl #3]
0018  91000508  add       x8, x8, #0x1
001c  eb06011f  cmp       x8, x6
0020  54ffff43  b.lo      +0x8
0024  aa0603e0  mov       x0, x6
0028  d65f03c0  ret

ranges_fill8:
0000  d2800006  mov       x6, #0x0
0004  d3401c8d  ubfx      x13, x4, #0, #8
0008  b200c3eb  mov       x11, #0x101010101010101
000c  9b0b7dad  mul       x13, x13, x11
0010  d280010b  mov       x11, #0x8
0014  eb0300df  cmp       x6, x3
0018  54000162  b.hs      +0x44
001c  8b06004a  add       x10, x2, x6
0020  cb06006c  sub       x12, x3, x6
0024  eb0b019f  cmp       x12, x11
0028  54000083  b.lo      +0x38
002c  f82a680d  str       x13, [x0, x10]
0030  910020c6  add       x6, x6, #0x8
0034  17fffff8  b         +0x14
0038  382a6804  strb      w4, [x0, x10]
003c  910004c6  add       x6, x6, #0x1
0040  17fffff5  b         +0x14
0044  aa0303e0  mov       x0, x3
0048  d65f03c0  ret

ranges_fill64:
0000  d2800006  mov       x6, #0x0
0004  14000004  b         +0x14
0008  8b06004a  add       x10, x2, x6
000c  f82a7804  str       x4, [x0, x10, lsl #3]
0010  910004c6  add       x6, x6, #0x1
0014  eb0300df  cmp       x6, x3
0018  54ffff83  b.lo      +0x8
001c  aa0303e0  mov       x0, x3
0020  d65f03c0  ret
