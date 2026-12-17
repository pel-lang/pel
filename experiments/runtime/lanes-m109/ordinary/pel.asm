bench_floor:
0000  d65f03c0  ret

probes_first_zero:
0000  d2800004  mov       x4, #0x0
0004  d280020d  mov       x13, #0x10
0008  eb0d003f  cmp       x1, x13
000c  54000143  b.lo      +0x34
0010  d100402c  sub       x12, x1, #0x10
0014  eb04019f  cmp       x12, x4
0018  540000e3  b.lo      +0x34
001c  3ce46800  ldr       q0, [x0, x4]
0020  6e31a800  uminv.16b b0, v0
0024  0e013c0d  umov.b    w13, v0[0]
0028  b400006d  cbz       x13, +0x34
002c  91004084  add       x4, x4, #0x10
0030  17fffff9  b         +0x14
0034  eb01009f  cmp       x4, x1
0038  540000a2  b.hs      +0x4c
003c  3864680a  ldrb      w10, [x0, x4]
0040  b400006a  cbz       x10, +0x4c
0044  91000484  add       x4, x4, #0x1
0048  17fffffb  b         +0x34
004c  aa0403e0  mov       x0, x4
0050  d65f03c0  ret

probes_common_prefix:
0000  d2800006  mov       x6, #0x0
0004  eb03003f  cmp       x1, x3
0008  9a81206c  csel      x12, x3, x1, hs
000c  d280020d  mov       x13, #0x10
0010  eb0d019f  cmp       x12, x13
0014  54000183  b.lo      +0x44
0018  d100418c  sub       x12, x12, #0x10
001c  eb06019f  cmp       x12, x6
0020  54000123  b.lo      +0x44
0024  3ce66800  ldr       q0, [x0, x6]
0028  3ce66841  ldr       q1, [x2, x6]
002c  6e218c00  cmeq.16b  v0, v0, v1
0030  6e31a800  uminv.16b b0, v0
0034  0e013c0d  umov.b    w13, v0[0]
0038  b400006d  cbz       x13, +0x44
003c  910040c6  add       x6, x6, #0x10
0040  17fffff7  b         +0x1c
0044  eb0100df  cmp       x6, x1
0048  54000122  b.hs      +0x6c
004c  eb0300df  cmp       x6, x3
0050  540000e2  b.hs      +0x6c
0054  3866680a  ldrb      w10, [x0, x6]
0058  3866684b  ldrb      w11, [x2, x6]
005c  eb0b015f  cmp       x10, x11
0060  54000061  b.ne      +0x6c
0064  910004c6  add       x6, x6, #0x1
0068  17fffff7  b         +0x44
006c  aa0603e0  mov       x0, x6
0070  d65f03c0  ret

probes_first_zero_from:
0000  eb01005f  cmp       x2, x1
0004  54000063  b.lo      +0x10
0008  aa0103e0  mov       x0, x1
000c  14000015  b         +0x60
0010  aa0203e5  mov       x5, x2
0014  d280020d  mov       x13, #0x10
0018  eb0d003f  cmp       x1, x13
001c  54000143  b.lo      +0x44
0020  d100402c  sub       x12, x1, #0x10
0024  eb05019f  cmp       x12, x5
0028  540000e3  b.lo      +0x44
002c  3ce56800  ldr       q0, [x0, x5]
0030  6e31a800  uminv.16b b0, v0
0034  0e013c0d  umov.b    w13, v0[0]
0038  b400006d  cbz       x13, +0x44
003c  910040a5  add       x5, x5, #0x10
0040  17fffff9  b         +0x24
0044  eb0100bf  cmp       x5, x1
0048  540000a2  b.hs      +0x5c
004c  3865680a  ldrb      w10, [x0, x5]
0050  b400006a  cbz       x10, +0x5c
0054  910004a5  add       x5, x5, #0x1
0058  17fffffb  b         +0x44
005c  aa0503e0  mov       x0, x5
0060  d65f03c0  ret

probes_common_nonzero:
0000  d2800006  mov       x6, #0x0
0004  eb03003f  cmp       x1, x3
0008  9a81206c  csel      x12, x3, x1, hs
000c  d280020d  mov       x13, #0x10
0010  eb0d019f  cmp       x12, x13
0014  540001a3  b.lo      +0x48
0018  d100418c  sub       x12, x12, #0x10
001c  eb06019f  cmp       x12, x6
0020  54000143  b.lo      +0x48
0024  3ce66800  ldr       q0, [x0, x6]
0028  3ce66841  ldr       q1, [x2, x6]
002c  6e218c05  cmeq.16b  v5, v0, v1
0030  6e256c06  umin.16b  v6, v0, v5
0034  6e31a8c0  uminv.16b b0, v6
0038  0e013c0d  umov.b    w13, v0[0]
003c  b400006d  cbz       x13, +0x48
0040  910040c6  add       x6, x6, #0x10
0044  17fffff6  b         +0x1c
0048  eb0100df  cmp       x6, x1
004c  54000162  b.hs      +0x78
0050  eb0300df  cmp       x6, x3
0054  54000122  b.hs      +0x78
0058  3866680a  ldrb      w10, [x0, x6]
005c  b40000ea  cbz       x10, +0x78
0060  3866680a  ldrb      w10, [x0, x6]
0064  3866684b  ldrb      w11, [x2, x6]
0068  eb0b015f  cmp       x10, x11
006c  54000061  b.ne      +0x78
0070  910004c6  add       x6, x6, #0x1
0074  17fffff5  b         +0x48
0078  aa0603e0  mov       x0, x6
007c  d65f03c0  ret
