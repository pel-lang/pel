bench_floor:
0000  d65f03c0  ret

probes_first_zero:
0000  aa0003e8  mov       x8, x0
0004  f100403f  cmp       x1, #0x10
0008  540001a3  b.lo      +0x3c
000c  d2800000  mov       x0, #0x0
0010  aa0103e9  mov       x9, x1
0014  3ce06900  ldr       q0, [x8, x0]
0018  6e31a800  uminv.16b b0, v0
001c  1e26000a  fmov      w10, s0
0020  3400010a  cbz       w10, +0x40
0024  91004000  add       x0, x0, #0x10
0028  d1004129  sub       x9, x9, #0x10
002c  f1003d3f  cmp       x9, #0xf
0030  54ffff28  b.hi      +0x14
0034  927cec20  and       x0, x1, #0xfffffffffffffff0
0038  14000002  b         +0x40
003c  d2800000  mov       x0, #0x0
0040  eb01001f  cmp       x0, x1
0044  540000e2  b.hs      +0x60
0048  38606909  ldrb      w9, [x8, x0]
004c  340000a9  cbz       w9, +0x60
0050  91000400  add       x0, x0, #0x1
0054  eb00003f  cmp       x1, x0
0058  54ffff81  b.ne      +0x48
005c  aa0103e0  mov       x0, x1
0060  d65f03c0  ret

probes_common_prefix:
0000  eb01007f  cmp       x3, x1
0004  9a813069  csel      x9, x3, x1, lo
0008  f100413f  cmp       x9, #0x10
000c  54000203  b.lo      +0x4c
0010  d2800008  mov       x8, #0x0
0014  aa0903ea  mov       x10, x9
0018  3ce86800  ldr       q0, [x0, x8]
001c  3ce86841  ldr       q1, [x2, x8]
0020  6e218c00  cmeq.16b  v0, v0, v1
0024  6e205800  mvn.16b   v0, v0
0028  6e30a800  umaxv.16b b0, v0
002c  1e26000b  fmov      w11, s0
0030  3700010b  tbnz      w11, #0x0, +0x50
0034  91004108  add       x8, x8, #0x10
0038  d100414a  sub       x10, x10, #0x10
003c  f1003d5f  cmp       x10, #0xf
0040  54fffec8  b.hi      +0x18
0044  927ced28  and       x8, x9, #0xfffffffffffffff0
0048  14000002  b         +0x50
004c  d2800008  mov       x8, #0x0
0050  eb09011f  cmp       x8, x9
0054  54000122  b.hs      +0x78
0058  3868680a  ldrb      w10, [x0, x8]
005c  3868684b  ldrb      w11, [x2, x8]
0060  6b0b015f  cmp       w10, w11
0064  540000a1  b.ne      +0x78
0068  91000508  add       x8, x8, #0x1
006c  eb08013f  cmp       x9, x8
0070  54ffff41  b.ne      +0x58
0074  aa0903e8  mov       x8, x9
0078  aa0803e0  mov       x0, x8
007c  d65f03c0  ret

probes_first_zero_from:
0000  aa0003e8  mov       x8, x0
0004  eb02003f  cmp       x1, x2
0008  9a823020  csel      x0, x1, x2, lo
000c  cb000029  sub       x9, x1, x0
0010  f100413f  cmp       x9, #0x10
0014  54000123  b.lo      +0x38
0018  3ce06900  ldr       q0, [x8, x0]
001c  6e31a800  uminv.16b b0, v0
0020  1e26000a  fmov      w10, s0
0024  340000aa  cbz       w10, +0x38
0028  91004000  add       x0, x0, #0x10
002c  d1004129  sub       x9, x9, #0x10
0030  f1003d3f  cmp       x9, #0xf
0034  54ffff28  b.hi      +0x18
0038  eb01001f  cmp       x0, x1
003c  540000e2  b.hs      +0x58
0040  38606909  ldrb      w9, [x8, x0]
0044  340000a9  cbz       w9, +0x58
0048  91000400  add       x0, x0, #0x1
004c  eb00003f  cmp       x1, x0
0050  54ffff81  b.ne      +0x40
0054  aa0103e0  mov       x0, x1
0058  d65f03c0  ret

probes_common_nonzero:
0000  aa0003e8  mov       x8, x0
0004  eb01007f  cmp       x3, x1
0008  9a813069  csel      x9, x3, x1, lo
000c  f100413f  cmp       x9, #0x10
0010  54000203  b.lo      +0x50
0014  d2800000  mov       x0, #0x0
0018  aa0903ea  mov       x10, x9
001c  3ce06900  ldr       q0, [x8, x0]
0020  3ce06841  ldr       q1, [x2, x0]
0024  6e218c01  cmeq.16b  v1, v0, v1
0028  6e216c00  umin.16b  v0, v0, v1
002c  6e31a800  uminv.16b b0, v0
0030  1e26000b  fmov      w11, s0
0034  3400010b  cbz       w11, +0x54
0038  91004000  add       x0, x0, #0x10
003c  d100414a  sub       x10, x10, #0x10
0040  f1003d5f  cmp       x10, #0xf
0044  54fffec8  b.hi      +0x1c
0048  927ced20  and       x0, x9, #0xfffffffffffffff0
004c  14000002  b         +0x54
0050  d2800000  mov       x0, #0x0
0054  eb09001f  cmp       x0, x9
0058  54000142  b.hs      +0x80
005c  3860690a  ldrb      w10, [x8, x0]
0060  3400010a  cbz       w10, +0x80
0064  3860684b  ldrb      w11, [x2, x0]
0068  6b0b015f  cmp       w10, w11
006c  540000a1  b.ne      +0x80
0070  91000400  add       x0, x0, #0x1
0074  eb00013f  cmp       x9, x0
0078  54ffff21  b.ne      +0x5c
007c  aa0903e0  mov       x0, x9
0080  d65f03c0  ret
