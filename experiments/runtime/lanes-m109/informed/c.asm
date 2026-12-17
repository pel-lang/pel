bench_floor:
0000  d65f03c0  ret

probes_first_zero:
0000  aa0003e8  mov       x8, x0
0004  f100403f  cmp       x1, #0x10
0008  540001c3  b.lo      +0x40
000c  d2800000  mov       x0, #0x0
0010  927cec29  and       x9, x1, #0xfffffffffffffff0
0014  aa0103ea  mov       x10, x1
0018  3ce06900  ldr       q0, [x8, x0]
001c  6e31a800  uminv.16b b0, v0
0020  1e26000b  fmov      w11, s0
0024  3400010b  cbz       w11, +0x44
0028  91004000  add       x0, x0, #0x10
002c  d100414a  sub       x10, x10, #0x10
0030  f1003d5f  cmp       x10, #0xf
0034  54ffff28  b.hi      +0x18
0038  aa0903e0  mov       x0, x9
003c  14000002  b         +0x44
0040  d2800000  mov       x0, #0x0
0044  eb01001f  cmp       x0, x1
0048  540000e2  b.hs      +0x64
004c  38606909  ldrb      w9, [x8, x0]
0050  340000a9  cbz       w9, +0x64
0054  91000400  add       x0, x0, #0x1
0058  eb00003f  cmp       x1, x0
005c  54ffff81  b.ne      +0x4c
0060  aa0103e0  mov       x0, x1
0064  d65f03c0  ret

probes_common_prefix:
0000  eb03003f  cmp       x1, x3
0004  9a833029  csel      x9, x1, x3, lo
0008  f100413f  cmp       x9, #0x10
000c  54000203  b.lo      +0x4c
0010  d2800008  mov       x8, #0x0
0014  927ced2a  and       x10, x9, #0xfffffffffffffff0
0018  aa0903eb  mov       x11, x9
001c  3ce86800  ldr       q0, [x0, x8]
0020  3ce86841  ldr       q1, [x2, x8]
0024  6e218c00  cmeq.16b  v0, v0, v1
0028  6e31a800  uminv.16b b0, v0
002c  1e26000c  fmov      w12, s0
0030  3400010c  cbz       w12, +0x50
0034  91004108  add       x8, x8, #0x10
0038  d100416b  sub       x11, x11, #0x10
003c  f1003d7f  cmp       x11, #0xf
0040  54fffee8  b.hi      +0x1c
0044  aa0a03e8  mov       x8, x10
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
0000  eb020028  subs      x8, x1, x2
0004  54000249  b.ls      +0x4c
0008  f100411f  cmp       x8, #0x10
000c  54000123  b.lo      +0x30
0010  3ce26800  ldr       q0, [x0, x2]
0014  6e31a800  uminv.16b b0, v0
0018  1e260009  fmov      w9, s0
001c  340000a9  cbz       w9, +0x30
0020  91004042  add       x2, x2, #0x10
0024  d1004108  sub       x8, x8, #0x10
0028  f1003d1f  cmp       x8, #0xf
002c  54ffff28  b.hi      +0x10
0030  eb01005f  cmp       x2, x1
0034  54000102  b.hs      +0x54
0038  38626808  ldrb      w8, [x0, x2]
003c  340000c8  cbz       w8, +0x54
0040  91000442  add       x2, x2, #0x1
0044  eb02003f  cmp       x1, x2
0048  54ffff81  b.ne      +0x38
004c  aa0103e0  mov       x0, x1
0050  d65f03c0  ret
0054  aa0203e0  mov       x0, x2
0058  d65f03c0  ret

probes_common_nonzero:
0000  aa0003e8  mov       x8, x0
0004  d280000b  mov       x11, #0x0
0008  eb03003f  cmp       x1, x3
000c  9a833029  csel      x9, x1, x3, lo
0010  aa0903ea  mov       x10, x9
0014  aa0b03e0  mov       x0, x11
0018  f100414a  subs      x10, x10, #0x10
001c  54000123  b.lo      +0x40
0020  3ce06900  ldr       q0, [x8, x0]
0024  3ce06841  ldr       q1, [x2, x0]
0028  6e218c01  cmeq.16b  v1, v0, v1
002c  6e216c00  umin.16b  v0, v0, v1
0030  6e31a800  uminv.16b b0, v0
0034  1e26000c  fmov      w12, s0
0038  9100400b  add       x11, x0, #0x10
003c  35fffecc  cbnz      w12, +0x14
0040  eb09001f  cmp       x0, x9
0044  54000142  b.hs      +0x6c
0048  3860690a  ldrb      w10, [x8, x0]
004c  3400010a  cbz       w10, +0x6c
0050  3860684b  ldrb      w11, [x2, x0]
0054  6b0b015f  cmp       w10, w11
0058  540000a1  b.ne      +0x6c
005c  91000400  add       x0, x0, #0x1
0060  eb00013f  cmp       x9, x0
0064  54ffff21  b.ne      +0x48
0068  aa0903e0  mov       x0, x9
006c  d65f03c0  ret
