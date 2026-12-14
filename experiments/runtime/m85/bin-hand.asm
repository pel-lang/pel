bench_floor:
0000  d65f03c0  ret

bench_madd:
0000  9b010800  madd      x0, x0, x1, x2
0004  d65f03c0  ret

bench_smax:
0000  eb01001f  cmp       x0, x1
0004  9a81a000  csel      x0, x0, x1, ge
0008  d65f03c0  ret

bench_copy:
0000  d280010a  mov       x10, #0x8
0004  d2800005  mov       x5, #0x0
0008  eb0a003f  cmp       x1, x10
000c  54000143  b.lo      +0x34
0010  9aca0826  udiv      x6, x1, x10
0014  d2800004  mov       x4, #0x0
0018  eb06009f  cmp       x4, x6
001c  540000a2  b.hs      +0x30
0020  f864780b  ldr       x11, [x0, x4, lsl #3]
0024  f824784b  str       x11, [x2, x4, lsl #3]
0028  91000484  add       x4, x4, #0x1
002c  17fffffb  b         +0x18
0030  9b0a7cc5  mul       x5, x6, x10
0034  eb0100bf  cmp       x5, x1
0038  540000a2  b.hs      +0x4c
003c  3865680b  ldrb      w11, [x0, x5]
0040  3825684b  strb      w11, [x2, x5]
0044  910004a5  add       x5, x5, #0x1
0048  17fffffb  b         +0x34
004c  aa0103e0  mov       x0, x1
0050  d65f03c0  ret
