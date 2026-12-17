bench_floor:
0000  d65f03c0  ret

variants_count:
0000  8b020008  add       x8, x0, x2
0004  39400109  ldrb      w9, [x8]
0008  71001d3f  cmp       w9, #0x7
000c  54000061  b.ne      +0x18
0010  79400900  ldrh      w0, [x8, #0x4]
0014  d65f03c0  ret
0018  52a00020  mov       w0, #0x10000
001c  d65f03c0  ret

variants_select:
0000  8b020008  add       x8, x0, x2
0004  79000903  strh      w3, [x8, #0x4]
0008  528000e9  mov       w9, #0x7
000c  39000109  strb      w9, [x8]
0010  91002040  add       x0, x2, #0x8
0014  d65f03c0  ret

variants_set_count:
0000  8b020008  add       x8, x0, x2
0004  79000903  strh      w3, [x8, #0x4]
0008  91002040  add       x0, x2, #0x8
000c  d65f03c0  ret

variants_code:
0000  8b020008  add       x8, x0, x2
0004  8b030d08  add       x8, x8, x3, lsl #3
0008  38404d09  ldrb      w9, [x8, #0x4]!
000c  7103fd3f  cmp       w9, #0xff
0010  54000060  b.eq      +0x1c
0014  52802000  mov       w0, #0x100
0018  d65f03c0  ret
001c  8b040108  add       x8, x8, x4
0020  39401100  ldrb      w0, [x8, #0x4]
0024  d65f03c0  ret

variants_status:
0000  8b020008  add       x8, x0, x2
0004  39400109  ldrb      w9, [x8]
0008  7100093f  cmp       w9, #0x2
000c  540000a1  b.ne      +0x20
0010  39400509  ldrb      w9, [x8, #0x1]
0014  340000a9  cbz       w9, +0x28
0018  52802000  mov       w0, #0x100
001c  d65f03c0  ret
0020  52802020  mov       w0, #0x101
0024  d65f03c0  ret
0028  39401500  ldrb      w0, [x8, #0x5]
002c  d65f03c0  ret

variants_assign:
0000  8b020008  add       x8, x0, x2
0004  5ac00869  rev       w9, w3
0008  b8005109  stur      w9, [x8, #0x5]
000c  52800549  mov       w9, #0x2a
0010  39000509  strb      w9, [x8, #0x1]
0014  91002440  add       x0, x2, #0x9
0018  d65f03c0  ret
