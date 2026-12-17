bench_floor:
0000  d65f03c0  ret

rows_push16:
0000  d37ff84b  lsl       x11, x2, #1
0004  9100096b  add       x11, x11, #0x2
0008  eb0b003f  cmp       x1, x11
000c  540000a3  b.lo      +0x20
0010  79400067  ldrh      w7, [x3]
0014  78227807  strh      w7, [x0, x2, lsl #1]
0018  91000440  add       x0, x2, #0x1
001c  14000002  b         +0x24
0020  aa0203e0  mov       x0, x2
0024  d65f03c0  ret

rows_get16:
0000  78627806  ldrh      w6, [x0, x2, lsl #1]
0004  79000066  strh      w6, [x3]
0008  d2800040  mov       x0, #0x2
000c  d65f03c0  ret

rows_set16:
0000  79400066  ldrh      w6, [x3]
0004  78227806  strh      w6, [x0, x2, lsl #1]
0008  d2800040  mov       x0, #0x2
000c  d65f03c0  ret

rows_push32:
0000  d37ef44b  lsl       x11, x2, #2
0004  9100116b  add       x11, x11, #0x4
0008  eb0b003f  cmp       x1, x11
000c  540000a3  b.lo      +0x20
0010  b9400067  ldr       w7, [x3]
0014  b8227807  str       w7, [x0, x2, lsl #2]
0018  91000440  add       x0, x2, #0x1
001c  14000002  b         +0x24
0020  aa0203e0  mov       x0, x2
0024  d65f03c0  ret

rows_get32:
0000  b8627806  ldr       w6, [x0, x2, lsl #2]
0004  b9000066  str       w6, [x3]
0008  d2800080  mov       x0, #0x4
000c  d65f03c0  ret

rows_set32:
0000  b9400066  ldr       w6, [x3]
0004  b8227806  str       w6, [x0, x2, lsl #2]
0008  d2800080  mov       x0, #0x4
000c  d65f03c0  ret
