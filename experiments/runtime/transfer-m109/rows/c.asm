bench_floor:
0000  d65f03c0  ret

rows_push16:
0000  cb020428  sub       x8, x1, x2, lsl #1
0004  f100091f  cmp       x8, #0x2
0008  54000083  b.lo      +0x18
000c  79400068  ldrh      w8, [x3]
0010  78227808  strh      w8, [x0, x2, lsl #1]
0014  91000442  add       x2, x2, #0x1
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret

rows_get16:
0000  78627808  ldrh      w8, [x0, x2, lsl #1]
0004  79000068  strh      w8, [x3]
0008  52800040  mov       w0, #0x2
000c  d65f03c0  ret

rows_set16:
0000  79400068  ldrh      w8, [x3]
0004  78227808  strh      w8, [x0, x2, lsl #1]
0008  52800040  mov       w0, #0x2
000c  d65f03c0  ret

rows_push32:
0000  cb020828  sub       x8, x1, x2, lsl #2
0004  f100111f  cmp       x8, #0x4
0008  54000083  b.lo      +0x18
000c  b9400068  ldr       w8, [x3]
0010  b8227808  str       w8, [x0, x2, lsl #2]
0014  91000442  add       x2, x2, #0x1
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret

rows_get32:
0000  b8627808  ldr       w8, [x0, x2, lsl #2]
0004  b9000068  str       w8, [x3]
0008  52800080  mov       w0, #0x4
000c  d65f03c0  ret

rows_set32:
0000  b9400068  ldr       w8, [x3]
0004  b8227808  str       w8, [x0, x2, lsl #2]
0008  52800080  mov       w0, #0x4
000c  d65f03c0  ret
