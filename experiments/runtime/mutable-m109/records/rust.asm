bench_floor:
0000  d65f03c0  ret

records_read_stamp:
0000  8b020008  add       x8, x0, x2
0004  f9400500  ldr       x0, [x8, #0x8]
0008  d65f03c0  ret

records_write_stamp:
0000  8b020008  add       x8, x0, x2
0004  f9000503  str       x3, [x8, #0x8]
0008  91008040  add       x0, x2, #0x20
000c  d65f03c0  ret

records_read_sample:
0000  8b020008  add       x8, x0, x2
0004  8b030508  add       x8, x8, x3, lsl #1
0008  79402100  ldrh      w0, [x8, #0x10]
000c  d65f03c0  ret

records_write_sample:
0000  8b020008  add       x8, x0, x2
0004  8b030508  add       x8, x8, x3, lsl #1
0008  79002104  strh      w4, [x8, #0x10]
000c  91008040  add       x0, x2, #0x20
0010  d65f03c0  ret

records_read_count:
0000  8b020008  add       x8, x0, x2
0004  b8401108  ldur      w8, [x8, #0x1]
0008  5ac00900  rev       w0, w8
000c  d65f03c0  ret

records_write_count:
0000  8b020008  add       x8, x0, x2
0004  5ac00869  rev       w9, w3
0008  b8001109  stur      w9, [x8, #0x1]
000c  91001c40  add       x0, x2, #0x7
0010  d65f03c0  ret
