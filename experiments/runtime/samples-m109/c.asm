bench_floor:
0000  d65f03c0  ret

samples_get_code:
0000  8b020008  add       x8, x0, x2
0004  39c01d00  ldrsb     w0, [x8, #0x7]
0008  d65f03c0  ret

samples_set_code:
0000  8b020008  add       x8, x0, x2
0004  39001d03  strb      w3, [x8, #0x7]
0008  91003440  add       x0, x2, #0xd
000c  d65f03c0  ret

samples_wrap_code:
0000  8b020008  add       x8, x0, x2
0004  39001d03  strb      w3, [x8, #0x7]
0008  91003440  add       x0, x2, #0xd
000c  d65f03c0  ret

samples_get_temp:
0000  8b020008  add       x8, x0, x2
0004  78401108  ldurh     w8, [x8, #0x1]
0008  5ac00908  rev       w8, w8
000c  13107d00  asr       w0, w8, #16
0010  d65f03c0  ret

samples_set_temp:
0000  5ac00868  rev       w8, w3
0004  53107d08  lsr       w8, w8, #16
0008  8b020009  add       x9, x0, x2
000c  78001128  sturh     w8, [x9, #0x1]
0010  91003440  add       x0, x2, #0xd
0014  d65f03c0  ret

samples_wrap_temp:
0000  5ac00868  rev       w8, w3
0004  53107d08  lsr       w8, w8, #16
0008  8b020009  add       x9, x0, x2
000c  78001128  sturh     w8, [x9, #0x1]
0010  91003440  add       x0, x2, #0xd
0014  d65f03c0  ret

samples_get_delta:
0000  8b020008  add       x8, x0, x2
0004  b8403100  ldur      w0, [x8, #0x3]
0008  d65f03c0  ret

samples_set_delta:
0000  8b020008  add       x8, x0, x2
0004  b8003103  stur      w3, [x8, #0x3]
0008  91003440  add       x0, x2, #0xd
000c  d65f03c0  ret

samples_get_shift:
0000  8b020008  add       x8, x0, x2
0004  b9400908  ldr       w8, [x8, #0x8]
0008  5ac00900  rev       w0, w8
000c  d65f03c0  ret

samples_set_shift:
0000  5ac00868  rev       w8, w3
0004  8b020009  add       x9, x0, x2
0008  b9000928  str       w8, [x9, #0x8]
000c  91003440  add       x0, x2, #0xd
0010  d65f03c0  ret

samples_get_value:
0000  52800188  mov       w8, #0xc
0004  8b020009  add       x9, x0, x2
0008  9b082468  madd      x8, x3, x8, x9
000c  8b040508  add       x8, x8, x4, lsl #1
0010  79c00d00  ldrsh     w0, [x8, #0x6]
0014  d65f03c0  ret

samples_set_value:
0000  52800188  mov       w8, #0xc
0004  8b020009  add       x9, x0, x2
0008  9b082468  madd      x8, x3, x8, x9
000c  8b040508  add       x8, x8, x4, lsl #1
0010  79000d05  strh      w5, [x8, #0x6]
0014  91007040  add       x0, x2, #0x1c
0018  d65f03c0  ret

samples_get_tick:
0000  52800188  mov       w8, #0xc
0004  8b020009  add       x9, x0, x2
0008  9b082468  madd      x8, x3, x8, x9
000c  b9400d00  ldr       w0, [x8, #0xc]
0010  d65f03c0  ret

samples_set_tick:
0000  52800188  mov       w8, #0xc
0004  8b020009  add       x9, x0, x2
0008  9b082468  madd      x8, x3, x8, x9
000c  b9000d04  str       w4, [x8, #0xc]
0010  91007040  add       x0, x2, #0x1c
0014  d65f03c0  ret
