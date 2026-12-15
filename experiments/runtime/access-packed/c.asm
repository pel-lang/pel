bench_floor:
0000  d65f03c0  ret

packed_gapped:
0000  8b020008  add       x8, x0, x2
0004  39400109  ldrb      w9, [x8]
0008  39400908  ldrb      w8, [x8, #0x2]
000c  aa092100  orr       x0, x8, x9, lsl #8
0010  d65f03c0  ret

packed_leading16:
0000  f100083f  cmp       x1, #0x2
0004  54000062  b.hs      +0x10
0008  d2800000  mov       x0, #0x0
000c  d65f03c0  ret
0010  79400008  ldrh      w8, [x0]
0014  5ac00908  rev       w8, w8
0018  53107d00  lsr       w0, w8, #16
001c  d65f03c0  ret

packed_little16:
0000  78626800  ldrh      w0, [x0, x2]
0004  d65f03c0  ret

packed_little32:
0000  b8401000  ldur      w0, [x0, #0x1]
0004  d65f03c0  ret

packed_little64:
0000  f8626800  ldr       x0, [x0, x2]
0004  d65f03c0  ret

packed_network32:
0000  8b000028  add       x8, x1, x0
0004  b8401108  ldur      w8, [x8, #0x1]
0008  5ac00900  rev       w0, w8
000c  d65f03c0  ret

packed_network64:
0000  f8626808  ldr       x8, [x0, x2]
0004  dac00d00  rev       x0, x8
0008  d65f03c0  ret

packed_split:
0000  38646808  ldrb      w8, [x0, x4]
0004  8b040049  add       x9, x2, x4
0008  39400529  ldrb      w9, [x9, #0x1]
000c  aa092100  orr       x0, x8, x9, lsl #8
0010  d65f03c0  ret
