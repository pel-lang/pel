bench_floor:
0000  d65f03c0  ret

stores_emit16:
0000  78226803  strh      w3, [x0, x2]
0004  91000840  add       x0, x2, #0x2
0008  d65f03c0  ret

stores_emit32:
0000  b8226803  str       w3, [x0, x2]
0004  91001040  add       x0, x2, #0x4
0008  d65f03c0  ret

stores_emit64:
0000  f8226803  str       x3, [x0, x2]
0004  91002040  add       x0, x2, #0x8
0008  d65f03c0  ret

stores_gap:
0000  8b020008  add       x8, x0, x2
0004  39000103  strb      w3, [x8]
0008  d348fc69  lsr       x9, x3, #8
000c  39000909  strb      w9, [x8, #0x2]
0010  91000c40  add       x0, x2, #0x3
0014  d65f03c0  ret

stores_header:
0000  f100103f  cmp       x1, #0x4
0004  54000062  b.hs      +0x10
0008  d2800000  mov       x0, #0x0
000c  d65f03c0  ret
0010  b9000002  str       w2, [x0]
0014  52800080  mov       w0, #0x4
0018  d65f03c0  ret

stores_send16:
0000  5ac00868  rev       w8, w3
0004  53107d08  lsr       w8, w8, #16
0008  78226808  strh      w8, [x0, x2]
000c  91000840  add       x0, x2, #0x2
0010  d65f03c0  ret

stores_send32:
0000  5ac00868  rev       w8, w3
0004  b8226808  str       w8, [x0, x2]
0008  91001040  add       x0, x2, #0x4
000c  d65f03c0  ret

stores_send64:
0000  dac00c68  rev       x8, x3
0004  f8226808  str       x8, [x0, x2]
0008  91002040  add       x0, x2, #0x8
000c  d65f03c0  ret

stores_two:
0000  8b020008  add       x8, x0, x2
0004  39000103  strb      w3, [x8]
0008  d348fc89  lsr       x9, x4, #8
000c  39000509  strb      w9, [x8, #0x1]
0010  91000840  add       x0, x2, #0x2
0014  d65f03c0  ret
