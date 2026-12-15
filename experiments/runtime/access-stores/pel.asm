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
0000  38226803  strb      w3, [x0, x2]
0004  9100084a  add       x10, x2, #0x2
0008  d348fc6b  lsr       x11, x3, #8
000c  382a680b  strb      w11, [x0, x10]
0010  91000c40  add       x0, x2, #0x3
0014  d65f03c0  ret

stores_header:
0000  d280008b  mov       x11, #0x4
0004  eb0b003f  cmp       x1, x11
0008  54000062  b.hs      +0x14
000c  d2800000  mov       x0, #0x0
0010  14000004  b         +0x20
0014  d2800005  mov       x5, #0x0
0018  b8256802  str       w2, [x0, x5]
001c  d2800080  mov       x0, #0x4
0020  d65f03c0  ret

stores_send16:
0000  5ac0046a  rev16     w10, w3
0004  7822680a  strh      w10, [x0, x2]
0008  91000840  add       x0, x2, #0x2
000c  d65f03c0  ret

stores_send32:
0000  5ac0086a  rev       w10, w3
0004  b822680a  str       w10, [x0, x2]
0008  91001040  add       x0, x2, #0x4
000c  d65f03c0  ret

stores_send64:
0000  dac00c6a  rev       x10, x3
0004  f822680a  str       x10, [x0, x2]
0008  91002040  add       x0, x2, #0x8
000c  d65f03c0  ret

stores_two:
0000  38226803  strb      w3, [x0, x2]
0004  9100044a  add       x10, x2, #0x1
0008  d348fc8b  lsr       x11, x4, #8
000c  382a680b  strb      w11, [x0, x10]
0010  91000840  add       x0, x2, #0x2
0014  d65f03c0  ret
