bench_floor:
0000  d65f03c0  ret

propagate_consume:
0000  b4000104  cbz       x4, +0x20
0004  eb0200bf  cmp       x5, x2
0008  54000102  b.hs      +0x28
000c  39400068  ldrb      w8, [x3]
0010  38256808  strb      w8, [x0, x5]
0014  3900007f  strb      wzr, [x3]
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret
0020  92800000  mov       x0, #-0x1
0024  d65f03c0  ret
0028  aa0503e0  mov       x0, x5
002c  d65f03c0  ret

propagate_pair64:
0000  eb01005f  cmp       x2, x1
0004  54000061  b.ne      +0x10
0008  d2800000  mov       x0, #0x0
000c  d65f03c0  ret
0010  91000448  add       x8, x2, #0x1
0014  f8227803  str       x3, [x0, x2, lsl #3]
0018  eb01011f  cmp       x8, x1
001c  54000060  b.eq      +0x28
0020  91000845  add       x5, x2, #0x2
0024  f8287804  str       x4, [x0, x8, lsl #3]
0028  aa0503e0  mov       x0, x5
002c  d65f03c0  ret

propagate_pair8:
0000  eb01005f  cmp       x2, x1
0004  54000061  b.ne      +0x10
0008  d2800000  mov       x0, #0x0
000c  d65f03c0  ret
0010  91000448  add       x8, x2, #0x1
0014  38226803  strb      w3, [x0, x2]
0018  eb01011f  cmp       x8, x1
001c  54000060  b.eq      +0x28
0020  91000845  add       x5, x2, #0x2
0024  38286804  strb      w4, [x0, x8]
0028  aa0503e0  mov       x0, x5
002c  d65f03c0  ret
