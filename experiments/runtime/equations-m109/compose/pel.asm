bench_floor:
0000  d65f03c0  ret

compose_pair_scale:
0000  8b01000a  add       x10, x0, x1
0004  9b027d40  mul       x0, x10, x2
0008  d65f03c0  ret

compose_row_at:
0000  9b020020  madd      x0, x1, x2, x0
0004  d65f03c0  ret

compose_blend:
0000  8b01000a  add       x10, x0, x1
0004  9b020d40  madd      x0, x10, x2, x3
0008  d65f03c0  ret

compose_remaining:
0000  8b02000b  add       x11, x0, x2
0004  cb0b0020  sub       x0, x1, x11
0008  d65f03c0  ret

compose_difference:
0000  8b02002a  add       x10, x1, x2
0004  cb000140  sub       x0, x10, x0
0008  d65f03c0  ret

compose_longest:
0000  eb01001f  cmp       x0, x1
0004  9a812000  csel      x0, x0, x1, hs
0008  d65f03c0  ret
