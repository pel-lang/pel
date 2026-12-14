bench_floor:
0000  d65f03c0  ret

compose_blend:
0000  8b000028  add       x8, x1, x0
0004  9b020d00  madd      x0, x8, x2, x3
0008  d65f03c0  ret

compose_difference:
0000  cb000028  sub       x8, x1, x0
0004  8b020100  add       x0, x8, x2
0008  d65f03c0  ret

compose_longest:
0000  eb00003f  cmp       x1, x0
0004  9a808020  csel      x0, x1, x0, hi
0008  d65f03c0  ret

compose_pair_scale:
0000  8b000028  add       x8, x1, x0
0004  9b027d00  mul       x0, x8, x2
0008  d65f03c0  ret

compose_remaining:
0000  8b020008  add       x8, x0, x2
0004  cb080020  sub       x0, x1, x8
0008  d65f03c0  ret

compose_row_at:
0000  9b010040  madd      x0, x2, x1, x0
0004  d65f03c0  ret
