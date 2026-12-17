bench_floor:
0000  d65f03c0  ret

returns_reduce:
0000  d3401c00  ubfx      x0, x0, #0, #8
0004  d65f03c0  ret

returns_narrow:
0000  d3401c00  ubfx      x0, x0, #0, #8
0004  d65f03c0  ret

returns_bucket:
0000  d2800000  mov       x0, #0x0
0004  d65f03c0  ret

returns_pair:
0000  d3401c0a  ubfx      x10, x0, #0, #8
0004  d3401c2b  ubfx      x11, x1, #0, #8
0008  8b0b0140  add       x0, x10, x11
000c  d65f03c0  ret
