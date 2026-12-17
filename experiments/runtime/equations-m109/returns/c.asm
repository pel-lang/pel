bench_floor:
0000  d65f03c0  ret

returns_reduce:
0000  92401c00  and       x0, x0, #0xff
0004  d65f03c0  ret

returns_narrow:
0000  92401c00  and       x0, x0, #0xff
0004  d65f03c0  ret

returns_bucket:
0000  d2800000  mov       x0, #0x0
0004  d65f03c0  ret

returns_pair:
0000  92401c28  and       x8, x1, #0xff
0004  8b200100  add       x0, x8, w0, uxtb
0008  d65f03c0  ret
