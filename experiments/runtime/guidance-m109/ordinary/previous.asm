bench_floor:
0000  d65f03c0  ret

guidance_split:
0000  d3401c00  ubfx      x0, x0, #0, #8
0004  d65f03c0  ret

guidance_quotient:
0000  9ac10800  udiv      x0, x0, x1
0004  d65f03c0  ret

guidance_ordered:
0000  9ac20800  udiv      x0, x0, x2
0004  d65f03c0  ret

guidance_bucket:
0000  d348fc00  lsr       x0, x0, #8
0004  d65f03c0  ret

guidance_stride:
0000  d28000ab  mov       x11, #0x5
0004  9b0b7c0a  mul       x10, x0, x11
0008  91001d4a  add       x10, x10, #0x7
000c  d340254a  ubfx      x10, x10, #0, #10
0010  8b010140  add       x0, x10, x1
0014  d65f03c0  ret

guidance_offset:
0000  d100100b  sub       x11, x0, #0x4
0004  d340156b  ubfx      x11, x11, #0, #6
0008  8b0b0020  add       x0, x1, x11
000c  d65f03c0  ret

guidance_select:
0000  aa0103e4  mov       x4, x1
0004  d280000a  mov       x10, #0x0
0008  eb02015f  cmp       x10, x2
000c  54000062  b.hs      +0x18
0010  aa0003e4  mov       x4, x0
0014  14000001  b         +0x18
0018  d3401080  ubfx      x0, x4, #0, #5
001c  d65f03c0  ret

guidance_edge:
0000  d3401c00  ubfx      x0, x0, #0, #8
0004  d65f03c0  ret

guidance_narrow:
0000  d3401c00  ubfx      x0, x0, #0, #8
0004  d65f03c0  ret
