bench_floor:
0000  d65f03c0  ret

decisions_index:
0000  eb01001f  cmp       x0, x1
0004  54000062  b.hs      +0x10
0008  d3401c02  ubfx      x2, x0, #0, #8
000c  14000002  b         +0x14
0010  d2800002  mov       x2, #0x0
0014  aa0203e0  mov       x0, x2
0018  d65f03c0  ret

decisions_index_edge:
0000  eb01001f  cmp       x0, x1
0004  54000062  b.hs      +0x10
0008  d3401c02  ubfx      x2, x0, #0, #8
000c  14000002  b         +0x14
0010  d2800002  mov       x2, #0x0
0014  aa0203e0  mov       x0, x2
0018  d65f03c0  ret

decisions_within:
0000  eb01001f  cmp       x0, x1
0004  54000062  b.hs      +0x10
0008  9ac10802  udiv      x2, x0, x1
000c  14000002  b         +0x14
0010  d2800022  mov       x2, #0x1
0014  aa0203e0  mov       x0, x2
0018  d65f03c0  ret

decisions_within_edge:
0000  eb00003f  cmp       x1, x0
0004  54000063  b.lo      +0x10
0008  9ac10802  udiv      x2, x0, x1
000c  14000002  b         +0x14
0010  d2800022  mov       x2, #0x1
0014  aa0203e0  mov       x0, x2
0018  d65f03c0  ret

decisions_sorted:
0000  eb00003f  cmp       x1, x0
0004  54000063  b.lo      +0x10
0008  9ac20803  udiv      x3, x0, x2
000c  14000002  b         +0x14
0010  d2800023  mov       x3, #0x1
0014  aa0303e0  mov       x0, x3
0018  d65f03c0  ret

decisions_clamped:
0000  eb01001f  cmp       x0, x1
0004  54000062  b.hs      +0x10
0008  d3401c02  ubfx      x2, x0, #0, #8
000c  14000002  b         +0x14
0010  d3401c22  ubfx      x2, x1, #0, #8
0014  aa0203e0  mov       x0, x2
0018  d65f03c0  ret

decisions_equal:
0000  eb01001f  cmp       x0, x1
0004  54000061  b.ne      +0x10
0008  d3401c02  ubfx      x2, x0, #0, #8
000c  14000002  b         +0x14
0010  d2800002  mov       x2, #0x0
0014  aa0203e0  mov       x0, x2
0018  d65f03c0  ret

decisions_lower:
0000  eb01001f  cmp       x0, x1
0004  54000083  b.lo      +0x14
0008  cb01000a  sub       x10, x0, x1
000c  d3401d42  ubfx      x2, x10, #0, #8
0010  14000002  b         +0x18
0014  d2800002  mov       x2, #0x0
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret

decisions_after:
0000  eb00003f  cmp       x1, x0
0004  54000083  b.lo      +0x14
0008  9100180a  add       x10, x0, #0x6
000c  d3401d42  ubfx      x2, x10, #0, #8
0010  14000002  b         +0x18
0014  d348fc02  lsr       x2, x0, #8
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret

decisions_nonzero:
0000  d280000b  mov       x11, #0x0
0004  eb0b003f  cmp       x1, x11
0008  54000061  b.ne      +0x14
000c  d2800002  mov       x2, #0x0
0010  14000002  b         +0x18
0014  9ac10802  udiv      x2, x0, x1
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret

decisions_bucket:
0000  eb01001f  cmp       x0, x1
0004  54000062  b.hs      +0x10
0008  d3401c02  ubfx      x2, x0, #0, #8
000c  14000002  b         +0x14
0010  aa0103e2  mov       x2, x1
0014  aa0203e0  mov       x0, x2
0018  d65f03c0  ret

decisions_bump:
0000  eb01001f  cmp       x0, x1
0004  54000082  b.hs      +0x14
0008  d3401c0a  ubfx      x10, x0, #0, #8
000c  91000542  add       x2, x10, #0x1
0010  14000002  b         +0x18
0014  aa0003e2  mov       x2, x0
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret

decisions_different:
0000  eb01001f  cmp       x0, x1
0004  54000061  b.ne      +0x10
0008  d348fc02  lsr       x2, x0, #8
000c  14000002  b         +0x14
0010  d2800022  mov       x2, #0x1
0014  aa0203e0  mov       x0, x2
0018  d65f03c0  ret

decisions_region:
0000  d348fc00  lsr       x0, x0, #8
0004  d65f03c0  ret

decisions_region_edge:
0000  d348fc00  lsr       x0, x0, #8
0004  d65f03c0  ret

decisions_fixed:
0000  91001c00  add       x0, x0, #0x7
0004  d65f03c0  ret
