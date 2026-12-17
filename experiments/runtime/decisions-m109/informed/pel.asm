bench_floor:
0000  d65f03c0  ret

decisions_index:
0000  eb01001f  cmp       x0, x1
0004  9a8023e0  csel      x0, xzr, x0, hs
0008  d65f03c0  ret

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
0004  9a9f37e0  cset      x0, hs
0008  d65f03c0  ret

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
0004  9a9f27e0  cset      x0, lo
0008  d65f03c0  ret

decisions_clamped:
0000  eb01001f  cmp       x0, x1
0004  9a802020  csel      x0, x1, x0, hs
0008  d65f03c0  ret

decisions_equal:
0000  eb01001f  cmp       x0, x1
0004  9a9f0000  csel      x0, x0, xzr, eq
0008  d65f03c0  ret

decisions_lower:
0000  cb01000a  sub       x10, x0, x1
0004  eb01001f  cmp       x0, x1
0008  9a9f2140  csel      x0, x10, xzr, hs
000c  d65f03c0  ret

decisions_after:
0000  9100180a  add       x10, x0, #0x6
0004  d348fc0b  lsr       x11, x0, #8
0008  eb00003f  cmp       x1, x0
000c  9a8b2140  csel      x0, x10, x11, hs
0010  d65f03c0  ret

decisions_nonzero:
0000  9ac10800  udiv      x0, x0, x1
0004  d65f03c0  ret

decisions_bucket:
0000  d65f03c0  ret

decisions_bump:
0000  eb01001f  cmp       x0, x1
0004  9a802400  cinc      x0, x0, lo
0008  d65f03c0  ret

decisions_different:
0000  eb01001f  cmp       x0, x1
0004  9a9f07e0  cset      x0, ne
0008  d65f03c0  ret

decisions_region:
0000  12800000  mov       w0, #-0x1
0004  d65f03c0  ret

decisions_region_edge:
0000  d348fc00  lsr       x0, x0, #8
0004  d65f03c0  ret

decisions_fixed:
0000  92a08f20  mov       x0, #-0x4790001
0004  d65f03c0  ret
