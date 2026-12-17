bench_floor:
0000  d65f03c0  ret

decisions_index:
0000  92401c08  and       x8, x0, #0xff
0004  eb01001f  cmp       x0, x1
0008  9a9f3100  csel      x0, x8, xzr, lo
000c  d65f03c0  ret

decisions_index_edge:
0000  92401c08  and       x8, x0, #0xff
0004  eb01001f  cmp       x0, x1
0008  9a9f3100  csel      x0, x8, xzr, lo
000c  d65f03c0  ret

decisions_within:
0000  eb01001f  cmp       x0, x1
0004  1a9f37e0  cset      w0, hs
0008  d65f03c0  ret

decisions_within_edge:
0000  eb01001f  cmp       x0, x1
0004  54000069  b.ls      +0x10
0008  52800020  mov       w0, #0x1
000c  d65f03c0  ret
0010  b4000061  cbz       x1, +0x1c
0014  9ac10800  udiv      x0, x0, x1
0018  d65f03c0  ret
001c  d2800000  mov       x0, #0x0
0020  d65f03c0  ret

decisions_sorted:
0000  eb01001f  cmp       x0, x1
0004  54000069  b.ls      +0x10
0008  52800020  mov       w0, #0x1
000c  d65f03c0  ret
0010  b4000062  cbz       x2, +0x1c
0014  9ac20800  udiv      x0, x0, x2
0018  d65f03c0  ret
001c  d2800000  mov       x0, #0x0
0020  d65f03c0  ret

decisions_clamped:
0000  eb01001f  cmp       x0, x1
0004  9a813008  csel      x8, x0, x1, lo
0008  92401d00  and       x0, x8, #0xff
000c  d65f03c0  ret

decisions_equal:
0000  92401c08  and       x8, x0, #0xff
0004  eb01001f  cmp       x0, x1
0008  9a9f0100  csel      x0, x8, xzr, eq
000c  d65f03c0  ret

decisions_lower:
0000  4b010008  sub       w8, w0, w1
0004  92401d08  and       x8, x8, #0xff
0008  eb01001f  cmp       x0, x1
000c  9a8833e0  csel      x0, xzr, x8, lo
0010  d65f03c0  ret

decisions_after:
0000  11001808  add       w8, w0, #0x6
0004  92401d08  and       x8, x8, #0xff
0008  d348fc09  lsr       x9, x0, #8
000c  eb01001f  cmp       x0, x1
0010  9a888120  csel      x0, x9, x8, hi
0014  d65f03c0  ret

decisions_nonzero:
0000  b4000061  cbz       x1, +0xc
0004  9ac10800  udiv      x0, x0, x1
0008  d65f03c0  ret
000c  d2800000  mov       x0, #0x0
0010  d65f03c0  ret

decisions_bucket:
0000  92401c08  and       x8, x0, #0xff
0004  eb01001f  cmp       x0, x1
0008  9a813100  csel      x0, x8, x1, lo
000c  d65f03c0  ret

decisions_bump:
0000  92401c08  and       x8, x0, #0xff
0004  eb01001f  cmp       x0, x1
0008  9a882400  csinc     x0, x0, x8, hs
000c  d65f03c0  ret

decisions_different:
0000  d348fc08  lsr       x8, x0, #8
0004  eb01001f  cmp       x0, x1
0008  9a9f0500  csinc     x0, x8, xzr, eq
000c  d65f03c0  ret

decisions_region:
0000  d348fc00  lsr       x0, x0, #8
0004  d65f03c0  ret

decisions_region_edge:
0000  d348fc00  lsr       x0, x0, #8
0004  d65f03c0  ret

decisions_fixed:
0000  91001c00  add       x0, x0, #0x7
0004  d65f03c0  ret
