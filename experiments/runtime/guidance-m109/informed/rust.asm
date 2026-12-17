bench_floor:
0000  d65f03c0  ret

guidance_split:
0000  d65f03c0  ret

guidance_quotient:
0000  d2800000  mov       x0, #0x0
0004  d65f03c0  ret

guidance_ordered:
0000  d2800000  mov       x0, #0x0
0004  d65f03c0  ret

guidance_bucket:
0000  52800040  mov       w0, #0x2
0004  d65f03c0  ret

guidance_stride:
0000  8b000808  add       x8, x0, x0, lsl #2
0004  8b010108  add       x8, x8, x1
0008  91001d00  add       x0, x8, #0x7
000c  d65f03c0  ret

guidance_offset:
0000  1100f008  add       w8, w0, #0x3c
0004  92401508  and       x8, x8, #0x3f
0008  8b010100  add       x0, x8, x1
000c  d65f03c0  ret

guidance_select:
0000  f100005f  cmp       x2, #0x0
0004  9a800020  csel      x0, x1, x0, eq
0008  d65f03c0  ret

guidance_edge:
0000  92401c00  and       x0, x0, #0xff
0004  d65f03c0  ret

guidance_narrow:
0000  92401c00  and       x0, x0, #0xff
0004  d65f03c0  ret
