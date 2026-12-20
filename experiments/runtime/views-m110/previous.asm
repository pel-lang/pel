bench_floor:
0000  d65f03c0  ret

views_extract:
0000  8b03004b  add       x11, x2, x3
0004  cb02016b  sub       x11, x11, x2
0008  d100056b  sub       x11, x11, #0x1
000c  8b0b004a  add       x10, x2, x11
0010  386a6804  ldrb      w4, [x0, x10]
0014  aa0403e0  mov       x0, x4
0018  d65f03c0  ret

views_length:
0000  8b03004a  add       x10, x2, x3
0004  cb020140  sub       x0, x10, x2
0008  d65f03c0  ret

views_limit:
0000  d100046a  sub       x10, x3, #0x1
0004  386a6804  ldrb      w4, [x0, x10]
0008  aa0403e0  mov       x0, x4
000c  d65f03c0  ret

views_patch:
0000  38626806  ldrb      w6, [x0, x2]
0004  38226804  strb      w4, [x0, x2]
0008  aa0603e0  mov       x0, x6
000c  d65f03c0  ret

views_put16:
0000  91000445  add       x5, x2, #0x1
0004  38226803  strb      w3, [x0, x2]
0008  d348fc6b  lsr       x11, x3, #8
000c  3825680b  strb      w11, [x0, x5]
0010  91000840  add       x0, x2, #0x2
0014  d65f03c0  ret

views_replace:
0000  f8627805  ldr       x5, [x0, x2, lsl #3]
0004  f8227803  str       x3, [x0, x2, lsl #3]
0008  aa0503e0  mov       x0, x5
000c  d65f03c0  ret
