bench_floor:
0000  d65f03c0  ret

views_extract:
0000  8b020008  add       x8, x0, x2
0004  8b030108  add       x8, x8, x3
0008  385ff100  ldurb     w0, [x8, #-0x1]
000c  d65f03c0  ret

views_length:
0000  aa0303e0  mov       x0, x3
0004  d65f03c0  ret

views_limit:
0000  8b030008  add       x8, x0, x3
0004  385ff100  ldurb     w0, [x8, #-0x1]
0008  d65f03c0  ret

views_patch:
0000  38626808  ldrb      w8, [x0, x2]
0004  38226804  strb      w4, [x0, x2]
0008  aa0803e0  mov       x0, x8
000c  d65f03c0  ret

views_put16:
0000  78226803  strh      w3, [x0, x2]
0004  91000840  add       x0, x2, #0x2
0008  d65f03c0  ret

views_replace:
0000  f8627808  ldr       x8, [x0, x2, lsl #3]
0004  f8227803  str       x3, [x0, x2, lsl #3]
0008  aa0803e0  mov       x0, x8
000c  d65f03c0  ret
