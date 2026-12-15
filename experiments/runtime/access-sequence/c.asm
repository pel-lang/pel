bench_floor:
0000  d65f03c0  ret

sequence_append8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403e1  mov       x1, x4
0010  aa0203f3  mov       x19, x2
0014  cb020068  sub       x8, x3, x2
0018  eb05011f  cmp       x8, x5
001c  9a853114  csel      x20, x8, x5, lo
0020  8b020000  add       x0, x0, x2
0024  aa1403e2  mov       x2, x20
0028  9400008f  bl        memcpy.stub
002c  8b130280  add       x0, x20, x19
0030  a9417bfd  ldp       x29, x30, [sp, #0x10]
0034  a8c24ff4  ldp       x20, x19, [sp], #0x20
0038  d65f03c0  ret

sequence_append64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403e1  mov       x1, x4
0010  aa0203f3  mov       x19, x2
0014  cb020068  sub       x8, x3, x2
0018  eb05011f  cmp       x8, x5
001c  9a853114  csel      x20, x8, x5, lo
0020  8b020c00  add       x0, x0, x2, lsl #3
0024  d37df282  lsl       x2, x20, #3
0028  94000062  bl        memcpy.stub
002c  8b130280  add       x0, x20, x19
0030  a9417bfd  ldp       x29, x30, [sp, #0x10]
0034  a8c24ff4  ldp       x20, x19, [sp], #0x20
0038  d65f03c0  ret

sequence_fill8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403e1  mov       x1, x4
0010  aa0303f3  mov       x19, x3
0014  cb020068  sub       x8, x3, x2
0018  8b020000  add       x0, x0, x2
001c  aa0803e2  mov       x2, x8
0020  94000085  bl        memset.stub
0024  aa1303e0  mov       x0, x19
0028  a9417bfd  ldp       x29, x30, [sp, #0x10]
002c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0030  d65f03c0  ret

sequence_fill64:
0000  eb020068  subs      x8, x3, x2
0004  540002c9  b.ls      +0x5c
0008  f1001d1f  cmp       x8, #0x7
000c  54000068  b.hi      +0x18
0010  aa0203e9  mov       x9, x2
0014  1400000d  b         +0x48
0018  927df10a  and       x10, x8, #0xfffffffffffffff8
001c  8b020149  add       x9, x10, x2
0020  4e080c80  dup.2d    v0, x4
0024  8b020c0b  add       x11, x0, x2, lsl #3
0028  9100816b  add       x11, x11, #0x20
002c  aa0a03ec  mov       x12, x10
0030  ad3f0160  stp       q0, q0, [x11, #-0x20]
0034  ac820160  stp       q0, q0, [x11], #0x40
0038  f100218c  subs      x12, x12, #0x8
003c  54ffffa1  b.ne      +0x30
0040  eb0a011f  cmp       x8, x10
0044  540000c0  b.eq      +0x5c
0048  cb090068  sub       x8, x3, x9
004c  8b090c09  add       x9, x0, x9, lsl #3
0050  f8008524  str       x4, [x9], #0x8
0054  f1000508  subs      x8, x8, #0x1
0058  54ffffc1  b.ne      +0x50
005c  aa0303e0  mov       x0, x3
0060  d65f03c0  ret

sequence_replace8:
0000  eb02009f  cmp       x4, x2
0004  540000a8  b.hi      +0x18
0008  eb03009f  cmp       x4, x3
000c  54000062  b.hs      +0x18
0010  38246805  strb      w5, [x0, x4]
0014  91000482  add       x2, x4, #0x1
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret

sequence_replace64:
0000  eb02009f  cmp       x4, x2
0004  540000a8  b.hi      +0x18
0008  eb03009f  cmp       x4, x3
000c  54000062  b.hs      +0x18
0010  f8247805  str       x5, [x0, x4, lsl #3]
0014  91000482  add       x2, x4, #0x1
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret

sequence_strip8:
0000  b40000e2  cbz       x2, +0x1c
0004  d1000408  sub       x8, x0, #0x1
0008  38626909  ldrb      w9, [x8, x2]
000c  eb03013f  cmp       x9, x3
0010  54000061  b.ne      +0x1c
0014  f1000442  subs      x2, x2, #0x1
0018  54ffff81  b.ne      +0x8
001c  aa0203e0  mov       x0, x2
0020  d65f03c0  ret

sequence_strip64:
0000  b40000e2  cbz       x2, +0x1c
0004  d1002008  sub       x8, x0, #0x8
0008  f8627909  ldr       x9, [x8, x2, lsl #3]
000c  eb03013f  cmp       x9, x3
0010  54000061  b.ne      +0x1c
0014  f1000442  subs      x2, x2, #0x1
0018  54ffff81  b.ne      +0x8
001c  aa0203e0  mov       x0, x2
0020  d65f03c0  ret
