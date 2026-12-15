bench_floor:
0000  d65f03c0  ret

ranges_within8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403f3  mov       x19, x4
0010  aa0003e8  mov       x8, x0
0014  8b030000  add       x0, x0, x3
0018  8b020101  add       x1, x8, x2
001c  aa0403e2  mov       x2, x4
0020  9400003e  bl        memmove.stub
0024  aa1303e0  mov       x0, x19
0028  a9417bfd  ldp       x29, x30, [sp, #0x10]
002c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0030  d65f03c0  ret

ranges_within64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403f3  mov       x19, x4
0010  8b020c01  add       x1, x0, x2, lsl #3
0014  d37df082  lsl       x2, x4, #3
0018  8b030c00  add       x0, x0, x3, lsl #3
001c  9400004b  bl        memmove.stub
0020  aa1303e0  mov       x0, x19
0024  a9417bfd  ldp       x29, x30, [sp, #0x10]
0028  a8c24ff4  ldp       x20, x19, [sp], #0x20
002c  d65f03c0  ret

ranges_from8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0603f3  mov       x19, x6
0010  aa0003e8  mov       x8, x0
0014  8b050060  add       x0, x3, x5
0018  8b020101  add       x1, x8, x2
001c  aa0603e2  mov       x2, x6
0020  94000054  bl        memcpy.stub
0024  aa1303e0  mov       x0, x19
0028  a9417bfd  ldp       x29, x30, [sp, #0x10]
002c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0030  d65f03c0  ret

ranges_from64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0603f3  mov       x19, x6
0010  8b020c01  add       x1, x0, x2, lsl #3
0014  d37df0c2  lsl       x2, x6, #3
0018  8b050c60  add       x0, x3, x5, lsl #3
001c  94000061  bl        memcpy.stub
0020  aa1303e0  mov       x0, x19
0024  a9417bfd  ldp       x29, x30, [sp, #0x10]
0028  a8c24ff4  ldp       x20, x19, [sp], #0x20
002c  d65f03c0  ret

ranges_fill8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403e1  mov       x1, x4
0010  aa0303f3  mov       x19, x3
0014  8b020000  add       x0, x0, x2
0018  aa0303e2  mov       x2, x3
001c  94000073  bl        memset.stub
0020  aa1303e0  mov       x0, x19
0024  a9417bfd  ldp       x29, x30, [sp, #0x10]
0028  a8c24ff4  ldp       x20, x19, [sp], #0x20
002c  d65f03c0  ret

ranges_fill64:
0000  b4000303  cbz       x3, +0x60
0004  8b020c09  add       x9, x0, x2, lsl #3
0008  d37df06a  lsl       x10, x3, #3
000c  d100214b  sub       x11, x10, #0x8
0010  aa0903e8  mov       x8, x9
0014  f100e17f  cmp       x11, #0x38
0018  540001c3  b.lo      +0x50
001c  d343fd68  lsr       x8, x11, #3
0020  9100050b  add       x11, x8, #0x1
0024  927de96c  and       x12, x11, #0x3ffffffffffffff8
0028  8b0c0d28  add       x8, x9, x12, lsl #3
002c  4e080c80  dup.2d    v0, x4
0030  9100812d  add       x13, x9, #0x20
0034  927de96e  and       x14, x11, #0x3ffffffffffffff8
0038  ad3f01a0  stp       q0, q0, [x13, #-0x20]
003c  ac8201a0  stp       q0, q0, [x13], #0x40
0040  f10021ce  subs      x14, x14, #0x8
0044  54ffffa1  b.ne      +0x38
0048  eb0c017f  cmp       x11, x12
004c  540000a0  b.eq      +0x60
0050  8b0a0129  add       x9, x9, x10
0054  f8008504  str       x4, [x8], #0x8
0058  eb09011f  cmp       x8, x9
005c  54ffffc1  b.ne      +0x54
0060  aa0303e0  mov       x0, x3
0064  d65f03c0  ret
