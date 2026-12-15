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
0020  9400007f  bl        memmove.stub
0024  aa1303e0  mov       x0, x19
0028  a9417bfd  ldp       x29, x30, [sp, #0x10]
002c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0030  d65f03c0  ret

ranges_within64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403f3  mov       x19, x4
0010  8b030c08  add       x8, x0, x3, lsl #3
0014  d37df089  lsl       x9, x4, #3
0018  8b020c01  add       x1, x0, x2, lsl #3
001c  aa0803e0  mov       x0, x8
0020  aa0903e2  mov       x2, x9
0024  94000057  bl        memmove.stub
0028  aa1303e0  mov       x0, x19
002c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0030  a8c24ff4  ldp       x20, x19, [sp], #0x20
0034  d65f03c0  ret

ranges_from8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0603f3  mov       x19, x6
0010  aa0003e8  mov       x8, x0
0014  8b050060  add       x0, x3, x5
0018  8b020101  add       x1, x8, x2
001c  aa0603e2  mov       x2, x6
0020  94000089  bl        memcpy.stub
0024  aa1303e0  mov       x0, x19
0028  a9417bfd  ldp       x29, x30, [sp, #0x10]
002c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0030  d65f03c0  ret

ranges_from64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0603f3  mov       x19, x6
0010  8b050c68  add       x8, x3, x5, lsl #3
0014  d37df0c9  lsl       x9, x6, #3
0018  8b020c01  add       x1, x0, x2, lsl #3
001c  aa0803e0  mov       x0, x8
0020  aa0903e2  mov       x2, x9
0024  94000062  bl        memcpy.stub
0028  aa1303e0  mov       x0, x19
002c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0030  a8c24ff4  ldp       x20, x19, [sp], #0x20
0034  d65f03c0  ret

ranges_fill8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403e1  mov       x1, x4
0010  aa0303f3  mov       x19, x3
0014  8b020000  add       x0, x0, x2
0018  aa0303e2  mov       x2, x3
001c  94000076  bl        memset.stub
0020  aa1303e0  mov       x0, x19
0024  a9417bfd  ldp       x29, x30, [sp, #0x10]
0028  a8c24ff4  ldp       x20, x19, [sp], #0x20
002c  d65f03c0  ret

ranges_fill64:
0000  b40002e3  cbz       x3, +0x5c
0004  f1001c7f  cmp       x3, #0x7
0008  54000068  b.hi      +0x14
000c  d2800008  mov       x8, #0x0
0010  1400000c  b         +0x40
0014  927df068  and       x8, x3, #0xfffffffffffffff8
0018  4e080c80  dup.2d    v0, x4
001c  8b020c09  add       x9, x0, x2, lsl #3
0020  91008129  add       x9, x9, #0x20
0024  aa0803ea  mov       x10, x8
0028  ad3f0120  stp       q0, q0, [x9, #-0x20]
002c  ac820120  stp       q0, q0, [x9], #0x40
0030  f100214a  subs      x10, x10, #0x8
0034  54ffffa1  b.ne      +0x28
0038  eb03011f  cmp       x8, x3
003c  54000100  b.eq      +0x5c
0040  cb080069  sub       x9, x3, x8
0044  d37df108  lsl       x8, x8, #3
0048  8b020d08  add       x8, x8, x2, lsl #3
004c  8b080008  add       x8, x0, x8
0050  f8008504  str       x4, [x8], #0x8
0054  f1000529  subs      x9, x9, #0x1
0058  54ffffc1  b.ne      +0x50
005c  aa0303e0  mov       x0, x3
0060  d65f03c0  ret
