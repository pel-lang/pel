bench_floor:
0000  d65f03c0  ret

handoff_push_all8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb020028  sub       x8, x1, x2
0014  eb04011f  cmp       x8, x4
0018  540000e3  b.lo      +0x34
001c  8b130000  add       x0, x0, x19
0020  aa0303e1  mov       x1, x3
0024  aa0403e2  mov       x2, x4
0028  aa0403f4  mov       x20, x4
002c  9400004a  bl        memcpy.stub
0030  8b130293  add       x19, x20, x19
0034  aa1303e0  mov       x0, x19
0038  a9417bfd  ldp       x29, x30, [sp, #0x10]
003c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0040  d65f03c0  ret

handoff_push_all64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb020028  sub       x8, x1, x2
0014  eb04011f  cmp       x8, x4
0018  540000e3  b.lo      +0x34
001c  d37df082  lsl       x2, x4, #3
0020  8b130c00  add       x0, x0, x19, lsl #3
0024  aa0303e1  mov       x1, x3
0028  aa0403f4  mov       x20, x4
002c  94000039  bl        memcpy.stub
0030  8b130293  add       x19, x20, x19
0034  aa1303e0  mov       x0, x19
0038  a9417bfd  ldp       x29, x30, [sp, #0x10]
003c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0040  d65f03c0  ret
