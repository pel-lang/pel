bench_floor:
0000  d65f03c0  ret

handoff_push_all8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  eb020028  subs      x8, x1, x2
0014  54000123  b.lo      +0x38
0018  eb08009f  cmp       x4, x8
001c  540000e8  b.hi      +0x38
0020  8b130000  add       x0, x0, x19
0024  aa0303e1  mov       x1, x3
0028  aa0403e2  mov       x2, x4
002c  aa0403f4  mov       x20, x4
0030  94000039  bl        memcpy.stub
0034  8b130293  add       x19, x20, x19
0038  aa1303e0  mov       x0, x19
003c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0040  a8c24ff4  ldp       x20, x19, [sp], #0x20
0044  d65f03c0  ret

handoff_push_all64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  eb020028  subs      x8, x1, x2
0014  54000123  b.lo      +0x38
0018  eb08009f  cmp       x4, x8
001c  540000e8  b.hi      +0x38
0020  d37df082  lsl       x2, x4, #3
0024  8b130c00  add       x0, x0, x19, lsl #3
0028  aa0303e1  mov       x1, x3
002c  aa0403f4  mov       x20, x4
0030  9400004b  bl        memcpy.stub
0034  8b130293  add       x19, x20, x19
0038  aa1303e0  mov       x0, x19
003c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0040  a8c24ff4  ldp       x20, x19, [sp], #0x20
0044  d65f03c0  ret
