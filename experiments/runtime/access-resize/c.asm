bench_floor:
0000  d65f03c0  ret

resize_adjust8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0303f3  mov       x19, x3
0010  eb02007f  cmp       x3, x2
0014  540000c9  b.ls      +0x2c
0018  aa2203e8  mvn       x8, x2
001c  8b010108  add       x8, x8, x1
0020  eb13011f  cmp       x8, x19
0024  540000c2  b.hs      +0x3c
0028  aa0203f3  mov       x19, x2
002c  aa1303e0  mov       x0, x19
0030  a9417bfd  ldp       x29, x30, [sp, #0x10]
0034  a8c24ff4  ldp       x20, x19, [sp], #0x20
0038  d65f03c0  ret
003c  8b020008  add       x8, x0, x2
0040  aa0003e1  mov       x1, x0
0044  91000500  add       x0, x8, #0x1
0048  940000c1  bl        memcpy.stub
004c  aa1303e0  mov       x0, x19
0050  a9417bfd  ldp       x29, x30, [sp, #0x10]
0054  a8c24ff4  ldp       x20, x19, [sp], #0x20
0058  d65f03c0  ret

resize_adjust64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0303f3  mov       x19, x3
0010  eb02007f  cmp       x3, x2
0014  540000c9  b.ls      +0x2c
0018  aa2203e8  mvn       x8, x2
001c  8b010108  add       x8, x8, x1
0020  eb13011f  cmp       x8, x19
0024  540000c2  b.hs      +0x3c
0028  aa0203f3  mov       x19, x2
002c  aa1303e0  mov       x0, x19
0030  a9417bfd  ldp       x29, x30, [sp, #0x10]
0034  a8c24ff4  ldp       x20, x19, [sp], #0x20
0038  d65f03c0  ret
003c  d37df042  lsl       x2, x2, #3
0040  8b020008  add       x8, x0, x2
0044  aa0003e1  mov       x1, x0
0048  91002100  add       x0, x8, #0x8
004c  94000073  bl        memcpy.stub
0050  aa1303e0  mov       x0, x19
0054  a9417bfd  ldp       x29, x30, [sp, #0x10]
0058  a8c24ff4  ldp       x20, x19, [sp], #0x20
005c  d65f03c0  ret

resize_tail8:
0000  cb020028  sub       x8, x1, x2
0004  eb04011f  cmp       x8, x4
0008  9a843060  csel      x0, x3, x4, lo
000c  d65f03c0  ret

resize_tail64:
0000  cb020028  sub       x8, x1, x2
0004  eb04011f  cmp       x8, x4
0008  9a843060  csel      x0, x3, x4, lo
000c  d65f03c0  ret

resize_relocate8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403f3  mov       x19, x4
0010  8b020001  add       x1, x0, x2
0014  aa0303e2  mov       x2, x3
0018  940000b2  bl        memcpy.stub
001c  aa1303e0  mov       x0, x19
0020  a9417bfd  ldp       x29, x30, [sp, #0x10]
0024  a8c24ff4  ldp       x20, x19, [sp], #0x20
0028  d65f03c0  ret

resize_relocate64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403f3  mov       x19, x4
0010  8b020c01  add       x1, x0, x2, lsl #3
0014  d37df062  lsl       x2, x3, #3
0018  94000064  bl        memcpy.stub
001c  aa1303e0  mov       x0, x19
0020  a9417bfd  ldp       x29, x30, [sp, #0x10]
0024  a8c24ff4  ldp       x20, x19, [sp], #0x20
0028  d65f03c0  ret

resize_append8:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  91000454  add       x20, x2, #0x1
0014  aa2203e8  mvn       x8, x2
0018  8b010108  add       x8, x8, x1
001c  eb08029f  cmp       x20, x8
0020  54000108  b.hi      +0x40
0024  aa0303f3  mov       x19, x3
0028  8b020015  add       x21, x0, x2
002c  aa0003e1  mov       x1, x0
0030  910006a0  add       x0, x21, #0x1
0034  940000a0  bl        memcpy.stub
0038  38346ab3  strb      w19, [x21, x20]
003c  aa1403e2  mov       x2, x20
0040  aa0203e0  mov       x0, x2
0044  a9427bfd  ldp       x29, x30, [sp, #0x20]
0048  a9414ff4  ldp       x20, x19, [sp, #0x10]
004c  a8c357f6  ldp       x22, x21, [sp], #0x30
0050  d65f03c0  ret

resize_append64:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  91000454  add       x20, x2, #0x1
0014  aa2203e8  mvn       x8, x2
0018  8b010108  add       x8, x8, x1
001c  eb08029f  cmp       x20, x8
0020  54000128  b.hi      +0x44
0024  aa0303f3  mov       x19, x3
0028  d37df042  lsl       x2, x2, #3
002c  8b020015  add       x21, x0, x2
0030  aa0003e1  mov       x1, x0
0034  910022a0  add       x0, x21, #0x8
0038  94000051  bl        memcpy.stub
003c  f8347ab3  str       x19, [x21, x20, lsl #3]
0040  aa1403e2  mov       x2, x20
0044  aa0203e0  mov       x0, x2
0048  a9427bfd  ldp       x29, x30, [sp, #0x20]
004c  a9414ff4  ldp       x20, x19, [sp, #0x10]
0050  a8c357f6  ldp       x22, x21, [sp], #0x30
0054  d65f03c0  ret

resize_observe8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0003f3  mov       x19, x0
0010  91000454  add       x20, x2, #0x1
0014  aa2203e8  mvn       x8, x2
0018  8b010108  add       x8, x8, x1
001c  eb08029f  cmp       x20, x8
0020  540000c8  b.hi      +0x38
0024  8b020268  add       x8, x19, x2
0028  91000500  add       x0, x8, #0x1
002c  aa1303e1  mov       x1, x19
0030  9400008c  bl        memcpy.stub
0034  8b140273  add       x19, x19, x20
0038  39400260  ldrb      w0, [x19]
003c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0040  a8c24ff4  ldp       x20, x19, [sp], #0x20
0044  d65f03c0  ret

resize_observe64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0003f3  mov       x19, x0
0010  91000454  add       x20, x2, #0x1
0014  aa2203e8  mvn       x8, x2
0018  8b010108  add       x8, x8, x1
001c  eb08029f  cmp       x20, x8
0020  540000e8  b.hi      +0x3c
0024  d37df042  lsl       x2, x2, #3
0028  8b020268  add       x8, x19, x2
002c  91002100  add       x0, x8, #0x8
0030  aa1303e1  mov       x1, x19
0034  9400003c  bl        memcpy.stub
0038  8b140e73  add       x19, x19, x20, lsl #3
003c  f9400260  ldr       x0, [x19]
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  d65f03c0  ret
