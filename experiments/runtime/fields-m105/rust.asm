bench_floor:
0000  d65f03c0  ret

fields_line_extend:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  a940a013  ldp       x19, x8, [x0, #0x8]
0014  cb130108  sub       x8, x8, x19
0018  eb08005f  cmp       x2, x8
001c  54000108  b.hi      +0x3c
0020  f9400008  ldr       x8, [x0]
0024  aa0003f5  mov       x21, x0
0028  8b130100  add       x0, x8, x19
002c  aa0203f4  mov       x20, x2
0030  9400003b  bl        memcpy.stub
0034  8b140273  add       x19, x19, x20
0038  f90006b3  str       x19, [x21, #0x8]
003c  aa1303e0  mov       x0, x19
0040  a9427bfd  ldp       x29, x30, [sp, #0x20]
0044  a9414ff4  ldp       x20, x19, [sp, #0x10]
0048  a8c357f6  ldp       x22, x21, [sp], #0x30
004c  d65f03c0  ret

fields_history_extend:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  a9412013  ldp       x19, x8, [x0, #0x10]
0014  cb130108  sub       x8, x8, x19
0018  eb08005f  cmp       x2, x8
001c  54000168  b.hi      +0x48
0020  f9400408  ldr       x8, [x0, #0x8]
0024  8b130d08  add       x8, x8, x19, lsl #3
0028  d37df049  lsl       x9, x2, #3
002c  aa0003f4  mov       x20, x0
0030  aa0803e0  mov       x0, x8
0034  aa0203f5  mov       x21, x2
0038  aa0903e2  mov       x2, x9
003c  9400004f  bl        memcpy.stub
0040  8b150273  add       x19, x19, x21
0044  f9000a93  str       x19, [x20, #0x10]
0048  aa1303e0  mov       x0, x19
004c  a9427bfd  ldp       x29, x30, [sp, #0x20]
0050  a9414ff4  ldp       x20, x19, [sp, #0x10]
0054  a8c357f6  ldp       x22, x21, [sp], #0x30
0058  d65f03c0  ret
