bench_floor:
0000  d65f03c0  ret

vectors_push8:
0000  aa0003e8  mov       x8, x0
0004  f9400400  ldr       x0, [x0, #0x8]
0008  f9400909  ldr       x9, [x8, #0x10]
000c  eb09001f  cmp       x0, x9
0010  540000a2  b.hs      +0x24
0014  f9400109  ldr       x9, [x8]
0018  38206921  strb      w1, [x9, x0]
001c  91000400  add       x0, x0, #0x1
0020  f9000500  str       x0, [x8, #0x8]
0024  d65f03c0  ret

vectors_pop64:
0000  f9400409  ldr       x9, [x0, #0x8]
0004  b4000109  cbz       x9, +0x24
0008  aa0003e8  mov       x8, x0
000c  d1000520  sub       x0, x9, #0x1
0010  f9000500  str       x0, [x8, #0x8]
0014  f9400108  ldr       x8, [x8]
0018  f8607908  ldr       x8, [x8, x0, lsl #3]
001c  f9000028  str       x8, [x1]
0020  d65f03c0  ret
0024  d2800000  mov       x0, #0x0
0028  d65f03c0  ret

vectors_set8:
0000  aa0003e8  mov       x8, x0
0004  f9400400  ldr       x0, [x0, #0x8]
0008  eb00003f  cmp       x1, x0
000c  54000062  b.hs      +0x18
0010  f9400108  ldr       x8, [x8]
0014  38216902  strb      w2, [x8, x1]
0018  d65f03c0  ret

vectors_get64:
0000  aa0003e8  mov       x8, x0
0004  f9400400  ldr       x0, [x0, #0x8]
0008  eb00003f  cmp       x1, x0
000c  54000082  b.hs      +0x1c
0010  f9400108  ldr       x8, [x8]
0014  f8617908  ldr       x8, [x8, x1, lsl #3]
0018  f9000048  str       x8, [x2]
001c  d65f03c0  ret

vectors_extend8:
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
0030  9400009f  bl        memcpy.stub
0034  8b140273  add       x19, x19, x20
0038  f90006b3  str       x19, [x21, #0x8]
003c  aa1303e0  mov       x0, x19
0040  a9427bfd  ldp       x29, x30, [sp, #0x20]
0044  a9414ff4  ldp       x20, x19, [sp, #0x10]
0048  a8c357f6  ldp       x22, x21, [sp], #0x30
004c  d65f03c0  ret

vectors_extend64:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  a940a013  ldp       x19, x8, [x0, #0x8]
0014  cb130108  sub       x8, x8, x19
0018  eb08005f  cmp       x2, x8
001c  54000168  b.hi      +0x48
0020  f9400008  ldr       x8, [x0]
0024  8b130d08  add       x8, x8, x19, lsl #3
0028  d37df049  lsl       x9, x2, #3
002c  aa0003f4  mov       x20, x0
0030  aa0803e0  mov       x0, x8
0034  aa0203f5  mov       x21, x2
0038  aa0903e2  mov       x2, x9
003c  940000b3  bl        memcpy.stub
0040  8b150273  add       x19, x19, x21
0044  f9000693  str       x19, [x20, #0x8]
0048  aa1303e0  mov       x0, x19
004c  a9427bfd  ldp       x29, x30, [sp, #0x20]
0050  a9414ff4  ldp       x20, x19, [sp, #0x10]
0054  a8c357f6  ldp       x22, x21, [sp], #0x30
0058  d65f03c0  ret

vectors_reserve8:
0000  eb03009f  cmp       x4, x3
0004  54000389  b.ls      +0x74
0008  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
000c  a9014ff4  stp       x20, x19, [sp, #0x10]
0010  a9027bfd  stp       x29, x30, [sp, #0x20]
0014  910083fd  add       x29, sp, #0x20
0018  a940a408  ldp       x8, x9, [x0, #0x8]
001c  8b01006a  add       x10, x3, x1
0020  eb08015f  cmp       x10, x8
0024  9a880033  csel      x19, x1, x8, eq
0028  cb130128  sub       x8, x9, x19
002c  eb08009f  cmp       x4, x8
0030  540001c8  b.hi      +0x68
0034  eb01027f  cmp       x19, x1
0038  54000120  b.eq      +0x5c
003c  f9400008  ldr       x8, [x0]
0040  aa0003f4  mov       x20, x0
0044  8b130100  add       x0, x8, x19
0048  8b010101  add       x1, x8, x1
004c  aa0403f5  mov       x21, x4
0050  94000045  bl        memcpy.stub
0054  aa1403e0  mov       x0, x20
0058  aa1503e4  mov       x4, x21
005c  8b040268  add       x8, x19, x4
0060  f9000408  str       x8, [x0, #0x8]
0064  aa0403e3  mov       x3, x4
0068  a9427bfd  ldp       x29, x30, [sp, #0x20]
006c  a9414ff4  ldp       x20, x19, [sp, #0x10]
0070  a8c357f6  ldp       x22, x21, [sp], #0x30
0074  aa0303e0  mov       x0, x3
0078  d65f03c0  ret

vectors_reserve64:
0000  eb03009f  cmp       x4, x3
0004  540003c9  b.ls      +0x7c
0008  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
000c  a9014ff4  stp       x20, x19, [sp, #0x10]
0010  a9027bfd  stp       x29, x30, [sp, #0x20]
0014  910083fd  add       x29, sp, #0x20
0018  a940a408  ldp       x8, x9, [x0, #0x8]
001c  8b01006a  add       x10, x3, x1
0020  eb08015f  cmp       x10, x8
0024  9a880033  csel      x19, x1, x8, eq
0028  cb130128  sub       x8, x9, x19
002c  eb08009f  cmp       x4, x8
0030  54000208  b.hi      +0x70
0034  eb01027f  cmp       x19, x1
0038  54000160  b.eq      +0x64
003c  f9400008  ldr       x8, [x0]
0040  8b010d01  add       x1, x8, x1, lsl #3
0044  8b130d08  add       x8, x8, x19, lsl #3
0048  d37df042  lsl       x2, x2, #3
004c  aa0003f4  mov       x20, x0
0050  aa0803e0  mov       x0, x8
0054  aa0403f5  mov       x21, x4
0058  94000064  bl        memcpy.stub
005c  aa1403e0  mov       x0, x20
0060  aa1503e4  mov       x4, x21
0064  8b040268  add       x8, x19, x4
0068  f9000408  str       x8, [x0, #0x8]
006c  aa0403e3  mov       x3, x4
0070  a9427bfd  ldp       x29, x30, [sp, #0x20]
0074  a9414ff4  ldp       x20, x19, [sp, #0x10]
0078  a8c357f6  ldp       x22, x21, [sp], #0x30
007c  aa0303e0  mov       x0, x3
0080  d65f03c0  ret
