bench_floor:
0000  d65f03c0  ret

reserve_append8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb020028  sub       x8, x1, x2
0014  eb05011f  cmp       x8, x5
0018  9a853114  csel      x20, x8, x5, lo
001c  8b020000  add       x0, x0, x2
0020  aa0403e1  mov       x1, x4
0024  aa1403e2  mov       x2, x20
0028  940000ad  bl        memcpy.stub
002c  8b130280  add       x0, x20, x19
0030  a9417bfd  ldp       x29, x30, [sp, #0x10]
0034  a8c24ff4  ldp       x20, x19, [sp], #0x20
0038  d65f03c0  ret

reserve_append64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb020028  sub       x8, x1, x2
0014  eb05011f  cmp       x8, x5
0018  9a853114  csel      x20, x8, x5, lo
001c  8b020c00  add       x0, x0, x2, lsl #3
0020  d37df282  lsl       x2, x20, #3
0024  aa0403e1  mov       x1, x4
0028  940000bc  bl        memcpy.stub
002c  8b130280  add       x0, x20, x19
0030  a9417bfd  ldp       x29, x30, [sp, #0x10]
0034  a8c24ff4  ldp       x20, x19, [sp], #0x20
0038  d65f03c0  ret

reserve_extend8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0503e1  mov       x1, x5
0010  aa0403f3  mov       x19, x4
0014  cb020088  sub       x8, x4, x2
0018  8b020000  add       x0, x0, x2
001c  aa0803e2  mov       x2, x8
0020  94000085  bl        memset.stub
0024  aa1303e0  mov       x0, x19
0028  a9417bfd  ldp       x29, x30, [sp, #0x10]
002c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0030  d65f03c0  ret

reserve_extend64:
0000  eb020088  subs      x8, x4, x2
0004  54000360  b.eq      +0x70
0008  8b020c09  add       x9, x0, x2, lsl #3
000c  d37df08a  lsl       x10, x4, #3
0010  d37df04d  lsl       x13, x2, #3
0014  cb0d014a  sub       x10, x10, x13
0018  d100214b  sub       x11, x10, #0x8
001c  aa0903ea  mov       x10, x9
0020  f100e17f  cmp       x11, #0x38
0024  540001e3  b.lo      +0x60
0028  d343fd6a  lsr       x10, x11, #3
002c  9100054b  add       x11, x10, #0x1
0030  927de96c  and       x12, x11, #0x3ffffffffffffff8
0034  8b0c0d2a  add       x10, x9, x12, lsl #3
0038  4e080ca0  dup.2d    v0, x5
003c  8b0001ad  add       x13, x13, x0
0040  910081ad  add       x13, x13, #0x20
0044  927de96e  and       x14, x11, #0x3ffffffffffffff8
0048  ad3f01a0  stp       q0, q0, [x13, #-0x20]
004c  ac8201a0  stp       q0, q0, [x13], #0x40
0050  f10021ce  subs      x14, x14, #0x8
0054  54ffffa1  b.ne      +0x48
0058  eb0c017f  cmp       x11, x12
005c  540000a0  b.eq      +0x70
0060  8b080d28  add       x8, x9, x8, lsl #3
0064  f8008545  str       x5, [x10], #0x8
0068  eb08015f  cmp       x10, x8
006c  54ffffc1  b.ne      +0x64
0070  aa0403e0  mov       x0, x4
0074  d65f03c0  ret

reserve_insert8:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  aa0503f3  mov       x19, x5
0014  aa0203f4  mov       x20, x2
0018  aa0003e1  mov       x1, x0
001c  8b030008  add       x8, x0, x3
0020  91000515  add       x21, x8, #0x1
0024  aa1503e0  mov       x0, x21
0028  94000060  bl        memcpy.stub
002c  38346ab3  strb      w19, [x21, x20]
0030  91000680  add       x0, x20, #0x1
0034  a9427bfd  ldp       x29, x30, [sp, #0x20]
0038  a9414ff4  ldp       x20, x19, [sp, #0x10]
003c  a8c357f6  ldp       x22, x21, [sp], #0x30
0040  d65f03c0  ret

reserve_insert64:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  aa0503f3  mov       x19, x5
0014  aa0203f4  mov       x20, x2
0018  aa0003e1  mov       x1, x0
001c  8b030c08  add       x8, x0, x3, lsl #3
0020  91002115  add       x21, x8, #0x8
0024  d37df056  lsl       x22, x2, #3
0028  aa1503e0  mov       x0, x21
002c  aa1603e2  mov       x2, x22
0030  94000071  bl        memcpy.stub
0034  f8366ab3  str       x19, [x21, x22]
0038  91000680  add       x0, x20, #0x1
003c  a9427bfd  ldp       x29, x30, [sp, #0x20]
0040  a9414ff4  ldp       x20, x19, [sp, #0x10]
0044  a8c357f6  ldp       x22, x21, [sp], #0x30
0048  d65f03c0  ret

reserve_reserve8:
0000  eb03009f  cmp       x4, x3
0004  540001e9  b.ls      +0x40
0008  91000468  add       x8, x3, #0x1
000c  cb080029  sub       x9, x1, x8
0010  eb09009f  cmp       x4, x9
0014  54000168  b.hi      +0x40
0018  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
001c  a9017bfd  stp       x29, x30, [sp, #0x10]
0020  910043fd  add       x29, sp, #0x10
0024  aa0003e1  mov       x1, x0
0028  8b080000  add       x0, x0, x8
002c  aa0403f3  mov       x19, x4
0030  94000039  bl        memcpy.stub
0034  aa1303e3  mov       x3, x19
0038  a9417bfd  ldp       x29, x30, [sp, #0x10]
003c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0040  aa0303e0  mov       x0, x3
0044  d65f03c0  ret

reserve_reserve64:
0000  eb03009f  cmp       x4, x3
0004  54000229  b.ls      +0x48
0008  91000468  add       x8, x3, #0x1
000c  cb080029  sub       x9, x1, x8
0010  eb09009f  cmp       x4, x9
0014  540001a8  b.hi      +0x48
0018  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
001c  a9017bfd  stp       x29, x30, [sp, #0x10]
0020  910043fd  add       x29, sp, #0x10
0024  d37df042  lsl       x2, x2, #3
0028  8b080c08  add       x8, x0, x8, lsl #3
002c  aa0003e1  mov       x1, x0
0030  aa0803e0  mov       x0, x8
0034  aa0403f3  mov       x19, x4
0038  9400004b  bl        memcpy.stub
003c  aa1303e3  mov       x3, x19
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  aa0303e0  mov       x0, x3
004c  d65f03c0  ret
