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
0028  940000b7  bl        memcpy.stub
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
0028  94000078  bl        memcpy.stub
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
0020  940000ad  bl        memset.stub
0024  aa1303e0  mov       x0, x19
0028  a9417bfd  ldp       x29, x30, [sp, #0x10]
002c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0030  d65f03c0  ret

reserve_extend64:
0000  eb020088  subs      x8, x4, x2
0004  540002c9  b.ls      +0x5c
0008  f1001d1f  cmp       x8, #0x7
000c  54000068  b.hi      +0x18
0010  aa0203e9  mov       x9, x2
0014  1400000d  b         +0x48
0018  927df10a  and       x10, x8, #0xfffffffffffffff8
001c  8b020149  add       x9, x10, x2
0020  4e080ca0  dup.2d    v0, x5
0024  8b020c0b  add       x11, x0, x2, lsl #3
0028  9100816b  add       x11, x11, #0x20
002c  aa0a03ec  mov       x12, x10
0030  ad3f0160  stp       q0, q0, [x11, #-0x20]
0034  ac820160  stp       q0, q0, [x11], #0x40
0038  f100218c  subs      x12, x12, #0x8
003c  54ffffa1  b.ne      +0x30
0040  eb0a011f  cmp       x8, x10
0044  540000c0  b.eq      +0x5c
0048  cb090088  sub       x8, x4, x9
004c  8b090c09  add       x9, x0, x9, lsl #3
0050  f8008525  str       x5, [x9], #0x8
0054  f1000508  subs      x8, x8, #0x1
0058  54ffffc1  b.ne      +0x50
005c  aa0403e0  mov       x0, x4
0060  d65f03c0  ret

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
0028  9400009b  bl        memcpy.stub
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
0030  9400004e  bl        memcpy.stub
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
0010  eb04013f  cmp       x9, x4
0014  54000163  b.lo      +0x40
0018  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
001c  a9017bfd  stp       x29, x30, [sp, #0x10]
0020  910043fd  add       x29, sp, #0x10
0024  aa0003e1  mov       x1, x0
0028  8b080000  add       x0, x0, x8
002c  aa0403f3  mov       x19, x4
0030  94000088  bl        memcpy.stub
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
0010  eb04013f  cmp       x9, x4
0014  540001a3  b.lo      +0x48
0018  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
001c  a9017bfd  stp       x29, x30, [sp, #0x10]
0020  910043fd  add       x29, sp, #0x10
0024  d37df042  lsl       x2, x2, #3
0028  8b080c08  add       x8, x0, x8, lsl #3
002c  aa0003e1  mov       x1, x0
0030  aa0803e0  mov       x0, x8
0034  aa0403f3  mov       x19, x4
0038  94000039  bl        memcpy.stub
003c  aa1303e3  mov       x3, x19
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  aa0303e0  mov       x0, x3
004c  d65f03c0  ret
