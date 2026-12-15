bench_floor:
0000  d65f03c0  ret

vector_push8:
0000  eb03005f  cmp       x2, x3
0004  54000062  b.hs      +0x10
0008  38226804  strb      w4, [x0, x2]
000c  91000442  add       x2, x2, #0x1
0010  aa0203e0  mov       x0, x2
0014  d65f03c0  ret

vector_push64:
0000  eb03005f  cmp       x2, x3
0004  54000062  b.hs      +0x10
0008  f8227804  str       x4, [x0, x2, lsl #3]
000c  91000442  add       x2, x2, #0x1
0010  aa0203e0  mov       x0, x2
0014  d65f03c0  ret

vector_truncate8:
0000  eb04005f  cmp       x2, x4
0004  9a843040  csel      x0, x2, x4, lo
0008  d65f03c0  ret

vector_truncate64:
0000  eb04005f  cmp       x2, x4
0004  9a843040  csel      x0, x2, x4, lo
0008  d65f03c0  ret

vector_reserve8:
0000  eb01009f  cmp       x4, x1
0004  fa449042  ccmp      x2, x4, #0x2, ls
0008  9a839080  csel      x0, x4, x3, ls
000c  d65f03c0  ret

vector_reserve64:
0000  eb01009f  cmp       x4, x1
0004  fa449042  ccmp      x2, x4, #0x2, ls
0008  9a839080  csel      x0, x4, x3, ls
000c  d65f03c0  ret

vector_relocate8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  91000473  add       x19, x3, #0x1
0010  cb130028  sub       x8, x1, x19
0014  eb08027f  cmp       x19, x8
0018  540000a8  b.hi      +0x2c
001c  aa0003e1  mov       x1, x0
0020  8b130000  add       x0, x0, x19
0024  94000040  bl        memcpy.stub
0028  aa1303e3  mov       x3, x19
002c  aa0303e0  mov       x0, x3
0030  a9417bfd  ldp       x29, x30, [sp, #0x10]
0034  a8c24ff4  ldp       x20, x19, [sp], #0x20
0038  d65f03c0  ret

vector_relocate64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  91000473  add       x19, x3, #0x1
0010  cb130028  sub       x8, x1, x19
0014  eb08027f  cmp       x19, x8
0018  540000e8  b.hi      +0x34
001c  d37df042  lsl       x2, x2, #3
0020  8b130c08  add       x8, x0, x19, lsl #3
0024  aa0003e1  mov       x1, x0
0028  aa0803e0  mov       x0, x8
002c  9400004f  bl        memcpy.stub
0030  aa1303e3  mov       x3, x19
0034  aa0303e0  mov       x0, x3
0038  a9417bfd  ldp       x29, x30, [sp, #0x10]
003c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0040  d65f03c0  ret

vector_extend8:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  aa0203f3  mov       x19, x2
0014  91000468  add       x8, x3, #0x1
0018  cb080029  sub       x9, x1, x8
001c  eb09011f  cmp       x8, x9
0020  54000128  b.hi      +0x44
0024  aa0403f4  mov       x20, x4
0028  8b080015  add       x21, x0, x8
002c  aa0003e1  mov       x1, x0
0030  aa1503e0  mov       x0, x21
0034  aa1303e2  mov       x2, x19
0038  9400006e  bl        memcpy.stub
003c  38336ab4  strb      w20, [x21, x19]
0040  91000673  add       x19, x19, #0x1
0044  aa1303e0  mov       x0, x19
0048  a9427bfd  ldp       x29, x30, [sp, #0x20]
004c  a9414ff4  ldp       x20, x19, [sp, #0x10]
0050  a8c357f6  ldp       x22, x21, [sp], #0x30
0054  d65f03c0  ret

vector_extend64:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  aa0203f3  mov       x19, x2
0014  91000468  add       x8, x3, #0x1
0018  cb080029  sub       x9, x1, x8
001c  eb09011f  cmp       x8, x9
0020  54000148  b.hi      +0x48
0024  aa0403f4  mov       x20, x4
0028  d37df275  lsl       x21, x19, #3
002c  8b080c16  add       x22, x0, x8, lsl #3
0030  aa0003e1  mov       x1, x0
0034  aa1603e0  mov       x0, x22
0038  aa1503e2  mov       x2, x21
003c  94000084  bl        memcpy.stub
0040  f8356ad4  str       x20, [x22, x21]
0044  91000673  add       x19, x19, #0x1
0048  aa1303e0  mov       x0, x19
004c  a9427bfd  ldp       x29, x30, [sp, #0x20]
0050  a9414ff4  ldp       x20, x19, [sp, #0x10]
0054  a8c357f6  ldp       x22, x21, [sp], #0x30
0058  d65f03c0  ret
