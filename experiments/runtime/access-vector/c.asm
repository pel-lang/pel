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
0000  eb02009f  cmp       x4, x2
0004  9a823080  csel      x0, x4, x2, lo
0008  d65f03c0  ret

vector_truncate64:
0000  eb02009f  cmp       x4, x2
0004  9a823080  csel      x0, x4, x2, lo
0008  d65f03c0  ret

vector_reserve8:
0000  eb01009f  cmp       x4, x1
0004  fa449042  ccmp      x2, x4, #0x2, ls
0008  9a848060  csel      x0, x3, x4, hi
000c  d65f03c0  ret

vector_reserve64:
0000  eb01009f  cmp       x4, x1
0004  fa449042  ccmp      x2, x4, #0x2, ls
0008  9a848060  csel      x0, x3, x4, hi
000c  d65f03c0  ret

vector_relocate8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  91000473  add       x19, x3, #0x1
0010  cb130028  sub       x8, x1, x19
0014  eb08027f  cmp       x19, x8
0018  540000c8  b.hi      +0x30
001c  8b030008  add       x8, x0, x3
0020  aa0003e1  mov       x1, x0
0024  91000500  add       x0, x8, #0x1
0028  9400008a  bl        memcpy.stub
002c  aa1303e3  mov       x3, x19
0030  aa0303e0  mov       x0, x3
0034  a9417bfd  ldp       x29, x30, [sp, #0x10]
0038  a8c24ff4  ldp       x20, x19, [sp], #0x20
003c  d65f03c0  ret

vector_relocate64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  91000473  add       x19, x3, #0x1
0010  cb130028  sub       x8, x1, x19
0014  eb08027f  cmp       x19, x8
0018  540000e8  b.hi      +0x34
001c  d37df042  lsl       x2, x2, #3
0020  8b030c08  add       x8, x0, x3, lsl #3
0024  aa0003e1  mov       x1, x0
0028  91002100  add       x0, x8, #0x8
002c  94000054  bl        memcpy.stub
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
0014  91000476  add       x22, x3, #0x1
0018  cb160028  sub       x8, x1, x22
001c  eb0802df  cmp       x22, x8
0020  54000168  b.hi      +0x4c
0024  aa0403f4  mov       x20, x4
0028  8b030008  add       x8, x0, x3
002c  aa0003f5  mov       x21, x0
0030  91000500  add       x0, x8, #0x1
0034  aa1503e1  mov       x1, x21
0038  aa1303e2  mov       x2, x19
003c  94000075  bl        memcpy.stub
0040  8b1602a8  add       x8, x21, x22
0044  38336914  strb      w20, [x8, x19]
0048  91000673  add       x19, x19, #0x1
004c  aa1303e0  mov       x0, x19
0050  a9427bfd  ldp       x29, x30, [sp, #0x20]
0054  a9414ff4  ldp       x20, x19, [sp, #0x10]
0058  a8c357f6  ldp       x22, x21, [sp], #0x30
005c  d65f03c0  ret

vector_extend64:
0000  a9bc5ff8  stp       x24, x23, [sp, #-0x40]!
0004  a90157f6  stp       x22, x21, [sp, #0x10]
0008  a9024ff4  stp       x20, x19, [sp, #0x20]
000c  a9037bfd  stp       x29, x30, [sp, #0x30]
0010  9100c3fd  add       x29, sp, #0x30
0014  aa0203f3  mov       x19, x2
0018  91000477  add       x23, x3, #0x1
001c  cb170028  sub       x8, x1, x23
0020  eb0802ff  cmp       x23, x8
0024  54000188  b.hi      +0x54
0028  aa0403f4  mov       x20, x4
002c  d37df275  lsl       x21, x19, #3
0030  8b030c08  add       x8, x0, x3, lsl #3
0034  aa0003f6  mov       x22, x0
0038  91002100  add       x0, x8, #0x8
003c  aa1603e1  mov       x1, x22
0040  aa1503e2  mov       x2, x21
0044  9400003d  bl        memcpy.stub
0048  8b170ec8  add       x8, x22, x23, lsl #3
004c  f8356914  str       x20, [x8, x21]
0050  91000673  add       x19, x19, #0x1
0054  aa1303e0  mov       x0, x19
0058  a9437bfd  ldp       x29, x30, [sp, #0x30]
005c  a9424ff4  ldp       x20, x19, [sp, #0x20]
0060  a94157f6  ldp       x22, x21, [sp, #0x10]
0064  a8c45ff8  ldp       x24, x23, [sp], #0x40
0068  d65f03c0  ret
