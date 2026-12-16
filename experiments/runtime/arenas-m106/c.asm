bench_floor:
0000  d65f03c0  ret

arenas_take:
0000  eb02003f  cmp       x1, x2
0004  54000069  b.ls      +0x10
0008  d2800000  mov       x0, #0x0
000c  d65f03c0  ret
0010  a940a408  ldp       x8, x9, [x0, #0x8]
0014  cb080129  sub       x9, x9, x8
0018  eb02013f  cmp       x9, x2
001c  54000062  b.hs      +0x28
0020  d2800000  mov       x0, #0x0
0024  d65f03c0  ret
0028  8b020108  add       x8, x8, x2
002c  f9000408  str       x8, [x0, #0x8]
0030  91000420  add       x0, x1, #0x1
0034  d65f03c0  ret

arenas_grow:
0000  aa0003e8  mov       x8, x0
0004  d2800000  mov       x0, #0x0
0008  eb02003f  cmp       x1, x2
000c  54000148  b.hi      +0x34
0010  a940a909  ldp       x9, x10, [x8, #0x8]
0014  cb09014a  sub       x10, x10, x9
0018  eb02015f  cmp       x10, x2
001c  540000c3  b.lo      +0x34
0020  eb03015f  cmp       x10, x3
0024  fa422060  ccmp      x3, x2, #0x0, hs
0028  9a839040  csel      x0, x2, x3, ls
002c  8b090009  add       x9, x0, x9
0030  f9000509  str       x9, [x8, #0x8]
0034  d65f03c0  ret

arenas_release_pair:
0000  a940a009  ldp       x9, x8, [x0, #0x8]
0004  cb090108  sub       x8, x8, x9
0008  eb01011f  cmp       x8, x1
000c  9a8197e0  csinc     x0, xzr, x1, ls
0010  d65f03c0  ret

arenas_rollback:
0000  a940a009  ldp       x9, x8, [x0, #0x8]
0004  8b01012a  add       x10, x9, x1
0008  cb090108  sub       x8, x8, x9
000c  eb01011f  cmp       x8, x1
0010  9a8a33e0  csel      x0, xzr, x10, lo
0014  d65f03c0  ret

arenas_relocate:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  aa0203f4  mov       x20, x2
0014  aa0103e2  mov       x2, x1
0018  aa0003f3  mov       x19, x0
001c  f9400408  ldr       x8, [x0, #0x8]
0020  8b080029  add       x9, x1, x8
0024  91000535  add       x21, x9, #0x1
0028  eb01029f  cmp       x20, x1
002c  54000209  b.ls      +0x6c
0030  f9400a69  ldr       x9, [x19, #0x10]
0034  cb150129  sub       x9, x9, x21
0038  eb14013f  cmp       x9, x20
003c  54000183  b.lo      +0x6c
0040  f9400269  ldr       x9, [x19]
0044  8b150120  add       x0, x9, x21
0048  8b080121  add       x1, x9, x8
004c  94000065  bl        memcpy.stub
0050  8b1402b5  add       x21, x21, x20
0054  f9000675  str       x21, [x19, #0x8]
0058  aa1403e0  mov       x0, x20
005c  a9427bfd  ldp       x29, x30, [sp, #0x20]
0060  a9414ff4  ldp       x20, x19, [sp, #0x10]
0064  a8c357f6  ldp       x22, x21, [sp], #0x30
0068  d65f03c0  ret
006c  aa0203f4  mov       x20, x2
0070  f9000675  str       x21, [x19, #0x8]
0074  aa1403e0  mov       x0, x20
0078  a9427bfd  ldp       x29, x30, [sp, #0x20]
007c  a9414ff4  ldp       x20, x19, [sp, #0x10]
0080  a8c357f6  ldp       x22, x21, [sp], #0x30
0084  d65f03c0  ret

arenas_relocate_words:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  aa0003f3  mov       x19, x0
0014  f9400408  ldr       x8, [x0, #0x8]
0018  8b080029  add       x9, x1, x8
001c  91000535  add       x21, x9, #0x1
0020  eb01005f  cmp       x2, x1
0024  54000269  b.ls      +0x70
0028  aa0203f4  mov       x20, x2
002c  f9400a69  ldr       x9, [x19, #0x10]
0030  cb150129  sub       x9, x9, x21
0034  eb02013f  cmp       x9, x2
0038  540001c3  b.lo      +0x70
003c  f9400269  ldr       x9, [x19]
0040  8b150d20  add       x0, x9, x21, lsl #3
0044  8b080d28  add       x8, x9, x8, lsl #3
0048  d37df022  lsl       x2, x1, #3
004c  aa0803e1  mov       x1, x8
0050  94000042  bl        memcpy.stub
0054  8b1402b5  add       x21, x21, x20
0058  f9000675  str       x21, [x19, #0x8]
005c  aa1403e0  mov       x0, x20
0060  a9427bfd  ldp       x29, x30, [sp, #0x20]
0064  a9414ff4  ldp       x20, x19, [sp, #0x10]
0068  a8c357f6  ldp       x22, x21, [sp], #0x30
006c  d65f03c0  ret
0070  aa0103f4  mov       x20, x1
0074  f9000675  str       x21, [x19, #0x8]
0078  aa1403e0  mov       x0, x20
007c  a9427bfd  ldp       x29, x30, [sp, #0x20]
0080  a9414ff4  ldp       x20, x19, [sp, #0x10]
0084  a8c357f6  ldp       x22, x21, [sp], #0x30
0088  d65f03c0  ret
