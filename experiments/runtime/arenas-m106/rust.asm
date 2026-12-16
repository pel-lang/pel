bench_floor:
0000  d65f03c0  ret

arenas_take:
0000  eb02003f  cmp       x1, x2
0004  54000069  b.ls      +0x10
0008  d2800000  mov       x0, #0x0
000c  d65f03c0  ret
0010  a940a408  ldp       x8, x9, [x0, #0x8]
0014  cb080129  sub       x9, x9, x8
0018  eb09005f  cmp       x2, x9
001c  54000069  b.ls      +0x28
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
000c  54000168  b.hi      +0x38
0010  a940a909  ldp       x9, x10, [x8, #0x8]
0014  cb09014a  sub       x10, x10, x9
0018  eb0a005f  cmp       x2, x10
001c  540000e8  b.hi      +0x38
0020  eb02007f  cmp       x3, x2
0024  9a82806b  csel      x11, x3, x2, hi
0028  eb0a007f  cmp       x3, x10
002c  9a8b8040  csel      x0, x2, x11, hi
0030  8b090009  add       x9, x0, x9
0034  f9000509  str       x9, [x8, #0x8]
0038  d65f03c0  ret

arenas_release_pair:
0000  a940a009  ldp       x9, x8, [x0, #0x8]
0004  cb090108  sub       x8, x8, x9
0008  eb08003f  cmp       x1, x8
000c  9a8127e0  csinc     x0, xzr, x1, hs
0010  d65f03c0  ret

arenas_rollback:
0000  a940a009  ldp       x9, x8, [x0, #0x8]
0004  8b01012a  add       x10, x9, x1
0008  cb090108  sub       x8, x8, x9
000c  eb08003f  cmp       x1, x8
0010  9a8a83e0  csel      x0, xzr, x10, hi
0014  d65f03c0  ret

arenas_relocate:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  aa0203f3  mov       x19, x2
0014  aa0103e2  mov       x2, x1
0018  f9400408  ldr       x8, [x0, #0x8]
001c  8b080029  add       x9, x1, x8
0020  91000534  add       x20, x9, #0x1
0024  f9000414  str       x20, [x0, #0x8]
0028  eb01027f  cmp       x19, x1
002c  540000a9  b.ls      +0x40
0030  f9400809  ldr       x9, [x0, #0x10]
0034  cb140129  sub       x9, x9, x20
0038  eb09027f  cmp       x19, x9
003c  540000e9  b.ls      +0x58
0040  aa0203f3  mov       x19, x2
0044  aa1303e0  mov       x0, x19
0048  a9427bfd  ldp       x29, x30, [sp, #0x20]
004c  a9414ff4  ldp       x20, x19, [sp, #0x10]
0050  a8c357f6  ldp       x22, x21, [sp], #0x30
0054  d65f03c0  ret
0058  f9400009  ldr       x9, [x0]
005c  aa0003f5  mov       x21, x0
0060  8b140120  add       x0, x9, x20
0064  8b080121  add       x1, x9, x8
0068  94000073  bl        memcpy.stub
006c  8b130288  add       x8, x20, x19
0070  f90006a8  str       x8, [x21, #0x8]
0074  aa1303e0  mov       x0, x19
0078  a9427bfd  ldp       x29, x30, [sp, #0x20]
007c  a9414ff4  ldp       x20, x19, [sp, #0x10]
0080  a8c357f6  ldp       x22, x21, [sp], #0x30
0084  d65f03c0  ret

arenas_relocate_words:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  f9400408  ldr       x8, [x0, #0x8]
0014  8b080029  add       x9, x1, x8
0018  91000534  add       x20, x9, #0x1
001c  f9000414  str       x20, [x0, #0x8]
0020  eb01005f  cmp       x2, x1
0024  540000c9  b.ls      +0x3c
0028  aa0203f3  mov       x19, x2
002c  f9400809  ldr       x9, [x0, #0x10]
0030  cb140129  sub       x9, x9, x20
0034  eb09005f  cmp       x2, x9
0038  540000e9  b.ls      +0x54
003c  aa0103f3  mov       x19, x1
0040  aa1303e0  mov       x0, x19
0044  a9427bfd  ldp       x29, x30, [sp, #0x20]
0048  a9414ff4  ldp       x20, x19, [sp, #0x10]
004c  a8c357f6  ldp       x22, x21, [sp], #0x30
0050  d65f03c0  ret
0054  f9400009  ldr       x9, [x0]
0058  8b080d28  add       x8, x9, x8, lsl #3
005c  8b140d29  add       x9, x9, x20, lsl #3
0060  d37df022  lsl       x2, x1, #3
0064  aa0003f5  mov       x21, x0
0068  aa0903e0  mov       x0, x9
006c  aa0803e1  mov       x1, x8
0070  9400004f  bl        memcpy.stub
0074  8b130288  add       x8, x20, x19
0078  f90006a8  str       x8, [x21, #0x8]
007c  aa1303e0  mov       x0, x19
0080  a9427bfd  ldp       x29, x30, [sp, #0x20]
0084  a9414ff4  ldp       x20, x19, [sp, #0x10]
0088  a8c357f6  ldp       x22, x21, [sp], #0x30
008c  d65f03c0  ret
