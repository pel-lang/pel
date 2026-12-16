vectors_extend64:
0000  aa0003e8  mov       x8, x0
0004  f9400009  ldr       x9, [x0]
0008  f9400800  ldr       x0, [x0, #0x10]
000c  cb000129  sub       x9, x9, x0
0010  eb09005f  cmp       x2, x9
0014  540002e8  b.hi      +0x70
0018  b4000282  cbz       x2, +0x68
001c  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0020  a9014ff4  stp       x20, x19, [sp, #0x10]
0024  a9027bfd  stp       x29, x30, [sp, #0x20]
0028  910083fd  add       x29, sp, #0x20
002c  f9400509  ldr       x9, [x8, #0x8]
0030  8b000d29  add       x9, x9, x0, lsl #3
0034  d37df04a  lsl       x10, x2, #3
0038  aa0003f3  mov       x19, x0
003c  aa0803f4  mov       x20, x8
0040  aa0903e0  mov       x0, x9
0044  aa0203f5  mov       x21, x2
0048  aa0a03e2  mov       x2, x10
004c  940012fd  bl        memcpy.stub
0050  aa1503e2  mov       x2, x21
0054  aa1403e8  mov       x8, x20
0058  aa1303e0  mov       x0, x19
005c  a9427bfd  ldp       x29, x30, [sp, #0x20]
0060  a9414ff4  ldp       x20, x19, [sp, #0x10]
0064  a8c357f6  ldp       x22, x21, [sp], #0x30
0068  8b020000  add       x0, x0, x2
006c  f9000900  str       x0, [x8, #0x10]
0070  d65f03c0  ret

vectors_extend8:
0000  aa0003e8  mov       x8, x0
0004  f9400009  ldr       x9, [x0]
0008  f9400800  ldr       x0, [x0, #0x10]
000c  cb000129  sub       x9, x9, x0
0010  eb09005f  cmp       x2, x9
0014  54000288  b.hi      +0x64
0018  b4000222  cbz       x2, +0x5c
001c  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0020  a9014ff4  stp       x20, x19, [sp, #0x10]
0024  a9027bfd  stp       x29, x30, [sp, #0x20]
0028  910083fd  add       x29, sp, #0x20
002c  f9400509  ldr       x9, [x8, #0x8]
0030  aa0003f4  mov       x20, x0
0034  aa0803f5  mov       x21, x8
0038  8b000120  add       x0, x9, x0
003c  aa0203f3  mov       x19, x2
0040  940012e3  bl        memcpy.stub
0044  aa1303e2  mov       x2, x19
0048  aa1503e8  mov       x8, x21
004c  aa1403e0  mov       x0, x20
0050  a9427bfd  ldp       x29, x30, [sp, #0x20]
0054  a9414ff4  ldp       x20, x19, [sp, #0x10]
0058  a8c357f6  ldp       x22, x21, [sp], #0x30
005c  8b020000  add       x0, x0, x2
0060  f9000900  str       x0, [x8, #0x10]
0064  d65f03c0  ret

vectors_insert64:
0000  aa0003e8  mov       x8, x0
0004  f9400800  ldr       x0, [x0, #0x10]
0008  f9400109  ldr       x9, [x8]
000c  eb01001f  cmp       x0, x1
0010  fa492002  ccmp      x0, x9, #0x2, hs
0014  54000342  b.hs      +0x7c
0018  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
001c  a9014ff4  stp       x20, x19, [sp, #0x10]
0020  a9027bfd  stp       x29, x30, [sp, #0x20]
0024  910083fd  add       x29, sp, #0x20
0028  f9400509  ldr       x9, [x8, #0x8]
002c  8b010d33  add       x19, x9, x1, lsl #3
0030  eb010009  subs      x9, x0, x1
0034  54000189  b.ls      +0x64
0038  d37df129  lsl       x9, x9, #3
003c  aa0003f4  mov       x20, x0
0040  aa0803f5  mov       x21, x8
0044  91002260  add       x0, x19, #0x8
0048  aa1303e1  mov       x1, x19
004c  aa0203f6  mov       x22, x2
0050  aa0903e2  mov       x2, x9
0054  940012c7  bl        memmove.stub
0058  aa1603e2  mov       x2, x22
005c  aa1503e8  mov       x8, x21
0060  aa1403e0  mov       x0, x20
0064  f9000262  str       x2, [x19]
0068  91000400  add       x0, x0, #0x1
006c  f9000900  str       x0, [x8, #0x10]
0070  a9427bfd  ldp       x29, x30, [sp, #0x20]
0074  a9414ff4  ldp       x20, x19, [sp, #0x10]
0078  a8c357f6  ldp       x22, x21, [sp], #0x30
007c  d65f03c0  ret

vectors_insert8:
0000  aa0003e8  mov       x8, x0
0004  f9400800  ldr       x0, [x0, #0x10]
0008  f9400109  ldr       x9, [x8]
000c  eb01001f  cmp       x0, x1
0010  fa492002  ccmp      x0, x9, #0x2, hs
0014  54000322  b.hs      +0x78
0018  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
001c  a9014ff4  stp       x20, x19, [sp, #0x10]
0020  a9027bfd  stp       x29, x30, [sp, #0x20]
0024  910083fd  add       x29, sp, #0x20
0028  f9400509  ldr       x9, [x8, #0x8]
002c  8b010133  add       x19, x9, x1
0030  eb010009  subs      x9, x0, x1
0034  54000169  b.ls      +0x60
0038  aa0003f4  mov       x20, x0
003c  aa0803f5  mov       x21, x8
0040  91000660  add       x0, x19, #0x1
0044  aa1303e1  mov       x1, x19
0048  aa0203f6  mov       x22, x2
004c  aa0903e2  mov       x2, x9
0050  940012a8  bl        memmove.stub
0054  aa1603e2  mov       x2, x22
0058  aa1503e8  mov       x8, x21
005c  aa1403e0  mov       x0, x20
0060  39000262  strb      w2, [x19]
0064  91000400  add       x0, x0, #0x1
0068  f9000900  str       x0, [x8, #0x10]
006c  a9427bfd  ldp       x29, x30, [sp, #0x20]
0070  a9414ff4  ldp       x20, x19, [sp, #0x10]
0074  a8c357f6  ldp       x22, x21, [sp], #0x30
0078  d65f03c0  ret

vectors_push64:
0000  aa0003e8  mov       x8, x0
0004  f9400800  ldr       x0, [x0, #0x10]
0008  f9400109  ldr       x9, [x8]
000c  eb09001f  cmp       x0, x9
0010  540000a2  b.hs      +0x24
0014  f9400509  ldr       x9, [x8, #0x8]
0018  f8207921  str       x1, [x9, x0, lsl #3]
001c  91000400  add       x0, x0, #0x1
0020  f9000900  str       x0, [x8, #0x10]
0024  d65f03c0  ret

vectors_push8:
0000  aa0003e8  mov       x8, x0
0004  f9400800  ldr       x0, [x0, #0x10]
0008  f9400109  ldr       x9, [x8]
000c  eb09001f  cmp       x0, x9
0010  540000a2  b.hs      +0x24
0014  f9400509  ldr       x9, [x8, #0x8]
0018  38206921  strb      w1, [x9, x0]
001c  91000400  add       x0, x0, #0x1
0020  f9000900  str       x0, [x8, #0x10]
0024  d65f03c0  ret

vectors_remove64:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  f9400813  ldr       x19, [x0, #0x10]
0014  eb13003f  cmp       x1, x19
0018  54000202  b.hs      +0x58
001c  aa0203f4  mov       x20, x2
0020  f9400408  ldr       x8, [x0, #0x8]
0024  8b010d08  add       x8, x8, x1, lsl #3
0028  aa0803e9  mov       x9, x8
002c  f8408535  ldr       x21, [x9], #0x8
0030  aa2103ea  mvn       x10, x1
0034  8b0a026a  add       x10, x19, x10
0038  d37df142  lsl       x2, x10, #3
003c  aa0003f6  mov       x22, x0
0040  aa0803e0  mov       x0, x8
0044  aa0903e1  mov       x1, x9
0048  94001277  bl        memmove.stub
004c  d1000673  sub       x19, x19, #0x1
0050  f9000ad3  str       x19, [x22, #0x10]
0054  f9000295  str       x21, [x20]
0058  aa1303e0  mov       x0, x19
005c  a9427bfd  ldp       x29, x30, [sp, #0x20]
0060  a9414ff4  ldp       x20, x19, [sp, #0x10]
0064  a8c357f6  ldp       x22, x21, [sp], #0x30
0068  d65f03c0  ret

vectors_remove8:
0000  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0004  a9014ff4  stp       x20, x19, [sp, #0x10]
0008  a9027bfd  stp       x29, x30, [sp, #0x20]
000c  910083fd  add       x29, sp, #0x20
0010  f9400813  ldr       x19, [x0, #0x10]
0014  eb13003f  cmp       x1, x19
0018  540001e2  b.hs      +0x54
001c  aa0203f4  mov       x20, x2
0020  f9400408  ldr       x8, [x0, #0x8]
0024  8b010108  add       x8, x8, x1
0028  aa0803e9  mov       x9, x8
002c  38401535  ldrb      w21, [x9], #0x1
0030  aa2103ea  mvn       x10, x1
0034  8b0a0262  add       x2, x19, x10
0038  aa0003f6  mov       x22, x0
003c  aa0803e0  mov       x0, x8
0040  aa0903e1  mov       x1, x9
0044  9400125d  bl        memmove.stub
0048  d1000673  sub       x19, x19, #0x1
004c  f9000ad3  str       x19, [x22, #0x10]
0050  39000295  strb      w21, [x20]
0054  aa1303e0  mov       x0, x19
0058  a9427bfd  ldp       x29, x30, [sp, #0x20]
005c  a9414ff4  ldp       x20, x19, [sp, #0x10]
0060  a8c357f6  ldp       x22, x21, [sp], #0x30
0064  d65f03c0  ret
