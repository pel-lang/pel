bench_floor:
0000  d65f03c0  ret

vectors_push8:
0000  aa0003e8  mov       x8, x0
0004  f9400400  ldr       x0, [x0, #0x8]
0008  f9400909  ldr       x9, [x8, #0x10]
000c  eb09001f  cmp       x0, x9
0010  540000c2  b.hs      +0x28
0014  f9400109  ldr       x9, [x8]
0018  9100040a  add       x10, x0, #0x1
001c  f900050a  str       x10, [x8, #0x8]
0020  38206921  strb      w1, [x9, x0]
0024  f9400500  ldr       x0, [x8, #0x8]
0028  d65f03c0  ret

vectors_pop64:
0000  f9400408  ldr       x8, [x0, #0x8]
0004  b4000108  cbz       x8, +0x24
0008  f9400009  ldr       x9, [x0]
000c  aa0003ea  mov       x10, x0
0010  d1000500  sub       x0, x8, #0x1
0014  f9000540  str       x0, [x10, #0x8]
0018  f8607928  ldr       x8, [x9, x0, lsl #3]
001c  f9000028  str       x8, [x1]
0020  d65f03c0  ret
0024  d2800000  mov       x0, #0x0
0028  d65f03c0  ret

vectors_set8:
0000  f9400408  ldr       x8, [x0, #0x8]
0004  eb01011f  cmp       x8, x1
0008  54000089  b.ls      +0x18
000c  f9400008  ldr       x8, [x0]
0010  38216902  strb      w2, [x8, x1]
0014  f9400408  ldr       x8, [x0, #0x8]
0018  aa0803e0  mov       x0, x8
001c  d65f03c0  ret

vectors_get64:
0000  aa0003e8  mov       x8, x0
0004  f9400400  ldr       x0, [x0, #0x8]
0008  eb01001f  cmp       x0, x1
000c  54000089  b.ls      +0x1c
0010  f9400108  ldr       x8, [x8]
0014  f8617908  ldr       x8, [x8, x1, lsl #3]
0018  f9000048  str       x8, [x2]
001c  d65f03c0  ret

vectors_extend8:
0000  aa0003e8  mov       x8, x0
0004  a940a400  ldp       x0, x9, [x0, #0x8]
0008  cb000129  sub       x9, x9, x0
000c  eb02013f  cmp       x9, x2
0010  540001c3  b.lo      +0x48
0014  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0018  a9017bfd  stp       x29, x30, [sp, #0x10]
001c  910043fd  add       x29, sp, #0x10
0020  f9400109  ldr       x9, [x8]
0024  aa0803f4  mov       x20, x8
0028  8b000120  add       x0, x9, x0
002c  aa0203f3  mov       x19, x2
0030  9400008f  bl        memcpy.stub
0034  f9400688  ldr       x8, [x20, #0x8]
0038  8b130100  add       x0, x8, x19
003c  f9000680  str       x0, [x20, #0x8]
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  d65f03c0  ret

vectors_extend64:
0000  aa0003e8  mov       x8, x0
0004  a940a400  ldp       x0, x9, [x0, #0x8]
0008  cb000129  sub       x9, x9, x0
000c  eb02013f  cmp       x9, x2
0010  54000203  b.lo      +0x50
0014  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0018  a9017bfd  stp       x29, x30, [sp, #0x10]
001c  910043fd  add       x29, sp, #0x10
0020  f9400109  ldr       x9, [x8]
0024  8b000d20  add       x0, x9, x0, lsl #3
0028  d37df049  lsl       x9, x2, #3
002c  aa0803f3  mov       x19, x8
0030  aa0203f4  mov       x20, x2
0034  aa0903e2  mov       x2, x9
0038  9400007a  bl        memcpy.stub
003c  f9400668  ldr       x8, [x19, #0x8]
0040  8b140100  add       x0, x8, x20
0044  f9000660  str       x0, [x19, #0x8]
0048  a9417bfd  ldp       x29, x30, [sp, #0x10]
004c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0050  d65f03c0  ret

vectors_reserve8:
0000  eb03009f  cmp       x4, x3
0004  54000389  b.ls      +0x74
0008  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
000c  a9014ff4  stp       x20, x19, [sp, #0x10]
0010  a9027bfd  stp       x29, x30, [sp, #0x20]
0014  910083fd  add       x29, sp, #0x20
0018  a940a009  ldp       x9, x8, [x0, #0x8]
001c  8b01006a  add       x10, x3, x1
0020  eb09015f  cmp       x10, x9
0024  9a890033  csel      x19, x1, x9, eq
0028  cb130108  sub       x8, x8, x19
002c  eb04011f  cmp       x8, x4
0030  540001c3  b.lo      +0x68
0034  eb01027f  cmp       x19, x1
0038  54000120  b.eq      +0x5c
003c  f9400008  ldr       x8, [x0]
0040  aa0003f4  mov       x20, x0
0044  8b130100  add       x0, x8, x19
0048  8b010101  add       x1, x8, x1
004c  aa0403f5  mov       x21, x4
0050  9400005f  bl        memcpy.stub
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
0018  a940a009  ldp       x9, x8, [x0, #0x8]
001c  8b01006a  add       x10, x3, x1
0020  eb09015f  cmp       x10, x9
0024  9a890033  csel      x19, x1, x9, eq
0028  cb130108  sub       x8, x8, x19
002c  eb04011f  cmp       x8, x4
0030  54000203  b.lo      +0x70
0034  eb01027f  cmp       x19, x1
0038  54000160  b.eq      +0x64
003c  f9400009  ldr       x9, [x0]
0040  8b130d28  add       x8, x9, x19, lsl #3
0044  8b010d21  add       x1, x9, x1, lsl #3
0048  d37df042  lsl       x2, x2, #3
004c  aa0003f4  mov       x20, x0
0050  aa0803e0  mov       x0, x8
0054  aa0403f5  mov       x21, x4
0058  9400003e  bl        memcpy.stub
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
