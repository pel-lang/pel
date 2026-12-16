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
0038  94001258  bl        memcpy.stub
003c  f9400668  ldr       x8, [x19, #0x8]
0040  8b140100  add       x0, x8, x20
0044  f9000660  str       x0, [x19, #0x8]
0048  a9417bfd  ldp       x29, x30, [sp, #0x10]
004c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0050  d65f03c0  ret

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
0030  940012ac  bl        memcpy.stub
0034  f9400688  ldr       x8, [x20, #0x8]
0038  8b130100  add       x0, x8, x19
003c  f9000680  str       x0, [x20, #0x8]
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  d65f03c0  ret

vectors_insert64:
0000  aa0003e8  mov       x8, x0
0004  f9400400  ldr       x0, [x0, #0x8]
0008  eb010009  subs      x9, x0, x1
000c  54000303  b.lo      +0x6c
0010  f940090a  ldr       x10, [x8, #0x10]
0014  eb0a001f  cmp       x0, x10
0018  540002a2  b.hs      +0x6c
001c  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0020  a9014ff4  stp       x20, x19, [sp, #0x10]
0024  a9027bfd  stp       x29, x30, [sp, #0x20]
0028  910083fd  add       x29, sp, #0x20
002c  f940010a  ldr       x10, [x8]
0030  d37df033  lsl       x19, x1, #3
0034  8b130141  add       x1, x10, x19
0038  d37df129  lsl       x9, x9, #3
003c  aa0803f4  mov       x20, x8
0040  91002020  add       x0, x1, #0x8
0044  aa0203f5  mov       x21, x2
0048  aa0903e2  mov       x2, x9
004c  94001295  bl        memmove.stub
0050  a9402688  ldp       x8, x9, [x20]
0054  f8336915  str       x21, [x8, x19]
0058  91000520  add       x0, x9, #0x1
005c  f9000680  str       x0, [x20, #0x8]
0060  a9427bfd  ldp       x29, x30, [sp, #0x20]
0064  a9414ff4  ldp       x20, x19, [sp, #0x10]
0068  a8c357f6  ldp       x22, x21, [sp], #0x30
006c  d65f03c0  ret

vectors_insert8:
0000  aa0003e8  mov       x8, x0
0004  f9400400  ldr       x0, [x0, #0x8]
0008  eb010009  subs      x9, x0, x1
000c  54000323  b.lo      +0x70
0010  f940090a  ldr       x10, [x8, #0x10]
0014  eb0a001f  cmp       x0, x10
0018  540002c2  b.hs      +0x70
001c  a9bd57f6  stp       x22, x21, [sp, #-0x30]!
0020  a9014ff4  stp       x20, x19, [sp, #0x10]
0024  a9027bfd  stp       x29, x30, [sp, #0x20]
0028  910083fd  add       x29, sp, #0x20
002c  f940010a  ldr       x10, [x8]
0030  8b01014a  add       x10, x10, x1
0034  aa0803f3  mov       x19, x8
0038  91000540  add       x0, x10, #0x1
003c  aa0103f4  mov       x20, x1
0040  aa0a03e1  mov       x1, x10
0044  aa0203f5  mov       x21, x2
0048  aa0903e2  mov       x2, x9
004c  940012e8  bl        memmove.stub
0050  f9400268  ldr       x8, [x19]
0054  38346915  strb      w21, [x8, x20]
0058  f9400668  ldr       x8, [x19, #0x8]
005c  91000500  add       x0, x8, #0x1
0060  f9000660  str       x0, [x19, #0x8]
0064  a9427bfd  ldp       x29, x30, [sp, #0x20]
0068  a9414ff4  ldp       x20, x19, [sp, #0x10]
006c  a8c357f6  ldp       x22, x21, [sp], #0x30
0070  d65f03c0  ret

vectors_push64:
0000  aa0003e8  mov       x8, x0
0004  f9400400  ldr       x0, [x0, #0x8]
0008  f9400909  ldr       x9, [x8, #0x10]
000c  eb09001f  cmp       x0, x9
0010  540000a2  b.hs      +0x24
0014  f9400109  ldr       x9, [x8]
0018  f8207921  str       x1, [x9, x0, lsl #3]
001c  91000400  add       x0, x0, #0x1
0020  f9000500  str       x0, [x8, #0x8]
0024  d65f03c0  ret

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

vectors_remove64:
0000  aa0003e8  mov       x8, x0
0004  f9400400  ldr       x0, [x0, #0x8]
0008  eb01001f  cmp       x0, x1
000c  540002a9  b.ls      +0x60
0010  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0014  a9017bfd  stp       x29, x30, [sp, #0x10]
0018  910043fd  add       x29, sp, #0x10
001c  f9400109  ldr       x9, [x8]
0020  8b010d29  add       x9, x9, x1, lsl #3
0024  aa0903ea  mov       x10, x9
0028  f840854b  ldr       x11, [x10], #0x8
002c  f900004b  str       x11, [x2]
0030  aa2103eb  mvn       x11, x1
0034  8b0b000b  add       x11, x0, x11
0038  d37df162  lsl       x2, x11, #3
003c  aa0803f3  mov       x19, x8
0040  aa0903e0  mov       x0, x9
0044  aa0a03e1  mov       x1, x10
0048  9400127a  bl        memmove.stub
004c  f9400668  ldr       x8, [x19, #0x8]
0050  d1000500  sub       x0, x8, #0x1
0054  f9000660  str       x0, [x19, #0x8]
0058  a9417bfd  ldp       x29, x30, [sp, #0x10]
005c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0060  d65f03c0  ret

vectors_remove8:
0000  f9400408  ldr       x8, [x0, #0x8]
0004  eb01011f  cmp       x8, x1
0008  54000289  b.ls      +0x58
000c  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0010  a9017bfd  stp       x29, x30, [sp, #0x10]
0014  910043fd  add       x29, sp, #0x10
0018  f9400008  ldr       x8, [x0]
001c  38616908  ldrb      w8, [x8, x1]
0020  39000048  strb      w8, [x2]
0024  a9402408  ldp       x8, x9, [x0]
0028  8b010108  add       x8, x8, x1
002c  aa2103ea  mvn       x10, x1
0030  91000501  add       x1, x8, #0x1
0034  8b0a0122  add       x2, x9, x10
0038  aa0003f3  mov       x19, x0
003c  aa0803e0  mov       x0, x8
0040  940012ce  bl        memmove.stub
0044  f9400668  ldr       x8, [x19, #0x8]
0048  d1000508  sub       x8, x8, #0x1
004c  f9000668  str       x8, [x19, #0x8]
0050  a9417bfd  ldp       x29, x30, [sp, #0x10]
0054  a8c24ff4  ldp       x20, x19, [sp], #0x20
0058  aa0803e0  mov       x0, x8
005c  d65f03c0  ret
