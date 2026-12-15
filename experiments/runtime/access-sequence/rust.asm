bench_floor:
0000  d65f03c0  ret

sequence_append8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403e1  mov       x1, x4
0010  aa0203f3  mov       x19, x2
0014  cb020068  sub       x8, x3, x2
0018  eb05011f  cmp       x8, x5
001c  9a853114  csel      x20, x8, x5, lo
0020  8b020000  add       x0, x0, x2
0024  aa1403e2  mov       x2, x20
0028  9400008b  bl        memcpy.stub
002c  8b130280  add       x0, x20, x19
0030  a9417bfd  ldp       x29, x30, [sp, #0x10]
0034  a8c24ff4  ldp       x20, x19, [sp], #0x20
0038  d65f03c0  ret

sequence_append64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403e1  mov       x1, x4
0010  aa0203f3  mov       x19, x2
0014  cb020068  sub       x8, x3, x2
0018  eb05011f  cmp       x8, x5
001c  9a853114  csel      x20, x8, x5, lo
0020  8b020c00  add       x0, x0, x2, lsl #3
0024  d37df282  lsl       x2, x20, #3
0028  9400009a  bl        memcpy.stub
002c  8b130280  add       x0, x20, x19
0030  a9417bfd  ldp       x29, x30, [sp, #0x10]
0034  a8c24ff4  ldp       x20, x19, [sp], #0x20
0038  d65f03c0  ret

sequence_fill8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0403e1  mov       x1, x4
0010  aa0303f3  mov       x19, x3
0014  cb020068  sub       x8, x3, x2
0018  8b020000  add       x0, x0, x2
001c  aa0803e2  mov       x2, x8
0020  94000063  bl        memset.stub
0024  aa1303e0  mov       x0, x19
0028  a9417bfd  ldp       x29, x30, [sp, #0x10]
002c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0030  d65f03c0  ret

sequence_fill64:
0000  eb020068  subs      x8, x3, x2
0004  54000360  b.eq      +0x70
0008  8b020c09  add       x9, x0, x2, lsl #3
000c  d37df06a  lsl       x10, x3, #3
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
0038  4e080c80  dup.2d    v0, x4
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
0064  f8008544  str       x4, [x10], #0x8
0068  eb08015f  cmp       x10, x8
006c  54ffffc1  b.ne      +0x64
0070  aa0303e0  mov       x0, x3
0074  d65f03c0  ret

sequence_replace8:
0000  eb02009f  cmp       x4, x2
0004  540000a8  b.hi      +0x18
0008  eb03009f  cmp       x4, x3
000c  54000062  b.hs      +0x18
0010  38246805  strb      w5, [x0, x4]
0014  91000482  add       x2, x4, #0x1
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret

sequence_replace64:
0000  eb02009f  cmp       x4, x2
0004  540000a8  b.hi      +0x18
0008  eb03009f  cmp       x4, x3
000c  54000062  b.hs      +0x18
0010  f8247805  str       x5, [x0, x4, lsl #3]
0014  91000482  add       x2, x4, #0x1
0018  aa0203e0  mov       x0, x2
001c  d65f03c0  ret

sequence_strip8:
0000  12001c68  and       w8, w3, #0xff
0004  d1000409  sub       x9, x0, #0x1
0008  b4000102  cbz       x2, +0x28
000c  d100044a  sub       x10, x2, #0x1
0010  3862692b  ldrb      w11, [x9, x2]
0014  aa0a03e2  mov       x2, x10
0018  6b08017f  cmp       w11, w8
001c  54ffff60  b.eq      +0x8
0020  91000540  add       x0, x10, #0x1
0024  d65f03c0  ret
0028  d2800000  mov       x0, #0x0
002c  d65f03c0  ret

sequence_strip64:
0000  d1002008  sub       x8, x0, #0x8
0004  d37df049  lsl       x9, x2, #3
0008  b4000109  cbz       x9, +0x28
000c  d1000442  sub       x2, x2, #0x1
0010  f869690a  ldr       x10, [x8, x9]
0014  d1002129  sub       x9, x9, #0x8
0018  eb03015f  cmp       x10, x3
001c  54ffff60  b.eq      +0x8
0020  91000440  add       x0, x2, #0x1
0024  d65f03c0  ret
0028  d2800000  mov       x0, #0x0
002c  d65f03c0  ret
