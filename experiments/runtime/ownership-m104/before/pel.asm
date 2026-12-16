bench_floor:
0000  d65f03c0  ret

handoff_push_all8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f9  str       x25, [sp]
0008  f90007fa  str       x26, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  1000029d  adr       x29, 0x100001734
0018  aa0103e6  mov       x6, x1
001c  aa0203e7  mov       x7, x2
0020  aa0603f9  mov       x25, x6
0024  aa0703fa  mov       x26, x7
0028  aa1903e1  mov       x1, x25
002c  aa1a03e2  mov       x2, x26
0030  d63f03a0  blr       x29
0034  aa1903e6  mov       x6, x25
0038  aa1a03e7  mov       x7, x26
003c  aa0003e8  mov       x8, x0
0040  aa0803e7  mov       x7, x8
0044  aa0703e5  mov       x5, x7
0048  aa0503e0  mov       x0, x5
004c  f94003f9  ldr       x25, [sp]
0050  f94007fa  ldr       x26, [sp, #0x8]
0054  f9400bfd  ldr       x29, [sp, #0x10]
0058  f9400ffe  ldr       x30, [sp, #0x18]
005c  910183ff  add       sp, sp, #0x60
0060  d65f03c0  ret
0064  14000001  b         +0x68
0068  14000001  b         +0x6c
006c  d10183ff  sub       sp, sp, #0x60
0070  f90003f3  str       x19, [sp]
0074  f90007fd  str       x29, [sp, #0x8]
0078  f9000bfe  str       x30, [sp, #0x10]
007c  1000039d  adr       x29, 0x1000017bc
0080  aa0103e6  mov       x6, x1
0084  aa0203e7  mov       x7, x2
0088  cb0700ca  sub       x10, x6, x7
008c  eb04015f  cmp       x10, x4
0090  54000062  b.hs      +0x9c
0094  aa0703e5  mov       x5, x7
0098  1400000f  b         +0xd4
009c  aa0703e8  mov       x8, x7
00a0  d2800009  mov       x9, #0x0
00a4  eb04013f  cmp       x9, x4
00a8  54000142  b.hs      +0xd0
00ac  eb0600ff  cmp       x7, x6
00b0  540000e2  b.hs      +0xcc
00b4  38696873  ldrb      w19, [x3, x9]
00b8  910004e7  add       x7, x7, #0x1
00bc  d10004ea  sub       x10, x7, #0x1
00c0  382a6813  strb      w19, [x0, x10]
00c4  91000529  add       x9, x9, #0x1
00c8  14000001  b         +0xcc
00cc  17fffff6  b         +0xa4
00d0  aa0703e5  mov       x5, x7
00d4  aa0503e0  mov       x0, x5
00d8  f94003f3  ldr       x19, [sp]
00dc  f94007fd  ldr       x29, [sp, #0x8]
00e0  f9400bfe  ldr       x30, [sp, #0x10]
00e4  910183ff  add       sp, sp, #0x60
00e8  d65f03c0  ret

handoff_push_all64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f9  str       x25, [sp]
0008  f90007fa  str       x26, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  1000029d  adr       x29, 0x100001644
0018  aa0103e6  mov       x6, x1
001c  aa0203e7  mov       x7, x2
0020  aa0603f9  mov       x25, x6
0024  aa0703fa  mov       x26, x7
0028  aa1903e1  mov       x1, x25
002c  aa1a03e2  mov       x2, x26
0030  d63f03a0  blr       x29
0034  aa1903e6  mov       x6, x25
0038  aa1a03e7  mov       x7, x26
003c  aa0003e8  mov       x8, x0
0040  aa0803e7  mov       x7, x8
0044  aa0703e5  mov       x5, x7
0048  aa0503e0  mov       x0, x5
004c  f94003f9  ldr       x25, [sp]
0050  f94007fa  ldr       x26, [sp, #0x8]
0054  f9400bfd  ldr       x29, [sp, #0x10]
0058  f9400ffe  ldr       x30, [sp, #0x18]
005c  910183ff  add       sp, sp, #0x60
0060  d65f03c0  ret
0064  14000001  b         +0x68
0068  14000001  b         +0x6c
006c  d10183ff  sub       sp, sp, #0x60
0070  f90003f3  str       x19, [sp]
0074  f90007fd  str       x29, [sp, #0x8]
0078  f9000bfe  str       x30, [sp, #0x10]
007c  1000039d  adr       x29, 0x1000016cc
0080  aa0103e6  mov       x6, x1
0084  aa0203e7  mov       x7, x2
0088  cb0700ca  sub       x10, x6, x7
008c  eb04015f  cmp       x10, x4
0090  54000062  b.hs      +0x9c
0094  aa0703e5  mov       x5, x7
0098  1400000f  b         +0xd4
009c  aa0703e8  mov       x8, x7
00a0  d2800009  mov       x9, #0x0
00a4  eb04013f  cmp       x9, x4
00a8  54000142  b.hs      +0xd0
00ac  eb0600ff  cmp       x7, x6
00b0  540000e2  b.hs      +0xcc
00b4  f8697873  ldr       x19, [x3, x9, lsl #3]
00b8  910004e7  add       x7, x7, #0x1
00bc  d10004ea  sub       x10, x7, #0x1
00c0  f82a7813  str       x19, [x0, x10, lsl #3]
00c4  91000529  add       x9, x9, #0x1
00c8  14000001  b         +0xcc
00cc  17fffff6  b         +0xa4
00d0  aa0703e5  mov       x5, x7
00d4  aa0503e0  mov       x0, x5
00d8  f94003f3  ldr       x19, [sp]
00dc  f94007fd  ldr       x29, [sp, #0x8]
00e0  f9400bfe  ldr       x30, [sp, #0x10]
00e4  910183ff  add       sp, sp, #0x60
00e8  d65f03c0  ret
