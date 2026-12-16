bench_floor:
0000  d65f03c0  ret

fields_line_extend:
0000  aa0203e5  mov       x5, x2
0004  aa0103e4  mov       x4, x1
0008  d2800081  mov       x1, #0x4
000c  d2800002  mov       x2, #0x0
0010  f8627802  ldr       x2, [x0, x2, lsl #3]
0014  d2800043  mov       x3, #0x2
0018  f8637803  ldr       x3, [x0, x3, lsl #3]
001c  d10183ff  sub       sp, sp, #0x60
0020  f90003f3  str       x19, [sp]
0024  f90007fa  str       x26, [sp, #0x8]
0028  f9000bfb  str       x27, [sp, #0x10]
002c  f9000ffd  str       x29, [sp, #0x18]
0030  f90013fe  str       x30, [sp, #0x20]
0034  100003fd  adr       x29, 0x100001840
0038  aa0303e7  mov       x7, x3
003c  d280002a  mov       x10, #0x1
0040  f86a7808  ldr       x8, [x0, x10, lsl #3]
0044  aa0003f3  mov       x19, x0
0048  aa0703fa  mov       x26, x7
004c  aa0803fb  mov       x27, x8
0050  aa0203e0  mov       x0, x2
0054  aa1a03e1  mov       x1, x26
0058  aa1b03e2  mov       x2, x27
005c  aa0403e3  mov       x3, x4
0060  aa0503e4  mov       x4, x5
0064  d63f03a0  blr       x29
0068  aa0003ea  mov       x10, x0
006c  aa1303e0  mov       x0, x19
0070  aa1a03e7  mov       x7, x26
0074  aa1b03e8  mov       x8, x27
0078  aa0a03e9  mov       x9, x10
007c  aa0903e8  mov       x8, x9
0080  d280002a  mov       x10, #0x1
0084  f82a7808  str       x8, [x0, x10, lsl #3]
0088  d280002a  mov       x10, #0x1
008c  f86a7806  ldr       x6, [x0, x10, lsl #3]
0090  aa0603e0  mov       x0, x6
0094  f94003f3  ldr       x19, [sp]
0098  f94007fa  ldr       x26, [sp, #0x8]
009c  f9400bfb  ldr       x27, [sp, #0x10]
00a0  f9400ffd  ldr       x29, [sp, #0x18]
00a4  f94013fe  ldr       x30, [sp, #0x20]
00a8  910183ff  add       sp, sp, #0x60
00ac  d65f03c0  ret
00b0  14000001  b         +0xb4
00b4  14000001  b         +0xb8
00b8  d10183ff  sub       sp, sp, #0x60
00bc  f90003f3  str       x19, [sp]
00c0  f90007fd  str       x29, [sp, #0x8]
00c4  f9000bfe  str       x30, [sp, #0x10]
00c8  1000039d  adr       x29, 0x1000018c8
00cc  aa0103e6  mov       x6, x1
00d0  aa0203e7  mov       x7, x2
00d4  cb0700ca  sub       x10, x6, x7
00d8  eb04015f  cmp       x10, x4
00dc  54000062  b.hs      +0xe8
00e0  aa0703e5  mov       x5, x7
00e4  1400000f  b         +0x120
00e8  aa0703e8  mov       x8, x7
00ec  d2800009  mov       x9, #0x0
00f0  eb04013f  cmp       x9, x4
00f4  54000142  b.hs      +0x11c
00f8  eb0600ff  cmp       x7, x6
00fc  540000e2  b.hs      +0x118
0100  38696873  ldrb      w19, [x3, x9]
0104  910004e7  add       x7, x7, #0x1
0108  d10004ea  sub       x10, x7, #0x1
010c  382a6813  strb      w19, [x0, x10]
0110  91000529  add       x9, x9, #0x1
0114  14000001  b         +0x118
0118  17fffff6  b         +0xf0
011c  aa0703e5  mov       x5, x7
0120  aa0503e0  mov       x0, x5
0124  f94003f3  ldr       x19, [sp]
0128  f94007fd  ldr       x29, [sp, #0x8]
012c  f9400bfe  ldr       x30, [sp, #0x10]
0130  910183ff  add       sp, sp, #0x60
0134  d65f03c0  ret

fields_history_extend:
0000  aa0203e5  mov       x5, x2
0004  aa0103e4  mov       x4, x1
0008  d2800081  mov       x1, #0x4
000c  d2800022  mov       x2, #0x1
0010  f8627802  ldr       x2, [x0, x2, lsl #3]
0014  d2800063  mov       x3, #0x3
0018  f8637803  ldr       x3, [x0, x3, lsl #3]
001c  d10183ff  sub       sp, sp, #0x60
0020  f90003f3  str       x19, [sp]
0024  f90007fa  str       x26, [sp, #0x8]
0028  f9000bfb  str       x27, [sp, #0x10]
002c  f9000ffd  str       x29, [sp, #0x18]
0030  f90013fe  str       x30, [sp, #0x20]
0034  100003fd  adr       x29, 0x100001700
0038  aa0303e7  mov       x7, x3
003c  d280004a  mov       x10, #0x2
0040  f86a7808  ldr       x8, [x0, x10, lsl #3]
0044  aa0003f3  mov       x19, x0
0048  aa0703fa  mov       x26, x7
004c  aa0803fb  mov       x27, x8
0050  aa0203e0  mov       x0, x2
0054  aa1a03e1  mov       x1, x26
0058  aa1b03e2  mov       x2, x27
005c  aa0403e3  mov       x3, x4
0060  aa0503e4  mov       x4, x5
0064  d63f03a0  blr       x29
0068  aa0003ea  mov       x10, x0
006c  aa1303e0  mov       x0, x19
0070  aa1a03e7  mov       x7, x26
0074  aa1b03e8  mov       x8, x27
0078  aa0a03e9  mov       x9, x10
007c  aa0903e8  mov       x8, x9
0080  d280004a  mov       x10, #0x2
0084  f82a7808  str       x8, [x0, x10, lsl #3]
0088  d280004a  mov       x10, #0x2
008c  f86a7806  ldr       x6, [x0, x10, lsl #3]
0090  aa0603e0  mov       x0, x6
0094  f94003f3  ldr       x19, [sp]
0098  f94007fa  ldr       x26, [sp, #0x8]
009c  f9400bfb  ldr       x27, [sp, #0x10]
00a0  f9400ffd  ldr       x29, [sp, #0x18]
00a4  f94013fe  ldr       x30, [sp, #0x20]
00a8  910183ff  add       sp, sp, #0x60
00ac  d65f03c0  ret
00b0  14000001  b         +0xb4
00b4  14000001  b         +0xb8
00b8  d10183ff  sub       sp, sp, #0x60
00bc  f90003f3  str       x19, [sp]
00c0  f90007fd  str       x29, [sp, #0x8]
00c4  f9000bfe  str       x30, [sp, #0x10]
00c8  1000039d  adr       x29, 0x100001788
00cc  aa0103e6  mov       x6, x1
00d0  aa0203e7  mov       x7, x2
00d4  cb0700ca  sub       x10, x6, x7
00d8  eb04015f  cmp       x10, x4
00dc  54000062  b.hs      +0xe8
00e0  aa0703e5  mov       x5, x7
00e4  1400000f  b         +0x120
00e8  aa0703e8  mov       x8, x7
00ec  d2800009  mov       x9, #0x0
00f0  eb04013f  cmp       x9, x4
00f4  54000142  b.hs      +0x11c
00f8  eb0600ff  cmp       x7, x6
00fc  540000e2  b.hs      +0x118
0100  f8697873  ldr       x19, [x3, x9, lsl #3]
0104  910004e7  add       x7, x7, #0x1
0108  d10004ea  sub       x10, x7, #0x1
010c  f82a7813  str       x19, [x0, x10, lsl #3]
0110  91000529  add       x9, x9, #0x1
0114  14000001  b         +0x118
0118  17fffff6  b         +0xf0
011c  aa0703e5  mov       x5, x7
0120  aa0503e0  mov       x0, x5
0124  f94003f3  ldr       x19, [sp]
0128  f94007fd  ldr       x29, [sp, #0x8]
012c  f9400bfe  ldr       x30, [sp, #0x10]
0130  910183ff  add       sp, sp, #0x60
0134  d65f03c0  ret
