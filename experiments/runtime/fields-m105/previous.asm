bench_floor:
0000  d65f03c0  ret

fields_line_extend:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000019d  adr       x29, 0x1000016ec
0010  aa0103e6  mov       x6, x1
0014  aa0203e7  mov       x7, x2
0018  aa0603e1  mov       x1, x6
001c  aa0703e2  mov       x2, x7
0020  d63f03a0  blr       x29
0024  aa0003e5  mov       x5, x0
0028  aa0503e0  mov       x0, x5
002c  f94003fd  ldr       x29, [sp]
0030  f94007fe  ldr       x30, [sp, #0x8]
0034  910183ff  add       sp, sp, #0x60
0038  d65f03c0  ret
003c  14000001  b         +0x40
0040  14000001  b         +0x44
0044  d10183ff  sub       sp, sp, #0x60
0048  f90003f3  str       x19, [sp]
004c  f90007fd  str       x29, [sp, #0x8]
0050  f9000bfe  str       x30, [sp, #0x10]
0054  1000039d  adr       x29, 0x100001774
0058  aa0103e6  mov       x6, x1
005c  aa0203e7  mov       x7, x2
0060  cb0700ca  sub       x10, x6, x7
0064  eb04015f  cmp       x10, x4
0068  54000062  b.hs      +0x74
006c  aa0703e5  mov       x5, x7
0070  1400000f  b         +0xac
0074  aa0703e8  mov       x8, x7
0078  d2800009  mov       x9, #0x0
007c  eb04013f  cmp       x9, x4
0080  54000142  b.hs      +0xa8
0084  eb0600ff  cmp       x7, x6
0088  540000e2  b.hs      +0xa4
008c  38696873  ldrb      w19, [x3, x9]
0090  910004e7  add       x7, x7, #0x1
0094  d10004ea  sub       x10, x7, #0x1
0098  382a6813  strb      w19, [x0, x10]
009c  91000529  add       x9, x9, #0x1
00a0  14000001  b         +0xa4
00a4  17fffff6  b         +0x7c
00a8  aa0703e5  mov       x5, x7
00ac  aa0503e0  mov       x0, x5
00b0  f94003f3  ldr       x19, [sp]
00b4  f94007fd  ldr       x29, [sp, #0x8]
00b8  f9400bfe  ldr       x30, [sp, #0x10]
00bc  910183ff  add       sp, sp, #0x60
00c0  d65f03c0  ret

fields_history_extend:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000019d  adr       x29, 0x10000161c
0010  aa0103e6  mov       x6, x1
0014  aa0203e7  mov       x7, x2
0018  aa0603e1  mov       x1, x6
001c  aa0703e2  mov       x2, x7
0020  d63f03a0  blr       x29
0024  aa0003e5  mov       x5, x0
0028  aa0503e0  mov       x0, x5
002c  f94003fd  ldr       x29, [sp]
0030  f94007fe  ldr       x30, [sp, #0x8]
0034  910183ff  add       sp, sp, #0x60
0038  d65f03c0  ret
003c  14000001  b         +0x40
0040  14000001  b         +0x44
0044  d10183ff  sub       sp, sp, #0x60
0048  f90003f3  str       x19, [sp]
004c  f90007fd  str       x29, [sp, #0x8]
0050  f9000bfe  str       x30, [sp, #0x10]
0054  1000039d  adr       x29, 0x1000016a4
0058  aa0103e6  mov       x6, x1
005c  aa0203e7  mov       x7, x2
0060  cb0700ca  sub       x10, x6, x7
0064  eb04015f  cmp       x10, x4
0068  54000062  b.hs      +0x74
006c  aa0703e5  mov       x5, x7
0070  1400000f  b         +0xac
0074  aa0703e8  mov       x8, x7
0078  d2800009  mov       x9, #0x0
007c  eb04013f  cmp       x9, x4
0080  54000142  b.hs      +0xa8
0084  eb0600ff  cmp       x7, x6
0088  540000e2  b.hs      +0xa4
008c  f8697873  ldr       x19, [x3, x9, lsl #3]
0090  910004e7  add       x7, x7, #0x1
0094  d10004ea  sub       x10, x7, #0x1
0098  f82a7813  str       x19, [x0, x10, lsl #3]
009c  91000529  add       x9, x9, #0x1
00a0  14000001  b         +0xa4
00a4  17fffff6  b         +0x7c
00a8  aa0703e5  mov       x5, x7
00ac  aa0503e0  mov       x0, x5
00b0  f94003f3  ldr       x19, [sp]
00b4  f94007fd  ldr       x29, [sp, #0x8]
00b8  f9400bfe  ldr       x30, [sp, #0x10]
00bc  910183ff  add       sp, sp, #0x60
00c0  d65f03c0  ret
