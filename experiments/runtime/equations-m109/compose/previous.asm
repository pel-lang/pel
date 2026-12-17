bench_floor:
0000  d65f03c0  ret

compose_pair_scale:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f5  str       x21, [sp]
0008  f90007fd  str       x29, [sp, #0x8]
000c  f9000bfe  str       x30, [sp, #0x10]
0010  1000027d  adr       x29, 0x100001a9c
0014  d2800003  mov       x3, #0x0
0018  aa0203f5  mov       x21, x2
001c  aa0303e7  mov       x7, x3
0020  d63f03a0  blr       x29
0024  aa1503e2  mov       x2, x21
0028  aa0003e4  mov       x4, x0
002c  d2800023  mov       x3, #0x1
0030  aa0403e0  mov       x0, x4
0034  aa0203e1  mov       x1, x2
0038  aa0303e7  mov       x7, x3
003c  d63f03a0  blr       x29
0040  aa0003e3  mov       x3, x0
0044  aa0303e0  mov       x0, x3
0048  f94003f5  ldr       x21, [sp]
004c  f94007fd  ldr       x29, [sp, #0x8]
0050  f9400bfe  ldr       x30, [sp, #0x10]
0054  910183ff  add       sp, sp, #0x60
0058  d65f03c0  ret
005c  b4000067  cbz       x7, +0x68
0060  d10004e7  sub       x7, x7, #0x1
0064  14000002  b         +0x6c
0068  14000004  b         +0x78
006c  14000001  b         +0x70
0070  9b017c00  mul       x0, x0, x1
0074  d65f03c0  ret
0078  8b010000  add       x0, x0, x1
007c  d65f03c0  ret

compose_row_at:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007fd  str       x29, [sp, #0x8]
000c  f9000bfe  str       x30, [sp, #0x10]
0010  100002bd  adr       x29, 0x100001b94
0014  d2800023  mov       x3, #0x1
0018  aa0003f3  mov       x19, x0
001c  aa0103e0  mov       x0, x1
0020  aa0203e1  mov       x1, x2
0024  aa0303e7  mov       x7, x3
0028  d63f03a0  blr       x29
002c  aa0003ea  mov       x10, x0
0030  aa1303e0  mov       x0, x19
0034  aa0a03e4  mov       x4, x10
0038  d2800003  mov       x3, #0x0
003c  aa0403e1  mov       x1, x4
0040  aa0303e7  mov       x7, x3
0044  d63f03a0  blr       x29
0048  aa0003e3  mov       x3, x0
004c  aa0303e0  mov       x0, x3
0050  f94003f3  ldr       x19, [sp]
0054  f94007fd  ldr       x29, [sp, #0x8]
0058  f9400bfe  ldr       x30, [sp, #0x10]
005c  910183ff  add       sp, sp, #0x60
0060  d65f03c0  ret
0064  b4000067  cbz       x7, +0x70
0068  d10004e7  sub       x7, x7, #0x1
006c  14000002  b         +0x74
0070  14000004  b         +0x80
0074  14000001  b         +0x78
0078  9b017c00  mul       x0, x0, x1
007c  d65f03c0  ret
0080  8b010000  add       x0, x0, x1
0084  d65f03c0  ret

compose_blend:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007f6  str       x22, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  100002fd  adr       x29, 0x1000018a0
0018  d2800004  mov       x4, #0x0
001c  aa0003f3  mov       x19, x0
0020  aa0303f6  mov       x22, x3
0024  aa0103e0  mov       x0, x1
0028  aa1303e1  mov       x1, x19
002c  aa0403e7  mov       x7, x4
0030  d63f03a0  blr       x29
0034  aa1603e3  mov       x3, x22
0038  aa0003e5  mov       x5, x0
003c  d2800024  mov       x4, #0x1
0040  aa0503e0  mov       x0, x5
0044  aa0303e1  mov       x1, x3
0048  aa0403e7  mov       x7, x4
004c  d63f03a0  blr       x29
0050  aa0003e4  mov       x4, x0
0054  aa0403e0  mov       x0, x4
0058  f94003f3  ldr       x19, [sp]
005c  f94007f6  ldr       x22, [sp, #0x8]
0060  f9400bfd  ldr       x29, [sp, #0x10]
0064  f9400ffe  ldr       x30, [sp, #0x18]
0068  910183ff  add       sp, sp, #0x60
006c  d65f03c0  ret
0070  b4000067  cbz       x7, +0x7c
0074  d10004e7  sub       x7, x7, #0x1
0078  14000002  b         +0x80
007c  14000002  b         +0x84
0080  1400001f  b         +0xfc
0084  d10183ff  sub       sp, sp, #0x60
0088  f90003f5  str       x21, [sp]
008c  f90007fd  str       x29, [sp, #0x8]
0090  f9000bfe  str       x30, [sp, #0x10]
0094  1000027d  adr       x29, 0x100001910
0098  d2800003  mov       x3, #0x0
009c  aa0203f5  mov       x21, x2
00a0  aa0303e7  mov       x7, x3
00a4  d63f03a0  blr       x29
00a8  aa1503e2  mov       x2, x21
00ac  aa0003e4  mov       x4, x0
00b0  d2800023  mov       x3, #0x1
00b4  aa0403e0  mov       x0, x4
00b8  aa0203e1  mov       x1, x2
00bc  aa0303e7  mov       x7, x3
00c0  d63f03a0  blr       x29
00c4  aa0003e3  mov       x3, x0
00c8  aa0303e0  mov       x0, x3
00cc  f94003f5  ldr       x21, [sp]
00d0  f94007fd  ldr       x29, [sp, #0x8]
00d4  f9400bfe  ldr       x30, [sp, #0x10]
00d8  910183ff  add       sp, sp, #0x60
00dc  d65f03c0  ret
00e0  b4000067  cbz       x7, +0xec
00e4  d10004e7  sub       x7, x7, #0x1
00e8  14000002  b         +0xf0
00ec  14000004  b         +0xfc
00f0  14000001  b         +0xf4
00f4  9b017c00  mul       x0, x0, x1
00f8  d65f03c0  ret
00fc  8b010000  add       x0, x0, x1
0100  d65f03c0  ret

compose_remaining:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007f5  str       x21, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  1000027d  adr       x29, 0x100001b20
0018  aa0003f3  mov       x19, x0
001c  aa0203f5  mov       x21, x2
0020  aa0103e0  mov       x0, x1
0024  aa1303e1  mov       x1, x19
0028  d63f03a0  blr       x29
002c  aa1503e2  mov       x2, x21
0030  aa0003e4  mov       x4, x0
0034  aa0403e0  mov       x0, x4
0038  aa0203e1  mov       x1, x2
003c  d63f03a0  blr       x29
0040  aa0003e3  mov       x3, x0
0044  aa0303e0  mov       x0, x3
0048  f94003f3  ldr       x19, [sp]
004c  f94007f5  ldr       x21, [sp, #0x8]
0050  f9400bfd  ldr       x29, [sp, #0x10]
0054  f9400ffe  ldr       x30, [sp, #0x18]
0058  910183ff  add       sp, sp, #0x60
005c  d65f03c0  ret
0060  14000001  b         +0x64
0064  14000001  b         +0x68
0068  cb010000  sub       x0, x0, x1
006c  d65f03c0  ret

compose_difference:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007fd  str       x29, [sp, #0x8]
000c  f9000bfe  str       x30, [sp, #0x10]
0010  100002dd  adr       x29, 0x1000019a8
0014  d2800023  mov       x3, #0x1
0018  aa0003f3  mov       x19, x0
001c  aa0203e0  mov       x0, x2
0020  aa0303e7  mov       x7, x3
0024  d63f03a0  blr       x29
0028  aa0003ea  mov       x10, x0
002c  aa1303e0  mov       x0, x19
0030  aa0a03e4  mov       x4, x10
0034  d2800003  mov       x3, #0x0
0038  aa0003f3  mov       x19, x0
003c  aa0403e0  mov       x0, x4
0040  aa1303e1  mov       x1, x19
0044  aa0303e7  mov       x7, x3
0048  d63f03a0  blr       x29
004c  aa0003e3  mov       x3, x0
0050  aa0303e0  mov       x0, x3
0054  f94003f3  ldr       x19, [sp]
0058  f94007fd  ldr       x29, [sp, #0x8]
005c  f9400bfe  ldr       x30, [sp, #0x10]
0060  910183ff  add       sp, sp, #0x60
0064  d65f03c0  ret
0068  b4000067  cbz       x7, +0x74
006c  d10004e7  sub       x7, x7, #0x1
0070  14000002  b         +0x78
0074  14000004  b         +0x84
0078  14000001  b         +0x7c
007c  8b010000  add       x0, x0, x1
0080  d65f03c0  ret
0084  cb010000  sub       x0, x0, x1
0088  d65f03c0  ret

compose_longest:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007fd  str       x29, [sp, #0x8]
000c  f9000bfe  str       x30, [sp, #0x10]
0010  1000019d  adr       x29, 0x100001a10
0014  aa0003f3  mov       x19, x0
0018  aa0103e0  mov       x0, x1
001c  aa1303e1  mov       x1, x19
0020  d63f03a0  blr       x29
0024  aa0003e2  mov       x2, x0
0028  aa0203e0  mov       x0, x2
002c  f94003f3  ldr       x19, [sp]
0030  f94007fd  ldr       x29, [sp, #0x8]
0034  f9400bfe  ldr       x30, [sp, #0x10]
0038  910183ff  add       sp, sp, #0x60
003c  d65f03c0  ret
0040  14000001  b         +0x44
0044  14000001  b         +0x48
0048  eb01001f  cmp       x0, x1
004c  54000062  b.hs      +0x58
0050  aa0103e2  mov       x2, x1
0054  14000002  b         +0x5c
0058  aa0003e2  mov       x2, x0
005c  aa0203e0  mov       x0, x2
0060  d65f03c0  ret
