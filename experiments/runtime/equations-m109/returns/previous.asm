bench_floor:
0000  d65f03c0  ret

returns_reduce:
0000  d3401c00  ubfx      x0, x0, #0, #8
0004  d65f03c0  ret

returns_narrow:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100000dd  adr       x29, 0x1000016c4
0010  d63f03a0  blr       x29
0014  f94003fd  ldr       x29, [sp]
0018  f94007fe  ldr       x30, [sp, #0x8]
001c  910183ff  add       sp, sp, #0x60
0020  d65f03c0  ret
0024  14000001  b         +0x28
0028  14000001  b         +0x2c
002c  d3401c00  ubfx      x0, x0, #0, #8
0030  d65f03c0  ret

returns_bucket:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000013d  adr       x29, 0x100001690
0010  d63f03a0  blr       x29
0014  aa0003e2  mov       x2, x0
0018  d2800001  mov       x1, #0x0
001c  aa0103e0  mov       x0, x1
0020  f94003fd  ldr       x29, [sp]
0024  f94007fe  ldr       x30, [sp, #0x8]
0028  910183ff  add       sp, sp, #0x60
002c  d65f03c0  ret
0030  14000001  b         +0x34
0034  14000001  b         +0x38
0038  d3401c00  ubfx      x0, x0, #0, #8
003c  d65f03c0  ret

returns_pair:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f4  str       x20, [sp]
0008  f90007f6  str       x22, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  100002dd  adr       x29, 0x10000174c
0018  d2800002  mov       x2, #0x0
001c  aa0103f4  mov       x20, x1
0020  aa0203e7  mov       x7, x2
0024  d63f03a0  blr       x29
0028  aa1403e1  mov       x1, x20
002c  aa0003e3  mov       x3, x0
0030  d2800022  mov       x2, #0x1
0034  aa0303f6  mov       x22, x3
0038  aa0103e0  mov       x0, x1
003c  aa0203e7  mov       x7, x2
0040  d63f03a0  blr       x29
0044  aa1603e3  mov       x3, x22
0048  aa0003e4  mov       x4, x0
004c  8b040062  add       x2, x3, x4
0050  aa0203e0  mov       x0, x2
0054  f94003f4  ldr       x20, [sp]
0058  f94007f6  ldr       x22, [sp, #0x8]
005c  f9400bfd  ldr       x29, [sp, #0x10]
0060  f9400ffe  ldr       x30, [sp, #0x18]
0064  910183ff  add       sp, sp, #0x60
0068  d65f03c0  ret
006c  b4000067  cbz       x7, +0x78
0070  d10004e7  sub       x7, x7, #0x1
0074  14000002  b         +0x7c
0078  14000002  b         +0x80
007c  1400000c  b         +0xac
0080  d10183ff  sub       sp, sp, #0x60
0084  f90003fd  str       x29, [sp]
0088  f90007fe  str       x30, [sp, #0x8]
008c  100000dd  adr       x29, 0x100001784
0090  d63f03a0  blr       x29
0094  f94003fd  ldr       x29, [sp]
0098  f94007fe  ldr       x30, [sp, #0x8]
009c  910183ff  add       sp, sp, #0x60
00a0  d65f03c0  ret
00a4  14000001  b         +0xa8
00a8  14000001  b         +0xac
00ac  d3401c00  ubfx      x0, x0, #0, #8
00b0  d65f03c0  ret
