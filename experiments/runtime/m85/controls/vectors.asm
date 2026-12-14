bench_floor:
0000  d65f03c0  ret

bench_madd:
0000  9b000820  madd      x0, x1, x0, x2
0004  d65f03c0  ret

bench_smax:
0000  eb01001f  cmp       x0, x1
0004  9a81c000  csel      x0, x0, x1, gt
0008  d65f03c0  ret

bench_sum_six:
0000  8b000028  add       x8, x1, x0
0004  8b030049  add       x9, x2, x3
0008  8b090108  add       x8, x8, x9
000c  8b050089  add       x9, x4, x5
0010  8b090100  add       x0, x8, x9
0014  d65f03c0  ret

bench_read32:
0000  eb020028  subs      x8, x1, x2
0004  540000a3  b.lo      +0x18
0008  f100111f  cmp       x8, #0x4
000c  54000063  b.lo      +0x18
0010  b8626808  ldr       w8, [x0, x2]
0014  5ac00903  rev       w3, w8
0018  aa0303e0  mov       x0, x3
001c  d65f03c0  ret

bench_find_byte:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0103f3  mov       x19, x1
0010  f103fc5f  cmp       x2, #0xff
0014  54000108  b.hi      +0x34
0018  aa0003f4  mov       x20, x0
001c  aa0203e1  mov       x1, x2
0020  aa1303e2  mov       x2, x19
0024  94000094  bl        memchr.stub
0028  cb140008  sub       x8, x0, x20
002c  f100001f  cmp       x0, #0x0
0030  9a880273  csel      x19, x19, x8, eq
0034  aa1303e0  mov       x0, x19
0038  a9417bfd  ldp       x29, x30, [sp, #0x10]
003c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0040  d65f03c0  ret

bench_common_prefix:
0000  eb03003f  cmp       x1, x3
0004  d2800008  mov       x8, #0x0
0008  9a833029  csel      x9, x1, x3, lo
000c  b4000129  cbz       x9, +0x30
0010  3868680a  ldrb      w10, [x0, x8]
0014  3868684b  ldrb      w11, [x2, x8]
0018  6b0b015f  cmp       w10, w11
001c  540000a1  b.ne      +0x30
0020  91000508  add       x8, x8, #0x1
0024  eb08013f  cmp       x9, x8
0028  54ffff41  b.ne      +0x10
002c  aa0903e8  mov       x8, x9
0030  aa0803e0  mov       x0, x8
0034  d65f03c0  ret

bench_sum_bytes:
0000  d2800008  mov       x8, #0x0
0004  b40000a1  cbz       x1, +0x18
0008  38401409  ldrb      w9, [x0], #0x1
000c  8b090108  add       x8, x8, x9
0010  f1000421  subs      x1, x1, #0x1
0014  54ffffa1  b.ne      +0x8
0018  aa0803e0  mov       x0, x8
001c  d65f03c0  ret

bench_copy:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0103f3  mov       x19, x1
0010  aa0003e1  mov       x1, x0
0014  aa0203e0  mov       x0, x2
0018  aa1303e2  mov       x2, x19
001c  94000072  bl        memcpy.stub
0020  aa1303e0  mov       x0, x19
0024  a9417bfd  ldp       x29, x30, [sp, #0x10]
0028  a8c24ff4  ldp       x20, x19, [sp], #0x20
002c  d65f03c0  ret

bench_upper:
0000  b4000141  cbz       x1, +0x28
0004  aa0103e8  mov       x8, x1
0008  38401409  ldrb      w9, [x0], #0x1
000c  5101852a  sub       w10, w9, #0x61
0010  5100812b  sub       w11, w9, #0x20
0014  7100695f  cmp       w10, #0x1a
0018  1a893169  csel      w9, w11, w9, lo
001c  38001449  strb      w9, [x2], #0x1
0020  f1000508  subs      x8, x8, #0x1
0024  54ffff21  b.ne      +0x8
0028  aa0103e0  mov       x0, x1
002c  d65f03c0  ret

bench_fill:
0000  b40000a1  cbz       x1, +0x14
0004  aa0103e8  mov       x8, x1
0008  f8008402  str       x2, [x0], #0x8
000c  f1000508  subs      x8, x8, #0x1
0010  54ffffc1  b.ne      +0x8
0014  aa0103e0  mov       x0, x1
0018  d65f03c0  ret

bench_reverse:
0000  f100083f  cmp       x1, #0x2
0004  540007e3  b.lo      +0x100
0008  d2800009  mov       x9, #0x0
000c  d341fc2c  lsr       x12, x1, #1
0010  d100058b  sub       x11, x12, #0x1
0014  b201f3e8  mov       x8, #-0x5555555555555556
0018  f2955568  movk      x8, #0xaaab
001c  9bc87d68  umulh     x8, x11, x8
0020  d342fd08  lsr       x8, x8, #2
0024  528000ca  mov       w10, #0x6
0028  9b0aad08  msub      x8, x8, x10, x11
002c  9100050a  add       x10, x8, #0x1
0030  f100195f  cmp       x10, #0x6
0034  9a8807e8  csinc     x8, xzr, x8, eq
0038  f100157f  cmp       x11, #0x5
003c  54000483  b.lo      +0xcc
0040  d2800009  mov       x9, #0x0
0044  8b010c0b  add       x11, x0, x1, lsl #3
0048  cb08018c  sub       x12, x12, x8
004c  9100600d  add       x13, x0, #0x18
0050  d100616e  sub       x14, x11, #0x18
0054  f85e81af  ldur      x15, [x13, #-0x18]
0058  f94009d0  ldr       x16, [x14, #0x10]
005c  f81e81b0  stur      x16, [x13, #-0x18]
0060  f90009cf  str       x15, [x14, #0x10]
0064  d27fed2f  eor       x15, x9, #0x1ffffffffffffffe
0068  f86f7970  ldr       x16, [x11, x15, lsl #3]
006c  f85f01b1  ldur      x17, [x13, #-0x10]
0070  f81f01b0  stur      x16, [x13, #-0x10]
0074  f82f7971  str       x17, [x11, x15, lsl #3]
0078  f85f81af  ldur      x15, [x13, #-0x8]
007c  f94001d0  ldr       x16, [x14]
0080  f81f81b0  stur      x16, [x13, #-0x8]
0084  f90001cf  str       x15, [x14]
0088  f94001af  ldr       x15, [x13]
008c  f85f81d0  ldur      x16, [x14, #-0x8]
0090  f90001b0  str       x16, [x13]
0094  f81f81cf  stur      x15, [x14, #-0x8]
0098  f94005af  ldr       x15, [x13, #0x8]
009c  f85f01d0  ldur      x16, [x14, #-0x10]
00a0  f90005b0  str       x16, [x13, #0x8]
00a4  f81f01cf  stur      x15, [x14, #-0x10]
00a8  f94009af  ldr       x15, [x13, #0x10]
00ac  f85e81d0  ldur      x16, [x14, #-0x18]
00b0  f90009b0  str       x16, [x13, #0x10]
00b4  f81e81cf  stur      x15, [x14, #-0x18]
00b8  91001929  add       x9, x9, #0x6
00bc  9100c1ad  add       x13, x13, #0x30
00c0  d100c1ce  sub       x14, x14, #0x30
00c4  eb09019f  cmp       x12, x9
00c8  54fffc61  b.ne      +0x54
00cc  f100195f  cmp       x10, #0x6
00d0  54000180  b.eq      +0x100
00d4  d37df12a  lsl       x10, x9, #3
00d8  cb0a0009  sub       x9, x0, x10
00dc  8b010d29  add       x9, x9, x1, lsl #3
00e0  d1002129  sub       x9, x9, #0x8
00e4  8b0a000a  add       x10, x0, x10
00e8  f940014b  ldr       x11, [x10]
00ec  f940012c  ldr       x12, [x9]
00f0  f800854c  str       x12, [x10], #0x8
00f4  f81f852b  str       x11, [x9], #-0x8
00f8  f1000508  subs      x8, x8, #0x1
00fc  54ffff61  b.ne      +0xe8
0100  aa0103e0  mov       x0, x1
0104  d65f03c0  ret
