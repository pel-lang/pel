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
0000  f103fc5f  cmp       x2, #0xff
0004  54000128  b.hi      +0x28
0008  b4000101  cbz       x1, +0x28
000c  d2800008  mov       x8, #0x0
0010  38686809  ldrb      w9, [x0, x8]
0014  eb02013f  cmp       x9, x2
0018  540000c0  b.eq      +0x30
001c  91000508  add       x8, x8, #0x1
0020  eb08003f  cmp       x1, x8
0024  54ffff61  b.ne      +0x10
0028  aa0103e0  mov       x0, x1
002c  d65f03c0  ret
0030  aa0803e0  mov       x0, x8
0034  d65f03c0  ret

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
0000  b4000101  cbz       x1, +0x20
0004  6dbe2beb  stp       d11, d10, [sp, #-0x20]!
0008  6d0123e9  stp       d9, d8, [sp, #0x10]
000c  f100203f  cmp       x1, #0x8
0010  540000c2  b.hs      +0x28
0014  d2800009  mov       x9, #0x0
0018  d2800008  mov       x8, #0x0
001c  1400006f  b         +0x1d8
0020  d2800000  mov       x0, #0x0
0024  d65f03c0  ret
0028  9000000a  adrp      x10, 0x100002000
002c  9000000b  adrp      x11, 0x100002000
0030  f100803f  cmp       x1, #0x20
0034  54000082  b.hs      +0x44
0038  d2800008  mov       x8, #0x0
003c  d2800009  mov       x9, #0x0
0040  1400004b  b         +0x16c
0044  6f00e400  movi.2d   v0, #0000000000000000
0048  927be829  and       x9, x1, #0xffffffffffffffe0
004c  6f00e401  movi.2d   v1, #0000000000000000
0050  91004008  add       x8, x0, #0x10
0054  6f00e402  movi.2d   v2, #0000000000000000
0058  3dc31945  ldr       q5, [x10, #0xc60]
005c  6f00e404  movi.2d   v4, #0000000000000000
0060  3dc31d70  ldr       q16, [x11, #0xc70]
0064  9000000c  adrp      x12, 0x100002000
0068  3dc32192  ldr       q18, [x12, #0xc80]
006c  6f00e403  movi.2d   v3, #0000000000000000
0070  6f00e407  movi.2d   v7, #0000000000000000
0074  6f00e406  movi.2d   v6, #0000000000000000
0078  6f00e413  movi.2d   v19, #0000000000000000
007c  9000000c  adrp      x12, 0x100002000
0080  3dc32597  ldr       q23, [x12, #0xc90]
0084  6f00e411  movi.2d   v17, #0000000000000000
0088  aa0903ec  mov       x12, x9
008c  6f00e416  movi.2d   v22, #0000000000000000
0090  6f00e415  movi.2d   v21, #0000000000000000
0094  6f00e41a  movi.2d   v26, #0000000000000000
0098  6f00e414  movi.2d   v20, #0000000000000000
009c  6f00e419  movi.2d   v25, #0000000000000000
00a0  6f00e418  movi.2d   v24, #0000000000000000
00a4  6f00e41b  movi.2d   v27, #0000000000000000
00a8  ad7ff51c  ldp       q28, q29, [x8, #-0x10]
00ac  4e05039e  tbl.16b   v30, { v28 }, v5
00b0  4e10039f  tbl.16b   v31, { v28 }, v16
00b4  4e120388  tbl.16b   v8, { v28 }, v18
00b8  4e17039c  tbl.16b   v28, { v28 }, v23
00bc  4e0503a9  tbl.16b   v9, { v29 }, v5
00c0  4e1003aa  tbl.16b   v10, { v29 }, v16
00c4  4e1203ab  tbl.16b   v11, { v29 }, v18
00c8  4e1703bd  tbl.16b   v29, { v29 }, v23
00cc  6ebf1021  uaddw2.2d v1, v1, v31
00d0  6ebe1084  uaddw2.2d v4, v4, v30
00d4  2ebe1042  uaddw.2d  v2, v2, v30
00d8  2ebf1000  uaddw.2d  v0, v0, v31
00dc  2ea81063  uaddw.2d  v3, v3, v8
00e0  6ea810e7  uaddw2.2d v7, v7, v8
00e4  2ebc10c6  uaddw.2d  v6, v6, v28
00e8  6ebc1273  uaddw2.2d v19, v19, v28
00ec  6eaa12d6  uaddw2.2d v22, v22, v10
00f0  6ea9135a  uaddw2.2d v26, v26, v9
00f4  2ea912b5  uaddw.2d  v21, v21, v9
00f8  2eaa1231  uaddw.2d  v17, v17, v10
00fc  2eab1294  uaddw.2d  v20, v20, v11
0100  6eab1339  uaddw2.2d v25, v25, v11
0104  2ebd1318  uaddw.2d  v24, v24, v29
0108  91008108  add       x8, x8, #0x20
010c  6ebd137b  uaddw2.2d v27, v27, v29
0110  f100818c  subs      x12, x12, #0x20
0114  54fffca1  b.ne      +0xa8
0118  4ee48744  add.2d    v4, v26, v4
011c  4ef38765  add.2d    v5, v27, v19
0120  4ee186c1  add.2d    v1, v22, v1
0124  4ee78727  add.2d    v7, v25, v7
0128  4ee286a2  add.2d    v2, v21, v2
012c  4ee68706  add.2d    v6, v24, v6
0130  4ee08620  add.2d    v0, v17, v0
0134  4ee38683  add.2d    v3, v20, v3
0138  4ee38400  add.2d    v0, v0, v3
013c  4ee68442  add.2d    v2, v2, v6
0140  4ee28400  add.2d    v0, v0, v2
0144  4ee78421  add.2d    v1, v1, v7
0148  4ee58482  add.2d    v2, v4, v5
014c  4ee28421  add.2d    v1, v1, v2
0150  4ee18400  add.2d    v0, v0, v1
0154  5ef1b800  addp.2d   d0, v0
0158  9e660008  fmov      x8, d0
015c  eb01013f  cmp       x9, x1
0160  54000480  b.eq      +0x1f0
0164  f27d043f  tst       x1, #0x18
0168  54000380  b.eq      +0x1d8
016c  aa0903ec  mov       x12, x9
0170  927df029  and       x9, x1, #0xfffffffffffffff8
0174  6f00e400  movi.2d   v0, #0000000000000000
0178  6f00e401  movi.2d   v1, #0000000000000000
017c  4e081d01  mov.d     v1[0], x8
0180  8b0c0008  add       x8, x0, x12
0184  cb09018c  sub       x12, x12, x9
0188  3dc31942  ldr       q2, [x10, #0xc60]
018c  3dc31d63  ldr       q3, [x11, #0xc70]
0190  6f00e404  movi.2d   v4, #0000000000000000
0194  6f00e405  movi.2d   v5, #0000000000000000
0198  fc408506  ldr       d6, [x8], #0x8
019c  4e0200c7  tbl.16b   v7, { v6 }, v2
01a0  4e0300c6  tbl.16b   v6, { v6 }, v3
01a4  6ea710a5  uaddw2.2d v5, v5, v7
01a8  6ea61000  uaddw2.2d v0, v0, v6
01ac  2ea71084  uaddw.2d  v4, v4, v7
01b0  2ea61021  uaddw.2d  v1, v1, v6
01b4  b100218c  adds      x12, x12, #0x8
01b8  54ffff01  b.ne      +0x198
01bc  4ee48421  add.2d    v1, v1, v4
01c0  4ee58400  add.2d    v0, v0, v5
01c4  4ee08420  add.2d    v0, v1, v0
01c8  5ef1b800  addp.2d   d0, v0
01cc  9e660008  fmov      x8, d0
01d0  eb01013f  cmp       x9, x1
01d4  540000e0  b.eq      +0x1f0
01d8  cb09002a  sub       x10, x1, x9
01dc  8b090009  add       x9, x0, x9
01e0  3840152b  ldrb      w11, [x9], #0x1
01e4  8b0b0108  add       x8, x8, x11
01e8  f100054a  subs      x10, x10, #0x1
01ec  54ffffa1  b.ne      +0x1e0
01f0  6d4123e9  ldp       d9, d8, [sp, #0x10]
01f4  6cc22beb  ldp       d11, d10, [sp], #0x20
01f8  aa0803e0  mov       x0, x8
01fc  d65f03c0  ret

bench_copy:
0000  b4000521  cbz       x1, +0xa4
0004  f100203f  cmp       x1, #0x8
0008  54000062  b.hs      +0x14
000c  d2800008  mov       x8, #0x0
0010  1400001e  b         +0x88
0014  f101003f  cmp       x1, #0x40
0018  54000062  b.hs      +0x24
001c  d2800008  mov       x8, #0x0
0020  1400000f  b         +0x5c
0024  927ae428  and       x8, x1, #0xffffffffffffffc0
0028  91008009  add       x9, x0, #0x20
002c  9100804a  add       x10, x2, #0x20
0030  aa0803eb  mov       x11, x8
0034  ad7f0520  ldp       q0, q1, [x9, #-0x20]
0038  acc20d22  ldp       q2, q3, [x9], #0x40
003c  ad3f0540  stp       q0, q1, [x10, #-0x20]
0040  ac820d42  stp       q2, q3, [x10], #0x40
0044  f101016b  subs      x11, x11, #0x40
0048  54ffff61  b.ne      +0x34
004c  eb01011f  cmp       x8, x1
0050  540002a0  b.eq      +0xa4
0054  f27d083f  tst       x1, #0x38
0058  54000180  b.eq      +0x88
005c  aa0803eb  mov       x11, x8
0060  927df028  and       x8, x1, #0xfffffffffffffff8
0064  8b0b0009  add       x9, x0, x11
0068  8b0b004a  add       x10, x2, x11
006c  cb08016b  sub       x11, x11, x8
0070  fc408520  ldr       d0, [x9], #0x8
0074  fc008540  str       d0, [x10], #0x8
0078  b100216b  adds      x11, x11, #0x8
007c  54ffffa1  b.ne      +0x70
0080  eb01011f  cmp       x8, x1
0084  54000100  b.eq      +0xa4
0088  cb080029  sub       x9, x1, x8
008c  8b08004a  add       x10, x2, x8
0090  8b080008  add       x8, x0, x8
0094  3840150b  ldrb      w11, [x8], #0x1
0098  3800154b  strb      w11, [x10], #0x1
009c  f1000529  subs      x9, x9, #0x1
00a0  54ffffa1  b.ne      +0x94
00a4  aa0103e0  mov       x0, x1
00a8  d65f03c0  ret

bench_upper:
0000  b40008e1  cbz       x1, +0x11c
0004  f100203f  cmp       x1, #0x8
0008  54000062  b.hs      +0x14
000c  d2800008  mov       x8, #0x0
0010  14000038  b         +0xf0
0014  f101003f  cmp       x1, #0x40
0018  54000062  b.hs      +0x24
001c  d2800008  mov       x8, #0x0
0020  14000022  b         +0xa8
0024  927ae428  and       x8, x1, #0xffffffffffffffc0
0028  91008009  add       x9, x0, #0x20
002c  9100804a  add       x10, x2, #0x20
0030  4f04e7e0  movi.16b  v0, #0x9f
0034  4f00e741  movi.16b  v1, #0x1a
0038  4f07e402  movi.16b  v2, #0xe0
003c  aa0803eb  mov       x11, x8
0040  ad7f1123  ldp       q3, q4, [x9, #-0x20]
0044  acc21925  ldp       q5, q6, [x9], #0x40
0048  4e208467  add.16b   v7, v3, v0
004c  4e208490  add.16b   v16, v4, v0
0050  4e2084b1  add.16b   v17, v5, v0
0054  4e2084d2  add.16b   v18, v6, v0
0058  6e273427  cmhi.16b  v7, v1, v7
005c  6e303430  cmhi.16b  v16, v1, v16
0060  6e313431  cmhi.16b  v17, v1, v17
0064  6e323432  cmhi.16b  v18, v1, v18
0068  4e221ce7  and.16b   v7, v7, v2
006c  4e278463  add.16b   v3, v3, v7
0070  4e221e07  and.16b   v7, v16, v2
0074  4e278484  add.16b   v4, v4, v7
0078  4e221e27  and.16b   v7, v17, v2
007c  4e2784a5  add.16b   v5, v5, v7
0080  4e221e47  and.16b   v7, v18, v2
0084  ad3f1143  stp       q3, q4, [x10, #-0x20]
0088  4e2784c3  add.16b   v3, v6, v7
008c  ac820d45  stp       q5, q3, [x10], #0x40
0090  f101016b  subs      x11, x11, #0x40
0094  54fffd61  b.ne      +0x40
0098  eb01011f  cmp       x8, x1
009c  54000400  b.eq      +0x11c
00a0  f27d083f  tst       x1, #0x38
00a4  54000260  b.eq      +0xf0
00a8  aa0803eb  mov       x11, x8
00ac  927df028  and       x8, x1, #0xfffffffffffffff8
00b0  8b0b0009  add       x9, x0, x11
00b4  8b0b004a  add       x10, x2, x11
00b8  cb08016b  sub       x11, x11, x8
00bc  0f04e7e0  movi.8b   v0, #0x9f
00c0  0f00e741  movi.8b   v1, #0x1a
00c4  0f07e402  movi.8b   v2, #0xe0
00c8  fc408523  ldr       d3, [x9], #0x8
00cc  0e208464  add.8b    v4, v3, v0
00d0  2e243424  cmhi.8b   v4, v1, v4
00d4  0e221c84  and.8b    v4, v4, v2
00d8  0e248463  add.8b    v3, v3, v4
00dc  fc008543  str       d3, [x10], #0x8
00e0  b100216b  adds      x11, x11, #0x8
00e4  54ffff21  b.ne      +0xc8
00e8  eb01011f  cmp       x8, x1
00ec  54000180  b.eq      +0x11c
00f0  cb080029  sub       x9, x1, x8
00f4  8b08004a  add       x10, x2, x8
00f8  8b080008  add       x8, x0, x8
00fc  3840150b  ldrb      w11, [x8], #0x1
0100  5101856c  sub       w12, w11, #0x61
0104  5100816d  sub       w13, w11, #0x20
0108  7100699f  cmp       w12, #0x1a
010c  1a8b31ab  csel      w11, w13, w11, lo
0110  3800154b  strb      w11, [x10], #0x1
0114  f1000529  subs      x9, x9, #0x1
0118  54ffff21  b.ne      +0xfc
011c  aa0103e0  mov       x0, x1
0120  d65f03c0  ret

bench_fill:
0000  b4000281  cbz       x1, +0x50
0004  f1001c3f  cmp       x1, #0x7
0008  54000068  b.hi      +0x14
000c  d2800008  mov       x8, #0x0
0010  1400000b  b         +0x3c
0014  927df028  and       x8, x1, #0xfffffffffffffff8
0018  4e080c40  dup.2d    v0, x2
001c  91008009  add       x9, x0, #0x20
0020  aa0803ea  mov       x10, x8
0024  ad3f0120  stp       q0, q0, [x9, #-0x20]
0028  ac820120  stp       q0, q0, [x9], #0x40
002c  f100214a  subs      x10, x10, #0x8
0030  54ffffa1  b.ne      +0x24
0034  eb01011f  cmp       x8, x1
0038  540000c0  b.eq      +0x50
003c  cb080029  sub       x9, x1, x8
0040  8b080c08  add       x8, x0, x8, lsl #3
0044  f8008502  str       x2, [x8], #0x8
0048  f1000529  subs      x9, x9, #0x1
004c  54ffffc1  b.ne      +0x44
0050  aa0103e0  mov       x0, x1
0054  d65f03c0  ret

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
