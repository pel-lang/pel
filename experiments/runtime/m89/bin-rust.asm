bench_floor:
0000  d65f03c0  ret

bench_madd:
0000  9b000820  madd      x0, x1, x0, x2
0004  d65f03c0  ret

bench_smax:
0000  eb00003f  cmp       x1, x0
0004  9a80c020  csel      x0, x1, x0, gt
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
0024  940000f0  bl        memchr.stub
0028  cb140008  sub       x8, x0, x20
002c  f100001f  cmp       x0, #0x0
0030  9a880273  csel      x19, x19, x8, eq
0034  aa1303e0  mov       x0, x19
0038  a9417bfd  ldp       x29, x30, [sp, #0x10]
003c  a8c24ff4  ldp       x20, x19, [sp], #0x20
0040  d65f03c0  ret

bench_common_prefix:
0000  eb01007f  cmp       x3, x1
0004  d2800008  mov       x8, #0x0
0008  9a813069  csel      x9, x3, x1, lo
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
0000  b40000c1  cbz       x1, +0x18
0004  f100403f  cmp       x1, #0x10
0008  540000e2  b.hs      +0x24
000c  d2800009  mov       x9, #0x0
0010  d2800008  mov       x8, #0x0
0014  14000040  b         +0x114
0018  d2800008  mov       x8, #0x0
001c  aa0803e0  mov       x0, x8
0020  d65f03c0  ret
0024  f101003f  cmp       x1, #0x40
0028  54000082  b.hs      +0x38
002c  d2800009  mov       x9, #0x0
0030  d2800008  mov       x8, #0x0
0034  14000026  b         +0xcc
0038  927c042a  and       x10, x1, #0x30
003c  927ae429  and       x9, x1, #0xffffffffffffffc0
0040  91008008  add       x8, x0, #0x20
0044  6f00e400  movi.2d   v0, #0000000000000000
0048  4f00e421  movi.16b  v1, #0x1
004c  927ae42b  and       x11, x1, #0xffffffffffffffc0
0050  6f00e402  movi.2d   v2, #0000000000000000
0054  6f00e403  movi.2d   v3, #0000000000000000
0058  6f00e404  movi.2d   v4, #0000000000000000
005c  ad7f1905  ldp       q5, q6, [x8, #-0x20]
0060  acc24107  ldp       q7, q16, [x8], #0x40
0064  6f00e411  movi.2d   v17, #0000000000000000
0068  6e8194b1  udot.4s   v17, v5, v1
006c  2eb11000  uaddw.2d  v0, v0, v17
0070  6eb11000  uaddw2.2d v0, v0, v17
0074  6f00e405  movi.2d   v5, #0000000000000000
0078  6e8194c5  udot.4s   v5, v6, v1
007c  2ea51042  uaddw.2d  v2, v2, v5
0080  6ea51042  uaddw2.2d v2, v2, v5
0084  6f00e405  movi.2d   v5, #0000000000000000
0088  6e8194e5  udot.4s   v5, v7, v1
008c  2ea51063  uaddw.2d  v3, v3, v5
0090  6ea51063  uaddw2.2d v3, v3, v5
0094  6f00e405  movi.2d   v5, #0000000000000000
0098  6e819605  udot.4s   v5, v16, v1
009c  2ea51084  uaddw.2d  v4, v4, v5
00a0  6ea51084  uaddw2.2d v4, v4, v5
00a4  f101016b  subs      x11, x11, #0x40
00a8  54fffda1  b.ne      +0x5c
00ac  4ee08440  add.2d    v0, v2, v0
00b0  4ee38481  add.2d    v1, v4, v3
00b4  4ee08420  add.2d    v0, v1, v0
00b8  5ef1b800  addp.2d   d0, v0
00bc  9e660008  fmov      x8, d0
00c0  eb09003f  cmp       x1, x9
00c4  54000340  b.eq      +0x12c
00c8  b400026a  cbz       x10, +0x114
00cc  aa0903ea  mov       x10, x9
00d0  927cec29  and       x9, x1, #0xfffffffffffffff0
00d4  6f00e400  movi.2d   v0, #0000000000000000
00d8  4e081d00  mov.d     v0[0], x8
00dc  cb090148  sub       x8, x10, x9
00e0  8b0a000a  add       x10, x0, x10
00e4  4f00e421  movi.16b  v1, #0x1
00e8  3cc10542  ldr       q2, [x10], #0x10
00ec  6f00e403  movi.2d   v3, #0000000000000000
00f0  6e819443  udot.4s   v3, v2, v1
00f4  2ea31000  uaddw.2d  v0, v0, v3
00f8  6ea31000  uaddw2.2d v0, v0, v3
00fc  b1004108  adds      x8, x8, #0x10
0100  54ffff41  b.ne      +0xe8
0104  5ef1b800  addp.2d   d0, v0
0108  9e660008  fmov      x8, d0
010c  eb09003f  cmp       x1, x9
0110  540000e0  b.eq      +0x12c
0114  cb09002a  sub       x10, x1, x9
0118  8b090009  add       x9, x0, x9
011c  3840152b  ldrb      w11, [x9], #0x1
0120  8b0b0108  add       x8, x8, x11
0124  f100054a  subs      x10, x10, #0x1
0128  54ffffa1  b.ne      +0x11c
012c  aa0803e0  mov       x0, x8
0130  d65f03c0  ret

bench_copy:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0103f3  mov       x19, x1
0010  aa0003e1  mov       x1, x0
0014  aa0203e0  mov       x0, x2
0018  aa1303e2  mov       x2, x19
001c  9400011a  bl        memcpy.stub
0020  aa1303e0  mov       x0, x19
0024  a9417bfd  ldp       x29, x30, [sp, #0x10]
0028  a8c24ff4  ldp       x20, x19, [sp], #0x20
002c  d65f03c0  ret

bench_upper:
0000  b4000941  cbz       x1, +0x128
0004  d2800008  mov       x8, #0x0
0008  f100203f  cmp       x1, #0x8
000c  54000763  b.lo      +0xf8
0010  cb000049  sub       x9, x2, x0
0014  f101013f  cmp       x9, #0x40
0018  54000703  b.lo      +0xf8
001c  f101003f  cmp       x1, #0x40
0020  54000062  b.hs      +0x2c
0024  d2800008  mov       x8, #0x0
0028  14000022  b         +0xb0
002c  927d0829  and       x9, x1, #0x38
0030  927ae428  and       x8, x1, #0xffffffffffffffc0
0034  9100804a  add       x10, x2, #0x20
0038  9100800b  add       x11, x0, #0x20
003c  4f04e7e0  movi.16b  v0, #0x9f
0040  4f00e741  movi.16b  v1, #0x1a
0044  4f01e402  movi.16b  v2, #0x20
0048  927ae42c  and       x12, x1, #0xffffffffffffffc0
004c  ad7f1163  ldp       q3, q4, [x11, #-0x20]
0050  acc21965  ldp       q5, q6, [x11], #0x40
0054  4e208467  add.16b   v7, v3, v0
0058  4e208490  add.16b   v16, v4, v0
005c  4e2084b1  add.16b   v17, v5, v0
0060  4e2084d2  add.16b   v18, v6, v0
0064  6e273427  cmhi.16b  v7, v1, v7
0068  6e303430  cmhi.16b  v16, v1, v16
006c  6e313431  cmhi.16b  v17, v1, v17
0070  6e323432  cmhi.16b  v18, v1, v18
0074  4e221ce7  and.16b   v7, v7, v2
0078  4e221e10  and.16b   v16, v16, v2
007c  4e221e31  and.16b   v17, v17, v2
0080  4e221e52  and.16b   v18, v18, v2
0084  6e231ce3  eor.16b   v3, v7, v3
0088  6e241e04  eor.16b   v4, v16, v4
008c  6e251e25  eor.16b   v5, v17, v5
0090  ad3f1143  stp       q3, q4, [x10, #-0x20]
0094  6e261e43  eor.16b   v3, v18, v6
0098  ac820d45  stp       q5, q3, [x10], #0x40
009c  f101018c  subs      x12, x12, #0x40
00a0  54fffd61  b.ne      +0x4c
00a4  eb08003f  cmp       x1, x8
00a8  54000400  b.eq      +0x128
00ac  b4000269  cbz       x9, +0xf8
00b0  aa0803eb  mov       x11, x8
00b4  927df028  and       x8, x1, #0xfffffffffffffff8
00b8  cb080169  sub       x9, x11, x8
00bc  8b0b000a  add       x10, x0, x11
00c0  8b0b004b  add       x11, x2, x11
00c4  0f04e7e0  movi.8b   v0, #0x9f
00c8  0f00e741  movi.8b   v1, #0x1a
00cc  0f01e402  movi.8b   v2, #0x20
00d0  fc408543  ldr       d3, [x10], #0x8
00d4  0e208464  add.8b    v4, v3, v0
00d8  2e243424  cmhi.8b   v4, v1, v4
00dc  0e221c84  and.8b    v4, v4, v2
00e0  2e231c83  eor.8b    v3, v4, v3
00e4  fc008563  str       d3, [x11], #0x8
00e8  b1002129  adds      x9, x9, #0x8
00ec  54ffff21  b.ne      +0xd0
00f0  eb08003f  cmp       x1, x8
00f4  540001a0  b.eq      +0x128
00f8  cb080029  sub       x9, x1, x8
00fc  8b08004a  add       x10, x2, x8
0100  8b080008  add       x8, x0, x8
0104  5280040b  mov       w11, #0x20
0108  3840150c  ldrb      w12, [x8], #0x1
010c  5101858d  sub       w13, w12, #0x61
0110  710069bf  cmp       w13, #0x1a
0114  1a9f316d  csel      w13, w11, wzr, lo
0118  4a0c01ac  eor       w12, w13, w12
011c  3800154c  strb      w12, [x10], #0x1
0120  f1000529  subs      x9, x9, #0x1
0124  54ffff21  b.ne      +0x108
0128  aa0103e0  mov       x0, x1
012c  d65f03c0  ret

bench_fill:
0000  b40002e1  cbz       x1, +0x5c
0004  d37df029  lsl       x9, x1, #3
0008  d100212a  sub       x10, x9, #0x8
000c  aa0003e8  mov       x8, x0
0010  f100e15f  cmp       x10, #0x38
0014  540001c3  b.lo      +0x4c
0018  d343fd48  lsr       x8, x10, #3
001c  9100050a  add       x10, x8, #0x1
0020  927de94b  and       x11, x10, #0x3ffffffffffffff8
0024  8b0b0c08  add       x8, x0, x11, lsl #3
0028  4e080c40  dup.2d    v0, x2
002c  9100800c  add       x12, x0, #0x20
0030  927de94d  and       x13, x10, #0x3ffffffffffffff8
0034  ad3f0180  stp       q0, q0, [x12, #-0x20]
0038  ac820180  stp       q0, q0, [x12], #0x40
003c  f10021ad  subs      x13, x13, #0x8
0040  54ffffa1  b.ne      +0x34
0044  eb0b015f  cmp       x10, x11
0048  540000a0  b.eq      +0x5c
004c  8b090009  add       x9, x0, x9
0050  f8008502  str       x2, [x8], #0x8
0054  eb09011f  cmp       x8, x9
0058  54ffffc1  b.ne      +0x50
005c  aa0103e0  mov       x0, x1
0060  d65f03c0  ret

bench_reverse:
0000  d341fc28  lsr       x8, x1, #1
0004  b4000488  cbz       x8, +0x94
0008  f100203f  cmp       x1, #0x8
000c  54000062  b.hs      +0x18
0010  d2800009  mov       x9, #0x0
0014  14000014  b         +0x64
0018  927ef109  and       x9, x8, #0x7ffffffffffffffc
001c  9100400a  add       x10, x0, #0x10
0020  8b010c0b  add       x11, x0, x1, lsl #3
0024  d100416b  sub       x11, x11, #0x10
0028  927ef10c  and       x12, x8, #0x7ffffffffffffffc
002c  ad7f8540  ldp       q0, q1, [x10, #-0x10]
0030  ad7f8963  ldp       q3, q2, [x11, #-0x10]
0034  6e024042  ext.16b   v2, v2, v2, #0x8
0038  6e034063  ext.16b   v3, v3, v3, #0x8
003c  ad3f8d42  stp       q2, q3, [x10, #-0x10]
0040  6e004000  ext.16b   v0, v0, v0, #0x8
0044  6e014021  ext.16b   v1, v1, v1, #0x8
0048  ad3f8161  stp       q1, q0, [x11, #-0x10]
004c  9100814a  add       x10, x10, #0x20
0050  d100816b  sub       x11, x11, #0x20
0054  d100118c  sub       x12, x12, #0x4
0058  b5fffeac  cbnz      x12, +0x2c
005c  eb09011f  cmp       x8, x9
0060  540001a0  b.eq      +0x94
0064  cb090108  sub       x8, x8, x9
0068  d37df12a  lsl       x10, x9, #3
006c  8b0a0009  add       x9, x0, x10
0070  cb0a000a  sub       x10, x0, x10
0074  8b010d4a  add       x10, x10, x1, lsl #3
0078  d100214a  sub       x10, x10, #0x8
007c  f940012b  ldr       x11, [x9]
0080  f940014c  ldr       x12, [x10]
0084  f800852c  str       x12, [x9], #0x8
0088  f81f854b  str       x11, [x10], #-0x8
008c  f1000508  subs      x8, x8, #0x1
0090  54ffff61  b.ne      +0x7c
0094  aa0103e0  mov       x0, x1
0098  d65f03c0  ret
