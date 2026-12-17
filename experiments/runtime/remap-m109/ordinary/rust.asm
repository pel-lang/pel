bench_floor:
0000  d65f03c0  ret

remap_upper:
0000  b4000921  cbz       x1, +0x124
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
0044  4f07e402  movi.16b  v2, #0xe0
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
0078  4e278463  add.16b   v3, v3, v7
007c  4e221e07  and.16b   v7, v16, v2
0080  4e278484  add.16b   v4, v4, v7
0084  4e221e27  and.16b   v7, v17, v2
0088  4e2784a5  add.16b   v5, v5, v7
008c  4e221e47  and.16b   v7, v18, v2
0090  ad3f1143  stp       q3, q4, [x10, #-0x20]
0094  4e2784c3  add.16b   v3, v6, v7
0098  ac820d45  stp       q5, q3, [x10], #0x40
009c  f101018c  subs      x12, x12, #0x40
00a0  54fffd61  b.ne      +0x4c
00a4  eb08003f  cmp       x1, x8
00a8  540003e0  b.eq      +0x124
00ac  b4000269  cbz       x9, +0xf8
00b0  aa0803eb  mov       x11, x8
00b4  927df028  and       x8, x1, #0xfffffffffffffff8
00b8  cb080169  sub       x9, x11, x8
00bc  8b0b000a  add       x10, x0, x11
00c0  8b0b004b  add       x11, x2, x11
00c4  0f04e7e0  movi.8b   v0, #0x9f
00c8  0f00e741  movi.8b   v1, #0x1a
00cc  0f07e402  movi.8b   v2, #0xe0
00d0  fc408543  ldr       d3, [x10], #0x8
00d4  0e208464  add.8b    v4, v3, v0
00d8  2e243424  cmhi.8b   v4, v1, v4
00dc  0e221c84  and.8b    v4, v4, v2
00e0  0e248463  add.8b    v3, v3, v4
00e4  fc008563  str       d3, [x11], #0x8
00e8  b1002129  adds      x9, x9, #0x8
00ec  54ffff21  b.ne      +0xd0
00f0  eb08003f  cmp       x1, x8
00f4  54000180  b.eq      +0x124
00f8  cb080029  sub       x9, x1, x8
00fc  8b08004a  add       x10, x2, x8
0100  8b080008  add       x8, x0, x8
0104  3840150b  ldrb      w11, [x8], #0x1
0108  5101856c  sub       w12, w11, #0x61
010c  5100816d  sub       w13, w11, #0x20
0110  7100699f  cmp       w12, #0x1a
0114  1a8b31ab  csel      w11, w13, w11, lo
0118  3800154b  strb      w11, [x10], #0x1
011c  f1000529  subs      x9, x9, #0x1
0120  54ffff21  b.ne      +0x104
0124  aa0103e0  mov       x0, x1
0128  d65f03c0  ret

remap_scale:
0000  b4000921  cbz       x1, +0x124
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
003c  4f07e760  movi.16b  v0, #0xfb
0040  4f01e741  movi.16b  v1, #0x3a
0044  4f01e502  movi.16b  v2, #0x28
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
0078  4e278463  add.16b   v3, v3, v7
007c  4e221e07  and.16b   v7, v16, v2
0080  4e278484  add.16b   v4, v4, v7
0084  4e221e27  and.16b   v7, v17, v2
0088  4e2784a5  add.16b   v5, v5, v7
008c  4e221e47  and.16b   v7, v18, v2
0090  ad3f1143  stp       q3, q4, [x10, #-0x20]
0094  4e2784c3  add.16b   v3, v6, v7
0098  ac820d45  stp       q5, q3, [x10], #0x40
009c  f101018c  subs      x12, x12, #0x40
00a0  54fffd61  b.ne      +0x4c
00a4  eb08003f  cmp       x1, x8
00a8  540003e0  b.eq      +0x124
00ac  b4000269  cbz       x9, +0xf8
00b0  aa0803eb  mov       x11, x8
00b4  927df028  and       x8, x1, #0xfffffffffffffff8
00b8  cb080169  sub       x9, x11, x8
00bc  8b0b000a  add       x10, x0, x11
00c0  8b0b004b  add       x11, x2, x11
00c4  0f07e760  movi.8b   v0, #0xfb
00c8  0f01e741  movi.8b   v1, #0x3a
00cc  0f01e502  movi.8b   v2, #0x28
00d0  fc408543  ldr       d3, [x10], #0x8
00d4  0e208464  add.8b    v4, v3, v0
00d8  2e243424  cmhi.8b   v4, v1, v4
00dc  0e221c84  and.8b    v4, v4, v2
00e0  0e248463  add.8b    v3, v3, v4
00e4  fc008563  str       d3, [x11], #0x8
00e8  b1002129  adds      x9, x9, #0x8
00ec  54ffff21  b.ne      +0xd0
00f0  eb08003f  cmp       x1, x8
00f4  54000180  b.eq      +0x124
00f8  cb080029  sub       x9, x1, x8
00fc  8b08004a  add       x10, x2, x8
0100  8b080008  add       x8, x0, x8
0104  3840150b  ldrb      w11, [x8], #0x1
0108  5100156c  sub       w12, w11, #0x5
010c  1100a16d  add       w13, w11, #0x28
0110  7100e99f  cmp       w12, #0x3a
0114  1a8b31ab  csel      w11, w13, w11, lo
0118  3800154b  strb      w11, [x10], #0x1
011c  f1000529  subs      x9, x9, #0x1
0120  54ffff21  b.ne      +0x104
0124  aa0103e0  mov       x0, x1
0128  d65f03c0  ret

remap_mark:
0000  b4000701  cbz       x1, +0xe0
0004  d2800008  mov       x8, #0x0
0008  f100203f  cmp       x1, #0x8
000c  54000563  b.lo      +0xb8
0010  cb000049  sub       x9, x2, x0
0014  f101013f  cmp       x9, #0x40
0018  54000503  b.lo      +0xb8
001c  f101003f  cmp       x1, #0x40
0020  54000062  b.hs      +0x2c
0024  d2800008  mov       x8, #0x0
0028  14000017  b         +0x84
002c  927d0829  and       x9, x1, #0x38
0030  927ae428  and       x8, x1, #0xffffffffffffffc0
0034  9100804a  add       x10, x2, #0x20
0038  9100800b  add       x11, x0, #0x20
003c  927ae42c  and       x12, x1, #0xffffffffffffffc0
0040  ad7f0560  ldp       q0, q1, [x11, #-0x20]
0044  acc20d62  ldp       q2, q3, [x11], #0x40
0048  4e209804  cmeq.16b  v4, v0, #0
004c  4e209825  cmeq.16b  v5, v1, #0
0050  4e209846  cmeq.16b  v6, v2, #0
0054  4e209867  cmeq.16b  v7, v3, #0
0058  4ea01c80  orr.16b   v0, v4, v0
005c  4ea11ca1  orr.16b   v1, v5, v1
0060  4ea21cc2  orr.16b   v2, v6, v2
0064  4ea31ce3  orr.16b   v3, v7, v3
0068  ad3f0540  stp       q0, q1, [x10, #-0x20]
006c  ac820d42  stp       q2, q3, [x10], #0x40
0070  f101018c  subs      x12, x12, #0x40
0074  54fffe61  b.ne      +0x40
0078  eb08003f  cmp       x1, x8
007c  54000320  b.eq      +0xe0
0080  b40001c9  cbz       x9, +0xb8
0084  aa0803eb  mov       x11, x8
0088  927df028  and       x8, x1, #0xfffffffffffffff8
008c  cb080169  sub       x9, x11, x8
0090  8b0b000a  add       x10, x0, x11
0094  8b0b004b  add       x11, x2, x11
0098  fc408540  ldr       d0, [x10], #0x8
009c  0e209801  cmeq.8b   v1, v0, #0
00a0  0ea01c20  orr.8b    v0, v1, v0
00a4  fc008560  str       d0, [x11], #0x8
00a8  b1002129  adds      x9, x9, #0x8
00ac  54ffff61  b.ne      +0x98
00b0  eb08003f  cmp       x1, x8
00b4  54000160  b.eq      +0xe0
00b8  cb080029  sub       x9, x1, x8
00bc  8b08004a  add       x10, x2, x8
00c0  8b080008  add       x8, x0, x8
00c4  52801feb  mov       w11, #0xff
00c8  3840150c  ldrb      w12, [x8], #0x1
00cc  7100019f  cmp       w12, #0x0
00d0  1a8c016c  csel      w12, w11, w12, eq
00d4  3800154c  strb      w12, [x10], #0x1
00d8  f1000529  subs      x9, x9, #0x1
00dc  54ffff61  b.ne      +0xc8
00e0  aa0103e0  mov       x0, x1
00e4  d65f03c0  ret

remap_clip:
0000  b40006a1  cbz       x1, +0xd4
0004  d2800008  mov       x8, #0x0
0008  f100203f  cmp       x1, #0x8
000c  54000503  b.lo      +0xac
0010  cb000049  sub       x9, x2, x0
0014  f101013f  cmp       x9, #0x40
0018  540004a3  b.lo      +0xac
001c  f101003f  cmp       x1, #0x40
0020  54000062  b.hs      +0x2c
0024  d2800008  mov       x8, #0x0
0028  14000014  b         +0x78
002c  927d0829  and       x9, x1, #0x38
0030  927ae428  and       x8, x1, #0xffffffffffffffc0
0034  4e010c80  dup.16b   v0, w4
0038  9100804a  add       x10, x2, #0x20
003c  9100800b  add       x11, x0, #0x20
0040  927ae42c  and       x12, x1, #0xffffffffffffffc0
0044  ad7f0961  ldp       q1, q2, [x11, #-0x20]
0048  acc21163  ldp       q3, q4, [x11], #0x40
004c  6e206c21  umin.16b  v1, v1, v0
0050  6e206c42  umin.16b  v2, v2, v0
0054  6e206c63  umin.16b  v3, v3, v0
0058  6e206c84  umin.16b  v4, v4, v0
005c  ad3f0941  stp       q1, q2, [x10, #-0x20]
0060  ac821143  stp       q3, q4, [x10], #0x40
0064  f101018c  subs      x12, x12, #0x40
0068  54fffee1  b.ne      +0x44
006c  eb08003f  cmp       x1, x8
0070  54000320  b.eq      +0xd4
0074  b40001c9  cbz       x9, +0xac
0078  aa0803eb  mov       x11, x8
007c  927df028  and       x8, x1, #0xfffffffffffffff8
0080  0e010c80  dup.8b    v0, w4
0084  cb080169  sub       x9, x11, x8
0088  8b0b000a  add       x10, x0, x11
008c  8b0b004b  add       x11, x2, x11
0090  fc408541  ldr       d1, [x10], #0x8
0094  2e206c21  umin.8b   v1, v1, v0
0098  fc008561  str       d1, [x11], #0x8
009c  b1002129  adds      x9, x9, #0x8
00a0  54ffff81  b.ne      +0x90
00a4  eb08003f  cmp       x1, x8
00a8  54000160  b.eq      +0xd4
00ac  cb080029  sub       x9, x1, x8
00b0  8b08004a  add       x10, x2, x8
00b4  8b080008  add       x8, x0, x8
00b8  3840150b  ldrb      w11, [x8], #0x1
00bc  12001c8c  and       w12, w4, #0xff
00c0  6b0c017f  cmp       w11, w12
00c4  1a8c316b  csel      w11, w11, w12, lo
00c8  3800154b  strb      w11, [x10], #0x1
00cc  f1000529  subs      x9, x9, #0x1
00d0  54ffff41  b.ne      +0xb8
00d4  aa0103e0  mov       x0, x1
00d8  d65f03c0  ret
