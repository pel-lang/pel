bench_floor:
0000  d65f03c0  ret

remap_upper:
0000  f100403f  cmp       x1, #0x10
0004  54000263  b.lo      +0x50
0008  d2800008  mov       x8, #0x0
000c  4f04e7e0  movi.16b  v0, #0x9f
0010  4f00e741  movi.16b  v1, #0x1a
0014  4f07e402  movi.16b  v2, #0xe0
0018  aa0103e9  mov       x9, x1
001c  3ce86803  ldr       q3, [x0, x8]
0020  4e208464  add.16b   v4, v3, v0
0024  6e243424  cmhi.16b  v4, v1, v4
0028  4e221c84  and.16b   v4, v4, v2
002c  4e238483  add.16b   v3, v4, v3
0030  3ca86843  str       q3, [x2, x8]
0034  91004108  add       x8, x8, #0x10
0038  d1004129  sub       x9, x9, #0x10
003c  f1003d3f  cmp       x9, #0xf
0040  54fffee8  b.hi      +0x1c
0044  eb080029  subs      x9, x1, x8
0048  540000a8  b.hi      +0x5c
004c  1400004f  b         +0x188
0050  d2800008  mov       x8, #0x0
0054  eb080029  subs      x9, x1, x8
0058  54000989  b.ls      +0x188
005c  f100213f  cmp       x9, #0x8
0060  54000103  b.lo      +0x80
0064  cb00004a  sub       x10, x2, x0
0068  f101015f  cmp       x10, #0x40
006c  540000a3  b.lo      +0x80
0070  f101013f  cmp       x9, #0x40
0074  540000a2  b.hs      +0x88
0078  d280000a  mov       x10, #0x0
007c  14000025  b         +0x110
0080  aa0803eb  mov       x11, x8
0084  14000036  b         +0x15c
0088  927d092b  and       x11, x9, #0x38
008c  927ae52a  and       x10, x9, #0xffffffffffffffc0
0090  9100810d  add       x13, x8, #0x20
0094  8b0d000c  add       x12, x0, x13
0098  8b0d004d  add       x13, x2, x13
009c  4f04e7e0  movi.16b  v0, #0x9f
00a0  4f00e741  movi.16b  v1, #0x1a
00a4  4f07e402  movi.16b  v2, #0xe0
00a8  927ae52e  and       x14, x9, #0xffffffffffffffc0
00ac  ad7f1183  ldp       q3, q4, [x12, #-0x20]
00b0  acc21985  ldp       q5, q6, [x12], #0x40
00b4  4e208467  add.16b   v7, v3, v0
00b8  4e208490  add.16b   v16, v4, v0
00bc  4e2084b1  add.16b   v17, v5, v0
00c0  4e2084d2  add.16b   v18, v6, v0
00c4  6e273427  cmhi.16b  v7, v1, v7
00c8  6e303430  cmhi.16b  v16, v1, v16
00cc  6e313431  cmhi.16b  v17, v1, v17
00d0  6e323432  cmhi.16b  v18, v1, v18
00d4  4e221ce7  and.16b   v7, v7, v2
00d8  4e278463  add.16b   v3, v3, v7
00dc  4e221e07  and.16b   v7, v16, v2
00e0  4e278484  add.16b   v4, v4, v7
00e4  4e221e27  and.16b   v7, v17, v2
00e8  4e2784a5  add.16b   v5, v5, v7
00ec  4e221e47  and.16b   v7, v18, v2
00f0  ad3f11a3  stp       q3, q4, [x13, #-0x20]
00f4  4e2784c3  add.16b   v3, v6, v7
00f8  ac820da5  stp       q5, q3, [x13], #0x40
00fc  f10101ce  subs      x14, x14, #0x40
0100  54fffd61  b.ne      +0xac
0104  eb0a013f  cmp       x9, x10
0108  54000400  b.eq      +0x188
010c  b400042b  cbz       x11, +0x190
0110  927df12c  and       x12, x9, #0xfffffffffffffff8
0114  8b0c010b  add       x11, x8, x12
0118  cb0c014d  sub       x13, x10, x12
011c  8b08014a  add       x10, x10, x8
0120  8b0a0048  add       x8, x2, x10
0124  8b0a000a  add       x10, x0, x10
0128  0f04e7e0  movi.8b   v0, #0x9f
012c  0f00e741  movi.8b   v1, #0x1a
0130  0f07e402  movi.8b   v2, #0xe0
0134  fc408543  ldr       d3, [x10], #0x8
0138  0e208464  add.8b    v4, v3, v0
013c  2e243424  cmhi.8b   v4, v1, v4
0140  0e221c84  and.8b    v4, v4, v2
0144  0e248463  add.8b    v3, v3, v4
0148  fc008503  str       d3, [x8], #0x8
014c  b10021ad  adds      x13, x13, #0x8
0150  54ffff21  b.ne      +0x134
0154  eb0c013f  cmp       x9, x12
0158  54000180  b.eq      +0x188
015c  cb0b0028  sub       x8, x1, x11
0160  8b0b0049  add       x9, x2, x11
0164  8b0b000a  add       x10, x0, x11
0168  3840154b  ldrb      w11, [x10], #0x1
016c  5101856c  sub       w12, w11, #0x61
0170  5100816d  sub       w13, w11, #0x20
0174  7100699f  cmp       w12, #0x1a
0178  1a8b31ab  csel      w11, w13, w11, lo
017c  3800152b  strb      w11, [x9], #0x1
0180  f1000508  subs      x8, x8, #0x1
0184  54ffff21  b.ne      +0x168
0188  aa0103e0  mov       x0, x1
018c  d65f03c0  ret
0190  8b0a010b  add       x11, x8, x10
0194  17fffff2  b         +0x15c

remap_scale:
0000  f100403f  cmp       x1, #0x10
0004  54000263  b.lo      +0x50
0008  d2800008  mov       x8, #0x0
000c  4f07e760  movi.16b  v0, #0xfb
0010  4f01e741  movi.16b  v1, #0x3a
0014  4f01e502  movi.16b  v2, #0x28
0018  aa0103e9  mov       x9, x1
001c  3ce86803  ldr       q3, [x0, x8]
0020  4e208464  add.16b   v4, v3, v0
0024  6e243424  cmhi.16b  v4, v1, v4
0028  4e221c84  and.16b   v4, v4, v2
002c  4e238483  add.16b   v3, v4, v3
0030  3ca86843  str       q3, [x2, x8]
0034  91004108  add       x8, x8, #0x10
0038  d1004129  sub       x9, x9, #0x10
003c  f1003d3f  cmp       x9, #0xf
0040  54fffee8  b.hi      +0x1c
0044  eb080029  subs      x9, x1, x8
0048  540000a8  b.hi      +0x5c
004c  1400004f  b         +0x188
0050  d2800008  mov       x8, #0x0
0054  eb080029  subs      x9, x1, x8
0058  54000989  b.ls      +0x188
005c  f100213f  cmp       x9, #0x8
0060  54000103  b.lo      +0x80
0064  cb00004a  sub       x10, x2, x0
0068  f101015f  cmp       x10, #0x40
006c  540000a3  b.lo      +0x80
0070  f101013f  cmp       x9, #0x40
0074  540000a2  b.hs      +0x88
0078  d280000a  mov       x10, #0x0
007c  14000025  b         +0x110
0080  aa0803eb  mov       x11, x8
0084  14000036  b         +0x15c
0088  927d092b  and       x11, x9, #0x38
008c  927ae52a  and       x10, x9, #0xffffffffffffffc0
0090  9100810d  add       x13, x8, #0x20
0094  8b0d000c  add       x12, x0, x13
0098  8b0d004d  add       x13, x2, x13
009c  4f07e760  movi.16b  v0, #0xfb
00a0  4f01e741  movi.16b  v1, #0x3a
00a4  4f01e502  movi.16b  v2, #0x28
00a8  927ae52e  and       x14, x9, #0xffffffffffffffc0
00ac  ad7f1183  ldp       q3, q4, [x12, #-0x20]
00b0  acc21985  ldp       q5, q6, [x12], #0x40
00b4  4e208467  add.16b   v7, v3, v0
00b8  4e208490  add.16b   v16, v4, v0
00bc  4e2084b1  add.16b   v17, v5, v0
00c0  4e2084d2  add.16b   v18, v6, v0
00c4  6e273427  cmhi.16b  v7, v1, v7
00c8  6e303430  cmhi.16b  v16, v1, v16
00cc  6e313431  cmhi.16b  v17, v1, v17
00d0  6e323432  cmhi.16b  v18, v1, v18
00d4  4e221ce7  and.16b   v7, v7, v2
00d8  4e278463  add.16b   v3, v3, v7
00dc  4e221e07  and.16b   v7, v16, v2
00e0  4e278484  add.16b   v4, v4, v7
00e4  4e221e27  and.16b   v7, v17, v2
00e8  4e2784a5  add.16b   v5, v5, v7
00ec  4e221e47  and.16b   v7, v18, v2
00f0  ad3f11a3  stp       q3, q4, [x13, #-0x20]
00f4  4e2784c3  add.16b   v3, v6, v7
00f8  ac820da5  stp       q5, q3, [x13], #0x40
00fc  f10101ce  subs      x14, x14, #0x40
0100  54fffd61  b.ne      +0xac
0104  eb0a013f  cmp       x9, x10
0108  54000400  b.eq      +0x188
010c  b400042b  cbz       x11, +0x190
0110  927df12c  and       x12, x9, #0xfffffffffffffff8
0114  8b0c010b  add       x11, x8, x12
0118  cb0c014d  sub       x13, x10, x12
011c  8b08014a  add       x10, x10, x8
0120  8b0a0048  add       x8, x2, x10
0124  8b0a000a  add       x10, x0, x10
0128  0f07e760  movi.8b   v0, #0xfb
012c  0f01e741  movi.8b   v1, #0x3a
0130  0f01e502  movi.8b   v2, #0x28
0134  fc408543  ldr       d3, [x10], #0x8
0138  0e208464  add.8b    v4, v3, v0
013c  2e243424  cmhi.8b   v4, v1, v4
0140  0e221c84  and.8b    v4, v4, v2
0144  0e248463  add.8b    v3, v3, v4
0148  fc008503  str       d3, [x8], #0x8
014c  b10021ad  adds      x13, x13, #0x8
0150  54ffff21  b.ne      +0x134
0154  eb0c013f  cmp       x9, x12
0158  54000180  b.eq      +0x188
015c  cb0b0028  sub       x8, x1, x11
0160  8b0b0049  add       x9, x2, x11
0164  8b0b000a  add       x10, x0, x11
0168  3840154b  ldrb      w11, [x10], #0x1
016c  5100156c  sub       w12, w11, #0x5
0170  1100a16d  add       w13, w11, #0x28
0174  7100e99f  cmp       w12, #0x3a
0178  1a8b31ab  csel      w11, w13, w11, lo
017c  3800152b  strb      w11, [x9], #0x1
0180  f1000508  subs      x8, x8, #0x1
0184  54ffff21  b.ne      +0x168
0188  aa0103e0  mov       x0, x1
018c  d65f03c0  ret
0190  8b0a010b  add       x11, x8, x10
0194  17fffff2  b         +0x15c

remap_mark:
0000  f100403f  cmp       x1, #0x10
0004  540001c3  b.lo      +0x3c
0008  d2800008  mov       x8, #0x0
000c  aa0103e9  mov       x9, x1
0010  3ce86800  ldr       q0, [x0, x8]
0014  4e209801  cmeq.16b  v1, v0, #0
0018  4ea01c20  orr.16b   v0, v1, v0
001c  3ca86840  str       q0, [x2, x8]
0020  91004108  add       x8, x8, #0x10
0024  d1004129  sub       x9, x9, #0x10
0028  f1003d3f  cmp       x9, #0xf
002c  54ffff28  b.hi      +0x10
0030  eb080029  subs      x9, x1, x8
0034  540000a8  b.hi      +0x48
0038  1400003e  b         +0x130
003c  d2800008  mov       x8, #0x0
0040  eb080029  subs      x9, x1, x8
0044  54000769  b.ls      +0x130
0048  f100213f  cmp       x9, #0x8
004c  54000103  b.lo      +0x6c
0050  cb00004a  sub       x10, x2, x0
0054  f101015f  cmp       x10, #0x40
0058  540000a3  b.lo      +0x6c
005c  f101013f  cmp       x9, #0x40
0060  540000a2  b.hs      +0x74
0064  d280000a  mov       x10, #0x0
0068  1400001a  b         +0xd0
006c  aa0803eb  mov       x11, x8
0070  14000026  b         +0x108
0074  927d092b  and       x11, x9, #0x38
0078  927ae52a  and       x10, x9, #0xffffffffffffffc0
007c  9100810d  add       x13, x8, #0x20
0080  8b0d000c  add       x12, x0, x13
0084  8b0d004d  add       x13, x2, x13
0088  927ae52e  and       x14, x9, #0xffffffffffffffc0
008c  ad7f0580  ldp       q0, q1, [x12, #-0x20]
0090  acc20d82  ldp       q2, q3, [x12], #0x40
0094  4e209804  cmeq.16b  v4, v0, #0
0098  4e209825  cmeq.16b  v5, v1, #0
009c  4e209846  cmeq.16b  v6, v2, #0
00a0  4e209867  cmeq.16b  v7, v3, #0
00a4  4ea01c80  orr.16b   v0, v4, v0
00a8  4ea11ca1  orr.16b   v1, v5, v1
00ac  4ea21cc2  orr.16b   v2, v6, v2
00b0  4ea31ce3  orr.16b   v3, v7, v3
00b4  ad3f05a0  stp       q0, q1, [x13, #-0x20]
00b8  ac820da2  stp       q2, q3, [x13], #0x40
00bc  f10101ce  subs      x14, x14, #0x40
00c0  54fffe61  b.ne      +0x8c
00c4  eb0a013f  cmp       x9, x10
00c8  54000340  b.eq      +0x130
00cc  b400036b  cbz       x11, +0x138
00d0  927df12c  and       x12, x9, #0xfffffffffffffff8
00d4  8b0c010b  add       x11, x8, x12
00d8  cb0c014d  sub       x13, x10, x12
00dc  8b08014a  add       x10, x10, x8
00e0  8b0a0048  add       x8, x2, x10
00e4  8b0a000a  add       x10, x0, x10
00e8  fc408540  ldr       d0, [x10], #0x8
00ec  0e209801  cmeq.8b   v1, v0, #0
00f0  0ea01c20  orr.8b    v0, v1, v0
00f4  fc008500  str       d0, [x8], #0x8
00f8  b10021ad  adds      x13, x13, #0x8
00fc  54ffff61  b.ne      +0xe8
0100  eb0c013f  cmp       x9, x12
0104  54000160  b.eq      +0x130
0108  cb0b0028  sub       x8, x1, x11
010c  8b0b0049  add       x9, x2, x11
0110  8b0b000a  add       x10, x0, x11
0114  52801feb  mov       w11, #0xff
0118  3840154c  ldrb      w12, [x10], #0x1
011c  7100019f  cmp       w12, #0x0
0120  1a8c016c  csel      w12, w11, w12, eq
0124  3800152c  strb      w12, [x9], #0x1
0128  f1000508  subs      x8, x8, #0x1
012c  54ffff61  b.ne      +0x118
0130  aa0103e0  mov       x0, x1
0134  d65f03c0  ret
0138  8b0a010b  add       x11, x8, x10
013c  17fffff3  b         +0x108

remap_clip:
0000  f100403f  cmp       x1, #0x10
0004  540001c3  b.lo      +0x3c
0008  d2800008  mov       x8, #0x0
000c  4e010c80  dup.16b   v0, w4
0010  aa0103e9  mov       x9, x1
0014  3ce86801  ldr       q1, [x0, x8]
0018  6e206c21  umin.16b  v1, v1, v0
001c  3ca86841  str       q1, [x2, x8]
0020  91004108  add       x8, x8, #0x10
0024  d1004129  sub       x9, x9, #0x10
0028  f1003d3f  cmp       x9, #0xf
002c  54ffff48  b.hi      +0x14
0030  eb080029  subs      x9, x1, x8
0034  540000a8  b.hi      +0x48
0038  1400003b  b         +0x124
003c  d2800008  mov       x8, #0x0
0040  eb080029  subs      x9, x1, x8
0044  54000709  b.ls      +0x124
0048  f100213f  cmp       x9, #0x8
004c  54000103  b.lo      +0x6c
0050  cb00004a  sub       x10, x2, x0
0054  f101015f  cmp       x10, #0x40
0058  540000a3  b.lo      +0x6c
005c  f101013f  cmp       x9, #0x40
0060  540000a2  b.hs      +0x74
0064  d280000a  mov       x10, #0x0
0068  14000017  b         +0xc4
006c  aa0803eb  mov       x11, x8
0070  14000023  b         +0xfc
0074  927d092b  and       x11, x9, #0x38
0078  927ae52a  and       x10, x9, #0xffffffffffffffc0
007c  4e010c80  dup.16b   v0, w4
0080  9100810d  add       x13, x8, #0x20
0084  8b0d000c  add       x12, x0, x13
0088  8b0d004d  add       x13, x2, x13
008c  927ae52e  and       x14, x9, #0xffffffffffffffc0
0090  ad7f0981  ldp       q1, q2, [x12, #-0x20]
0094  acc21183  ldp       q3, q4, [x12], #0x40
0098  6e206c21  umin.16b  v1, v1, v0
009c  6e206c42  umin.16b  v2, v2, v0
00a0  6e206c63  umin.16b  v3, v3, v0
00a4  6e206c84  umin.16b  v4, v4, v0
00a8  ad3f09a1  stp       q1, q2, [x13, #-0x20]
00ac  ac8211a3  stp       q3, q4, [x13], #0x40
00b0  f10101ce  subs      x14, x14, #0x40
00b4  54fffee1  b.ne      +0x90
00b8  eb0a013f  cmp       x9, x10
00bc  54000340  b.eq      +0x124
00c0  b400036b  cbz       x11, +0x12c
00c4  927df12c  and       x12, x9, #0xfffffffffffffff8
00c8  8b0c010b  add       x11, x8, x12
00cc  0e010c80  dup.8b    v0, w4
00d0  cb0c014d  sub       x13, x10, x12
00d4  8b08014a  add       x10, x10, x8
00d8  8b0a0048  add       x8, x2, x10
00dc  8b0a000a  add       x10, x0, x10
00e0  fc408541  ldr       d1, [x10], #0x8
00e4  2e206c21  umin.8b   v1, v1, v0
00e8  fc008501  str       d1, [x8], #0x8
00ec  b10021ad  adds      x13, x13, #0x8
00f0  54ffff81  b.ne      +0xe0
00f4  eb0c013f  cmp       x9, x12
00f8  54000160  b.eq      +0x124
00fc  cb0b0028  sub       x8, x1, x11
0100  8b0b0049  add       x9, x2, x11
0104  8b0b000a  add       x10, x0, x11
0108  3840154b  ldrb      w11, [x10], #0x1
010c  12001c8c  and       w12, w4, #0xff
0110  6b0c017f  cmp       w11, w12
0114  1a8c316b  csel      w11, w11, w12, lo
0118  3800152b  strb      w11, [x9], #0x1
011c  f1000508  subs      x8, x8, #0x1
0120  54ffff41  b.ne      +0x108
0124  aa0103e0  mov       x0, x1
0128  d65f03c0  ret
012c  8b0a010b  add       x11, x8, x10
0130  17fffff3  b         +0xfc
