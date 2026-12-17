bench_floor:
0000  d65f03c0  ret

remap_upper:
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

remap_scale:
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
0030  4f07e760  movi.16b  v0, #0xfb
0034  4f01e741  movi.16b  v1, #0x3a
0038  4f01e502  movi.16b  v2, #0x28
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
00bc  0f07e760  movi.8b   v0, #0xfb
00c0  0f01e741  movi.8b   v1, #0x3a
00c4  0f01e502  movi.8b   v2, #0x28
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
0100  5100156c  sub       w12, w11, #0x5
0104  1100a16d  add       w13, w11, #0x28
0108  7100e99f  cmp       w12, #0x3a
010c  1a8b31ab  csel      w11, w13, w11, lo
0110  3800154b  strb      w11, [x10], #0x1
0114  f1000529  subs      x9, x9, #0x1
0118  54ffff21  b.ne      +0xfc
011c  aa0103e0  mov       x0, x1
0120  d65f03c0  ret

remap_mark:
0000  b40006c1  cbz       x1, +0xd8
0004  f100203f  cmp       x1, #0x8
0008  54000062  b.hs      +0x14
000c  d2800008  mov       x8, #0x0
0010  14000028  b         +0xb0
0014  f101003f  cmp       x1, #0x40
0018  54000062  b.hs      +0x24
001c  d2800008  mov       x8, #0x0
0020  14000017  b         +0x7c
0024  927ae428  and       x8, x1, #0xffffffffffffffc0
0028  91008009  add       x9, x0, #0x20
002c  9100804a  add       x10, x2, #0x20
0030  aa0803eb  mov       x11, x8
0034  ad7f0520  ldp       q0, q1, [x9, #-0x20]
0038  acc20d22  ldp       q2, q3, [x9], #0x40
003c  4e209804  cmeq.16b  v4, v0, #0
0040  4e209825  cmeq.16b  v5, v1, #0
0044  4e209846  cmeq.16b  v6, v2, #0
0048  4e209867  cmeq.16b  v7, v3, #0
004c  4ea41c00  orr.16b   v0, v0, v4
0050  4ea51c21  orr.16b   v1, v1, v5
0054  4ea61c42  orr.16b   v2, v2, v6
0058  4ea71c63  orr.16b   v3, v3, v7
005c  ad3f0540  stp       q0, q1, [x10, #-0x20]
0060  ac820d42  stp       q2, q3, [x10], #0x40
0064  f101016b  subs      x11, x11, #0x40
0068  54fffe61  b.ne      +0x34
006c  eb01011f  cmp       x8, x1
0070  54000340  b.eq      +0xd8
0074  f27d083f  tst       x1, #0x38
0078  540001c0  b.eq      +0xb0
007c  aa0803eb  mov       x11, x8
0080  927df028  and       x8, x1, #0xfffffffffffffff8
0084  8b0b0009  add       x9, x0, x11
0088  8b0b004a  add       x10, x2, x11
008c  cb08016b  sub       x11, x11, x8
0090  fc408520  ldr       d0, [x9], #0x8
0094  0e209801  cmeq.8b   v1, v0, #0
0098  0ea11c00  orr.8b    v0, v0, v1
009c  fc008540  str       d0, [x10], #0x8
00a0  b100216b  adds      x11, x11, #0x8
00a4  54ffff61  b.ne      +0x90
00a8  eb01011f  cmp       x8, x1
00ac  54000160  b.eq      +0xd8
00b0  cb080029  sub       x9, x1, x8
00b4  8b08004a  add       x10, x2, x8
00b8  8b080008  add       x8, x0, x8
00bc  52801feb  mov       w11, #0xff
00c0  3840150c  ldrb      w12, [x8], #0x1
00c4  7100019f  cmp       w12, #0x0
00c8  1a8c016c  csel      w12, w11, w12, eq
00cc  3800154c  strb      w12, [x10], #0x1
00d0  f1000529  subs      x9, x9, #0x1
00d4  54ffff61  b.ne      +0xc0
00d8  aa0103e0  mov       x0, x1
00dc  d65f03c0  ret

remap_clip:
0000  b4000d81  cbz       x1, +0x1b0
0004  6dbc3bef  stp       d15, d14, [sp, #-0x40]!
0008  6d0133ed  stp       d13, d12, [sp, #0x10]
000c  6d022beb  stp       d11, d10, [sp, #0x20]
0010  6d0323e9  stp       d9, d8, [sp, #0x30]
0014  12001c88  and       w8, w4, #0xff
0018  f100203f  cmp       x1, #0x8
001c  54000062  b.hs      +0x28
0020  d2800009  mov       x9, #0x0
0024  14000056  b         +0x17c
0028  4e040d00  dup.4s    v0, w8
002c  b000000a  adrp      x10, 0x100002000
0030  b000000b  adrp      x11, 0x100002000
0034  f101003f  cmp       x1, #0x40
0038  54000062  b.hs      +0x44
003c  d2800009  mov       x9, #0x0
0040  1400003b  b         +0x12c
0044  927ae429  and       x9, x1, #0xffffffffffffffc0
0048  9100800c  add       x12, x0, #0x20
004c  9100804d  add       x13, x2, #0x20
0050  b000000e  adrp      x14, 0x100002000
0054  3dc08dc1  ldr       q1, [x14, #0x230]
0058  3dc09142  ldr       q2, [x10, #0x240]
005c  3dc09563  ldr       q3, [x11, #0x250]
0060  b000000e  adrp      x14, 0x100002000
0064  3dc099c4  ldr       q4, [x14, #0x260]
0068  aa0903ee  mov       x14, x9
006c  b000000f  adrp      x15, 0x100002000
0070  3dc09de5  ldr       q5, [x15, #0x270]
0074  ad7f1d86  ldp       q6, q7, [x12, #-0x20]
0078  4e0100d0  tbl.16b   v16, { v6 }, v1
007c  4e0200d1  tbl.16b   v17, { v6 }, v2
0080  4e0300d2  tbl.16b   v18, { v6 }, v3
0084  4e0400c6  tbl.16b   v6, { v6 }, v4
0088  4e0100f3  tbl.16b   v19, { v7 }, v1
008c  4e0200f4  tbl.16b   v20, { v7 }, v2
0090  acc25995  ldp       q21, q22, [x12], #0x40
0094  4e0300f7  tbl.16b   v23, { v7 }, v3
0098  4e0400e7  tbl.16b   v7, { v7 }, v4
009c  4e0102b8  tbl.16b   v24, { v21 }, v1
00a0  4e0202b9  tbl.16b   v25, { v21 }, v2
00a4  4e0302ba  tbl.16b   v26, { v21 }, v3
00a8  4e0402b5  tbl.16b   v21, { v21 }, v4
00ac  4e0102db  tbl.16b   v27, { v22 }, v1
00b0  4e0202dc  tbl.16b   v28, { v22 }, v2
00b4  4e0302dd  tbl.16b   v29, { v22 }, v3
00b8  4e0402d6  tbl.16b   v22, { v22 }, v4
00bc  6ea66c0a  umin.4s   v10, v0, v6
00c0  6eb26c09  umin.4s   v9, v0, v18
00c4  6eb16c08  umin.4s   v8, v0, v17
00c8  6eb06c0b  umin.4s   v11, v0, v16
00cc  6ea76c0e  umin.4s   v14, v0, v7
00d0  6eb76c0d  umin.4s   v13, v0, v23
00d4  6eb46c0c  umin.4s   v12, v0, v20
00d8  6eb36c0f  umin.4s   v15, v0, v19
00dc  6eb56c12  umin.4s   v18, v0, v21
00e0  6eba6c11  umin.4s   v17, v0, v26
00e4  6eb96c10  umin.4s   v16, v0, v25
00e8  6eb86c13  umin.4s   v19, v0, v24
00ec  6eb66c16  umin.4s   v22, v0, v22
00f0  6ebd6c15  umin.4s   v21, v0, v29
00f4  6ebc6c14  umin.4s   v20, v0, v28
00f8  6ebb6c17  umin.4s   v23, v0, v27
00fc  4e056106  tbl.16b   v6, { v8, v9, v10, v11 }, v5
0100  4e056187  tbl.16b   v7, { v12, v13, v14, v15 }, v5
0104  4e056210  tbl.16b   v16, { v16, v17, v18, v19 }, v5
0108  ad3f1da6  stp       q6, q7, [x13, #-0x20]
010c  4e056286  tbl.16b   v6, { v20, v21, v22, v23 }, v5
0110  ac8219b0  stp       q16, q6, [x13], #0x40
0114  f10101ce  subs      x14, x14, #0x40
0118  54fffae1  b.ne      +0x74
011c  eb01013f  cmp       x9, x1
0120  54000400  b.eq      +0x1a0
0124  f27d083f  tst       x1, #0x38
0128  540002a0  b.eq      +0x17c
012c  aa0903ee  mov       x14, x9
0130  927df029  and       x9, x1, #0xfffffffffffffff8
0134  8b0e000c  add       x12, x0, x14
0138  8b0e004d  add       x13, x2, x14
013c  cb0901ce  sub       x14, x14, x9
0140  3dc09141  ldr       q1, [x10, #0x240]
0144  3dc09562  ldr       q2, [x11, #0x250]
0148  b000000a  adrp      x10, 0x100002000
014c  3dc0a143  ldr       q3, [x10, #0x280]
0150  fc408584  ldr       d4, [x12], #0x8
0154  4e010085  tbl.16b   v5, { v4 }, v1
0158  4e020084  tbl.16b   v4, { v4 }, v2
015c  6ea46c07  umin.4s   v7, v0, v4
0160  6ea56c06  umin.4s   v6, v0, v5
0164  4e0320c4  tbl.16b   v4, { v6, v7 }, v3
0168  fc0085a4  str       d4, [x13], #0x8
016c  b10021ce  adds      x14, x14, #0x8
0170  54ffff01  b.ne      +0x150
0174  eb01013f  cmp       x9, x1
0178  54000140  b.eq      +0x1a0
017c  cb09002a  sub       x10, x1, x9
0180  8b09004b  add       x11, x2, x9
0184  8b090009  add       x9, x0, x9
0188  3840152c  ldrb      w12, [x9], #0x1
018c  6b0c011f  cmp       w8, w12
0190  1a8c310c  csel      w12, w8, w12, lo
0194  3800156c  strb      w12, [x11], #0x1
0198  f100054a  subs      x10, x10, #0x1
019c  54ffff61  b.ne      +0x188
01a0  6d4323e9  ldp       d9, d8, [sp, #0x30]
01a4  6d422beb  ldp       d11, d10, [sp, #0x20]
01a8  6d4133ed  ldp       d13, d12, [sp, #0x10]
01ac  6cc43bef  ldp       d15, d14, [sp], #0x40
01b0  aa0103e0  mov       x0, x1
01b4  d65f03c0  ret
