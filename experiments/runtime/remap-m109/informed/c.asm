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
004c  1400004e  b         +0x184
0050  d2800008  mov       x8, #0x0
0054  eb080029  subs      x9, x1, x8
0058  54000969  b.ls      +0x184
005c  f100213f  cmp       x9, #0x8
0060  54000062  b.hs      +0x6c
0064  aa0803eb  mov       x11, x8
0068  1400003c  b         +0x158
006c  f101013f  cmp       x9, #0x40
0070  54000062  b.hs      +0x7c
0074  d280000a  mov       x10, #0x0
0078  14000023  b         +0x104
007c  927ae52a  and       x10, x9, #0xffffffffffffffc0
0080  9100810c  add       x12, x8, #0x20
0084  8b0c004b  add       x11, x2, x12
0088  8b0c000c  add       x12, x0, x12
008c  4f04e7e0  movi.16b  v0, #0x9f
0090  4f00e741  movi.16b  v1, #0x1a
0094  4f07e402  movi.16b  v2, #0xe0
0098  aa0a03ed  mov       x13, x10
009c  ad7f1183  ldp       q3, q4, [x12, #-0x20]
00a0  acc21985  ldp       q5, q6, [x12], #0x40
00a4  4e208467  add.16b   v7, v3, v0
00a8  4e208490  add.16b   v16, v4, v0
00ac  4e2084b1  add.16b   v17, v5, v0
00b0  4e2084d2  add.16b   v18, v6, v0
00b4  6e273427  cmhi.16b  v7, v1, v7
00b8  6e303430  cmhi.16b  v16, v1, v16
00bc  6e313431  cmhi.16b  v17, v1, v17
00c0  6e323432  cmhi.16b  v18, v1, v18
00c4  4e221ce7  and.16b   v7, v7, v2
00c8  4e278463  add.16b   v3, v3, v7
00cc  4e221e07  and.16b   v7, v16, v2
00d0  4e278484  add.16b   v4, v4, v7
00d4  4e221e27  and.16b   v7, v17, v2
00d8  4e2784a5  add.16b   v5, v5, v7
00dc  4e221e47  and.16b   v7, v18, v2
00e0  ad3f1163  stp       q3, q4, [x11, #-0x20]
00e4  4e2784c3  add.16b   v3, v6, v7
00e8  ac820d65  stp       q5, q3, [x11], #0x40
00ec  f10101ad  subs      x13, x13, #0x40
00f0  54fffd61  b.ne      +0x9c
00f4  eb0a013f  cmp       x9, x10
00f8  54000460  b.eq      +0x184
00fc  f27d093f  tst       x9, #0x38
0100  540002a0  b.eq      +0x154
0104  927df12c  and       x12, x9, #0xfffffffffffffff8
0108  8b0c010b  add       x11, x8, x12
010c  cb0c014d  sub       x13, x10, x12
0110  8b08014a  add       x10, x10, x8
0114  8b0a0008  add       x8, x0, x10
0118  8b0a004a  add       x10, x2, x10
011c  0f04e7e0  movi.8b   v0, #0x9f
0120  0f00e741  movi.8b   v1, #0x1a
0124  0f07e402  movi.8b   v2, #0xe0
0128  fc408503  ldr       d3, [x8], #0x8
012c  0e208464  add.8b    v4, v3, v0
0130  2e243424  cmhi.8b   v4, v1, v4
0134  0e221c84  and.8b    v4, v4, v2
0138  0e248463  add.8b    v3, v3, v4
013c  fc008543  str       d3, [x10], #0x8
0140  b10021ad  adds      x13, x13, #0x8
0144  54ffff21  b.ne      +0x128
0148  eb0c013f  cmp       x9, x12
014c  54000061  b.ne      +0x158
0150  1400000d  b         +0x184
0154  8b0a010b  add       x11, x8, x10
0158  cb0b0028  sub       x8, x1, x11
015c  8b0b0049  add       x9, x2, x11
0160  8b0b000a  add       x10, x0, x11
0164  3840154b  ldrb      w11, [x10], #0x1
0168  5101856c  sub       w12, w11, #0x61
016c  5100816d  sub       w13, w11, #0x20
0170  7100699f  cmp       w12, #0x1a
0174  1a8b31ab  csel      w11, w13, w11, lo
0178  3800152b  strb      w11, [x9], #0x1
017c  f1000508  subs      x8, x8, #0x1
0180  54ffff21  b.ne      +0x164
0184  aa0103e0  mov       x0, x1
0188  d65f03c0  ret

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
004c  1400004e  b         +0x184
0050  d2800008  mov       x8, #0x0
0054  eb080029  subs      x9, x1, x8
0058  54000969  b.ls      +0x184
005c  f100213f  cmp       x9, #0x8
0060  54000062  b.hs      +0x6c
0064  aa0803eb  mov       x11, x8
0068  1400003c  b         +0x158
006c  f101013f  cmp       x9, #0x40
0070  54000062  b.hs      +0x7c
0074  d280000a  mov       x10, #0x0
0078  14000023  b         +0x104
007c  927ae52a  and       x10, x9, #0xffffffffffffffc0
0080  9100810c  add       x12, x8, #0x20
0084  8b0c004b  add       x11, x2, x12
0088  8b0c000c  add       x12, x0, x12
008c  4f07e760  movi.16b  v0, #0xfb
0090  4f01e741  movi.16b  v1, #0x3a
0094  4f01e502  movi.16b  v2, #0x28
0098  aa0a03ed  mov       x13, x10
009c  ad7f1183  ldp       q3, q4, [x12, #-0x20]
00a0  acc21985  ldp       q5, q6, [x12], #0x40
00a4  4e208467  add.16b   v7, v3, v0
00a8  4e208490  add.16b   v16, v4, v0
00ac  4e2084b1  add.16b   v17, v5, v0
00b0  4e2084d2  add.16b   v18, v6, v0
00b4  6e273427  cmhi.16b  v7, v1, v7
00b8  6e303430  cmhi.16b  v16, v1, v16
00bc  6e313431  cmhi.16b  v17, v1, v17
00c0  6e323432  cmhi.16b  v18, v1, v18
00c4  4e221ce7  and.16b   v7, v7, v2
00c8  4e278463  add.16b   v3, v3, v7
00cc  4e221e07  and.16b   v7, v16, v2
00d0  4e278484  add.16b   v4, v4, v7
00d4  4e221e27  and.16b   v7, v17, v2
00d8  4e2784a5  add.16b   v5, v5, v7
00dc  4e221e47  and.16b   v7, v18, v2
00e0  ad3f1163  stp       q3, q4, [x11, #-0x20]
00e4  4e2784c3  add.16b   v3, v6, v7
00e8  ac820d65  stp       q5, q3, [x11], #0x40
00ec  f10101ad  subs      x13, x13, #0x40
00f0  54fffd61  b.ne      +0x9c
00f4  eb0a013f  cmp       x9, x10
00f8  54000460  b.eq      +0x184
00fc  f27d093f  tst       x9, #0x38
0100  540002a0  b.eq      +0x154
0104  927df12c  and       x12, x9, #0xfffffffffffffff8
0108  8b0c010b  add       x11, x8, x12
010c  cb0c014d  sub       x13, x10, x12
0110  8b08014a  add       x10, x10, x8
0114  8b0a0008  add       x8, x0, x10
0118  8b0a004a  add       x10, x2, x10
011c  0f07e760  movi.8b   v0, #0xfb
0120  0f01e741  movi.8b   v1, #0x3a
0124  0f01e502  movi.8b   v2, #0x28
0128  fc408503  ldr       d3, [x8], #0x8
012c  0e208464  add.8b    v4, v3, v0
0130  2e243424  cmhi.8b   v4, v1, v4
0134  0e221c84  and.8b    v4, v4, v2
0138  0e248463  add.8b    v3, v3, v4
013c  fc008543  str       d3, [x10], #0x8
0140  b10021ad  adds      x13, x13, #0x8
0144  54ffff21  b.ne      +0x128
0148  eb0c013f  cmp       x9, x12
014c  54000061  b.ne      +0x158
0150  1400000d  b         +0x184
0154  8b0a010b  add       x11, x8, x10
0158  cb0b0028  sub       x8, x1, x11
015c  8b0b0049  add       x9, x2, x11
0160  8b0b000a  add       x10, x0, x11
0164  3840154b  ldrb      w11, [x10], #0x1
0168  5100156c  sub       w12, w11, #0x5
016c  1100a16d  add       w13, w11, #0x28
0170  7100e99f  cmp       w12, #0x3a
0174  1a8b31ab  csel      w11, w13, w11, lo
0178  3800152b  strb      w11, [x9], #0x1
017c  f1000508  subs      x8, x8, #0x1
0180  54ffff21  b.ne      +0x164
0184  aa0103e0  mov       x0, x1
0188  d65f03c0  ret

remap_mark:
0000  f100403f  cmp       x1, #0x10
0004  540001c3  b.lo      +0x3c
0008  d2800008  mov       x8, #0x0
000c  aa0103e9  mov       x9, x1
0010  3ce86800  ldr       q0, [x0, x8]
0014  4e209801  cmeq.16b  v1, v0, #0
0018  4ea11c00  orr.16b   v0, v0, v1
001c  3ca86840  str       q0, [x2, x8]
0020  91004108  add       x8, x8, #0x10
0024  d1004129  sub       x9, x9, #0x10
0028  f1003d3f  cmp       x9, #0xf
002c  54ffff28  b.hi      +0x10
0030  eb080029  subs      x9, x1, x8
0034  540000a8  b.hi      +0x48
0038  1400003d  b         +0x12c
003c  d2800008  mov       x8, #0x0
0040  eb080029  subs      x9, x1, x8
0044  54000749  b.ls      +0x12c
0048  f100213f  cmp       x9, #0x8
004c  54000062  b.hs      +0x58
0050  aa0803eb  mov       x11, x8
0054  1400002c  b         +0x104
0058  f101013f  cmp       x9, #0x40
005c  54000062  b.hs      +0x68
0060  d280000a  mov       x10, #0x0
0064  14000018  b         +0xc4
0068  927ae52a  and       x10, x9, #0xffffffffffffffc0
006c  9100810c  add       x12, x8, #0x20
0070  8b0c004b  add       x11, x2, x12
0074  8b0c000c  add       x12, x0, x12
0078  aa0a03ed  mov       x13, x10
007c  ad7f0580  ldp       q0, q1, [x12, #-0x20]
0080  acc20d82  ldp       q2, q3, [x12], #0x40
0084  4e209804  cmeq.16b  v4, v0, #0
0088  4e209825  cmeq.16b  v5, v1, #0
008c  4e209846  cmeq.16b  v6, v2, #0
0090  4e209867  cmeq.16b  v7, v3, #0
0094  4ea41c00  orr.16b   v0, v0, v4
0098  4ea51c21  orr.16b   v1, v1, v5
009c  4ea61c42  orr.16b   v2, v2, v6
00a0  4ea71c63  orr.16b   v3, v3, v7
00a4  ad3f0560  stp       q0, q1, [x11, #-0x20]
00a8  ac820d62  stp       q2, q3, [x11], #0x40
00ac  f10101ad  subs      x13, x13, #0x40
00b0  54fffe61  b.ne      +0x7c
00b4  eb0a013f  cmp       x9, x10
00b8  540003a0  b.eq      +0x12c
00bc  f27d093f  tst       x9, #0x38
00c0  54000200  b.eq      +0x100
00c4  927df12c  and       x12, x9, #0xfffffffffffffff8
00c8  8b0c010b  add       x11, x8, x12
00cc  cb0c014d  sub       x13, x10, x12
00d0  8b08014a  add       x10, x10, x8
00d4  8b0a0008  add       x8, x0, x10
00d8  8b0a004a  add       x10, x2, x10
00dc  fc408500  ldr       d0, [x8], #0x8
00e0  0e209801  cmeq.8b   v1, v0, #0
00e4  0ea11c00  orr.8b    v0, v0, v1
00e8  fc008540  str       d0, [x10], #0x8
00ec  b10021ad  adds      x13, x13, #0x8
00f0  54ffff61  b.ne      +0xdc
00f4  eb0c013f  cmp       x9, x12
00f8  54000061  b.ne      +0x104
00fc  1400000c  b         +0x12c
0100  8b0a010b  add       x11, x8, x10
0104  cb0b0028  sub       x8, x1, x11
0108  8b0b0049  add       x9, x2, x11
010c  8b0b000a  add       x10, x0, x11
0110  52801feb  mov       w11, #0xff
0114  3840154c  ldrb      w12, [x10], #0x1
0118  7100019f  cmp       w12, #0x0
011c  1a8c016c  csel      w12, w11, w12, eq
0120  3800152c  strb      w12, [x9], #0x1
0124  f1000508  subs      x8, x8, #0x1
0128  54ffff61  b.ne      +0x114
012c  aa0103e0  mov       x0, x1
0130  d65f03c0  ret

remap_clip:
0000  f100403f  cmp       x1, #0x10
0004  540001e3  b.lo      +0x40
0008  d280000a  mov       x10, #0x0
000c  4e010c80  dup.16b   v0, w4
0010  aa0103e8  mov       x8, x1
0014  3cea6801  ldr       q1, [x0, x10]
0018  6e206c21  umin.16b  v1, v1, v0
001c  3caa6841  str       q1, [x2, x10]
0020  9100414a  add       x10, x10, #0x10
0024  d1004108  sub       x8, x8, #0x10
0028  f1003d1f  cmp       x8, #0xf
002c  54ffff48  b.hi      +0x14
0030  eb0a0029  subs      x9, x1, x10
0034  540000c8  b.hi      +0x4c
0038  aa0103e0  mov       x0, x1
003c  d65f03c0  ret
0040  d280000a  mov       x10, #0x0
0044  eb0a0029  subs      x9, x1, x10
0048  54ffff89  b.ls      +0x38
004c  6dbc3bef  stp       d15, d14, [sp, #-0x40]!
0050  6d0133ed  stp       d13, d12, [sp, #0x10]
0054  6d022beb  stp       d11, d10, [sp, #0x20]
0058  6d0323e9  stp       d9, d8, [sp, #0x30]
005c  12001c88  and       w8, w4, #0xff
0060  f100213f  cmp       x9, #0x8
0064  54000062  b.hs      +0x70
0068  aa0a03ee  mov       x14, x10
006c  1400005a  b         +0x1d4
0070  4e040d00  dup.4s    v0, w8
0074  b000000b  adrp      x11, 0x100002000
0078  b000000c  adrp      x12, 0x100002000
007c  f101013f  cmp       x9, #0x40
0080  54000062  b.hs      +0x8c
0084  d280000d  mov       x13, #0x0
0088  1400003c  b         +0x178
008c  927ae52d  and       x13, x9, #0xffffffffffffffc0
0090  9100814f  add       x15, x10, #0x20
0094  8b0f004e  add       x14, x2, x15
0098  8b0f000f  add       x15, x0, x15
009c  b0000010  adrp      x16, 0x100002000
00a0  3dc0ee01  ldr       q1, [x16, #0x3b0]
00a4  3dc0f162  ldr       q2, [x11, #0x3c0]
00a8  3dc0f583  ldr       q3, [x12, #0x3d0]
00ac  b0000010  adrp      x16, 0x100002000
00b0  3dc0fa04  ldr       q4, [x16, #0x3e0]
00b4  aa0d03f0  mov       x16, x13
00b8  b0000011  adrp      x17, 0x100002000
00bc  3dc0fe25  ldr       q5, [x17, #0x3f0]
00c0  ad7f1de6  ldp       q6, q7, [x15, #-0x20]
00c4  4e0100d0  tbl.16b   v16, { v6 }, v1
00c8  4e0200d1  tbl.16b   v17, { v6 }, v2
00cc  4e0300d2  tbl.16b   v18, { v6 }, v3
00d0  4e0400c6  tbl.16b   v6, { v6 }, v4
00d4  4e0100f3  tbl.16b   v19, { v7 }, v1
00d8  4e0200f4  tbl.16b   v20, { v7 }, v2
00dc  acc259f5  ldp       q21, q22, [x15], #0x40
00e0  4e0300f7  tbl.16b   v23, { v7 }, v3
00e4  4e0400e7  tbl.16b   v7, { v7 }, v4
00e8  4e0102b8  tbl.16b   v24, { v21 }, v1
00ec  4e0202b9  tbl.16b   v25, { v21 }, v2
00f0  4e0302ba  tbl.16b   v26, { v21 }, v3
00f4  4e0402b5  tbl.16b   v21, { v21 }, v4
00f8  4e0102db  tbl.16b   v27, { v22 }, v1
00fc  4e0202dc  tbl.16b   v28, { v22 }, v2
0100  4e0302dd  tbl.16b   v29, { v22 }, v3
0104  4e0402d6  tbl.16b   v22, { v22 }, v4
0108  6ea66c0a  umin.4s   v10, v0, v6
010c  6eb26c09  umin.4s   v9, v0, v18
0110  6eb16c08  umin.4s   v8, v0, v17
0114  6eb06c0b  umin.4s   v11, v0, v16
0118  6ea76c0e  umin.4s   v14, v0, v7
011c  6eb76c0d  umin.4s   v13, v0, v23
0120  6eb46c0c  umin.4s   v12, v0, v20
0124  6eb36c0f  umin.4s   v15, v0, v19
0128  6eb56c12  umin.4s   v18, v0, v21
012c  6eba6c11  umin.4s   v17, v0, v26
0130  6eb96c10  umin.4s   v16, v0, v25
0134  6eb86c13  umin.4s   v19, v0, v24
0138  6eb66c16  umin.4s   v22, v0, v22
013c  6ebd6c15  umin.4s   v21, v0, v29
0140  6ebc6c14  umin.4s   v20, v0, v28
0144  6ebb6c17  umin.4s   v23, v0, v27
0148  4e056106  tbl.16b   v6, { v8, v9, v10, v11 }, v5
014c  4e056187  tbl.16b   v7, { v12, v13, v14, v15 }, v5
0150  4e056210  tbl.16b   v16, { v16, v17, v18, v19 }, v5
0154  ad3f1dc6  stp       q6, q7, [x14, #-0x20]
0158  4e056286  tbl.16b   v6, { v20, v21, v22, v23 }, v5
015c  ac8219d0  stp       q16, q6, [x14], #0x40
0160  f1010210  subs      x16, x16, #0x40
0164  54fffae1  b.ne      +0xc0
0168  eb0d013f  cmp       x9, x13
016c  54000460  b.eq      +0x1f8
0170  f27d093f  tst       x9, #0x38
0174  540002e0  b.eq      +0x1d0
0178  927df12f  and       x15, x9, #0xfffffffffffffff8
017c  8b0f014e  add       x14, x10, x15
0180  cb0f01b0  sub       x16, x13, x15
0184  8b0a01ad  add       x13, x13, x10
0188  8b0d000a  add       x10, x0, x13
018c  8b0d004d  add       x13, x2, x13
0190  3dc0f161  ldr       q1, [x11, #0x3c0]
0194  3dc0f582  ldr       q2, [x12, #0x3d0]
0198  b000000b  adrp      x11, 0x100002000
019c  3dc10163  ldr       q3, [x11, #0x400]
01a0  fc408544  ldr       d4, [x10], #0x8
01a4  4e010085  tbl.16b   v5, { v4 }, v1
01a8  4e020084  tbl.16b   v4, { v4 }, v2
01ac  6ea46c07  umin.4s   v7, v0, v4
01b0  6ea56c06  umin.4s   v6, v0, v5
01b4  4e0320c4  tbl.16b   v4, { v6, v7 }, v3
01b8  fc0085a4  str       d4, [x13], #0x8
01bc  b1002210  adds      x16, x16, #0x8
01c0  54ffff01  b.ne      +0x1a0
01c4  eb0f013f  cmp       x9, x15
01c8  54000061  b.ne      +0x1d4
01cc  1400000b  b         +0x1f8
01d0  8b0d014e  add       x14, x10, x13
01d4  cb0e0029  sub       x9, x1, x14
01d8  8b0e004a  add       x10, x2, x14
01dc  8b0e000b  add       x11, x0, x14
01e0  3840156c  ldrb      w12, [x11], #0x1
01e4  6b0c011f  cmp       w8, w12
01e8  1a8c310c  csel      w12, w8, w12, lo
01ec  3800154c  strb      w12, [x10], #0x1
01f0  f1000529  subs      x9, x9, #0x1
01f4  54ffff61  b.ne      +0x1e0
01f8  6d4323e9  ldp       d9, d8, [sp, #0x30]
01fc  6d422beb  ldp       d11, d10, [sp, #0x20]
0200  6d4133ed  ldp       d13, d12, [sp, #0x10]
0204  6cc43bef  ldp       d15, d14, [sp], #0x40
0208  aa0103e0  mov       x0, x1
020c  d65f03c0  ret
