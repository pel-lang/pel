extents_allocate8:
0000  aa0003e8  mov       x8, x0
0004  d2800000  mov       x0, #0x0
0008  d346fc49  lsr       x9, x2, #6
000c  f240145f  tst       x2, #0x3f
0010  1a9f07ea  cset      w10, ne
0014  9a89052b  cinc      x11, x9, ne
0018  b400032b  cbz       x11, +0x7c
001c  eb01017f  cmp       x11, x1
0020  540002e2  b.hs      +0x7c
0024  f940010c  ldr       x12, [x8]
0028  b100059f  cmn       x12, #0x1
002c  54000260  b.eq      +0x78
0030  52800020  mov       w0, #0x1
0034  5280002d  mov       w13, #0x1
0038  eb0d003f  cmp       x1, x13
003c  540001e0  b.eq      +0x78
0040  f86d790e  ldr       x14, [x8, x13, lsl #3]
0044  f10001df  cmp       x14, #0x0
0048  9a8d0400  csinc     x0, x0, x13, eq
004c  910005ad  add       x13, x13, #0x1
0050  8b00016e  add       x14, x11, x0
0054  eb0d01df  cmp       x14, x13
0058  54ffff01  b.ne      +0x38
005c  b4000100  cbz       x0, +0x7c
0060  9100058c  add       x12, x12, #0x1
0064  f900010c  str       x12, [x8]
0068  f100217f  cmp       x11, #0x8
006c  540000a2  b.hs      +0x80
0070  d280000d  mov       x13, #0x0
0074  1400000e  b         +0xac
0078  d2800000  mov       x0, #0x0
007c  d65f03c0  ret
0080  927ddd6d  and       x13, x11, #0x7fffffffffffff8
0084  4e080d80  dup.2d    v0, x12
0088  8b000d0e  add       x14, x8, x0, lsl #3
008c  910081ce  add       x14, x14, #0x20
0090  aa0d03ef  mov       x15, x13
0094  ad3f01c0  stp       q0, q0, [x14, #-0x20]
0098  ac8201c0  stp       q0, q0, [x14], #0x40
009c  f10021ef  subs      x15, x15, #0x8
00a0  54ffffa1  b.ne      +0x94
00a4  eb0d017f  cmp       x11, x13
00a8  54fffea0  b.eq      +0x7c
00ac  8b0a0129  add       x9, x9, x10
00b0  cb0d0129  sub       x9, x9, x13
00b4  8b0d0d08  add       x8, x8, x13, lsl #3
00b8  8b000d08  add       x8, x8, x0, lsl #3
00bc  f800850c  str       x12, [x8], #0x8
00c0  f1000529  subs      x9, x9, #0x1
00c4  54ffffc1  b.ne      +0xbc
00c8  17ffffed  b         +0x7c

extents_release8:
0000  d2800008  mov       x8, #0x0
0004  d346fc69  lsr       x9, x3, #6
0008  f240147f  tst       x3, #0x3f
000c  9a890529  cinc      x9, x9, ne
0010  eb02002a  subs      x10, x1, x2
0014  54000589  b.ls      +0xc4
0018  b4000562  cbz       x2, +0xc4
001c  b4000549  cbz       x9, +0xc4
0020  d2800008  mov       x8, #0x0
0024  b4000504  cbz       x4, +0xc4
0028  eb09015f  cmp       x10, x9
002c  540004c3  b.lo      +0xc4
0030  f9400008  ldr       x8, [x0]
0034  eb04011f  cmp       x8, x4
0038  54000343  b.lo      +0xa0
003c  8b020c08  add       x8, x0, x2, lsl #3
0040  f100085f  cmp       x2, #0x2
0044  54000083  b.lo      +0x54
0048  f85f810a  ldur      x10, [x8, #-0x8]
004c  eb04015f  cmp       x10, x4
0050  54000280  b.eq      +0xa0
0054  8b02012a  add       x10, x9, x2
0058  eb01015f  cmp       x10, x1
005c  54000082  b.hs      +0x6c
0060  f86a780a  ldr       x10, [x0, x10, lsl #3]
0064  eb04015f  cmp       x10, x4
0068  540001c0  b.eq      +0xa0
006c  f940010a  ldr       x10, [x8]
0070  eb04015f  cmp       x10, x4
0074  54000161  b.ne      +0xa0
0078  5280002b  mov       w11, #0x1
007c  aa0b03ea  mov       x10, x11
0080  eb0b013f  cmp       x9, x11
0084  540000a0  b.eq      +0x98
0088  f86a790c  ldr       x12, [x8, x10, lsl #3]
008c  9100054b  add       x11, x10, #0x1
0090  eb04019f  cmp       x12, x4
0094  54ffff40  b.eq      +0x7c
0098  eb09015f  cmp       x10, x9
009c  54000062  b.hs      +0xa8
00a0  d2800000  mov       x0, #0x0
00a4  d65f03c0  ret
00a8  a9bf7bfd  stp       x29, x30, [sp, #-0x10]!
00ac  910003fd  mov       x29, sp
00b0  d37df121  lsl       x1, x9, #3
00b4  aa0803e0  mov       x0, x8
00b8  94000096  bl        bzero.stub
00bc  52800028  mov       w8, #0x1
00c0  a8c17bfd  ldp       x29, x30, [sp], #0x10
00c4  aa0803e0  mov       x0, x8
00c8  d65f03c0  ret

extents_resize8:
0000  a9ba6ffc  stp       x28, x27, [sp, #-0x60]!
0004  a90167fa  stp       x26, x25, [sp, #0x10]
0008  a9025ff8  stp       x24, x23, [sp, #0x20]
000c  a90357f6  stp       x22, x21, [sp, #0x30]
0010  a9044ff4  stp       x20, x19, [sp, #0x40]
0014  a9057bfd  stp       x29, x30, [sp, #0x50]
0018  910143fd  add       x29, sp, #0x50
001c  d2800009  mov       x9, #0x0
0020  d346fca8  lsr       x8, x5, #6
0024  f24014bf  tst       x5, #0x3f
0028  9a88050a  cinc      x10, x8, ne
002c  d346fcf3  lsr       x19, x7, #6
0030  f24014ff  tst       x7, #0x3f
0034  1a9f07f4  cset      w20, ne
0038  9a930675  cinc      x21, x19, ne
003c  eb040028  subs      x8, x1, x4
0040  54000489  b.ls      +0xd0
0044  b4000464  cbz       x4, +0xd0
0048  b400044a  cbz       x10, +0xd0
004c  d2800009  mov       x9, #0x0
0050  b4000406  cbz       x6, +0xd0
0054  eb0a011f  cmp       x8, x10
0058  540003c3  b.lo      +0xd0
005c  f940000c  ldr       x12, [x0]
0060  eb06019f  cmp       x12, x6
0064  54000343  b.lo      +0xcc
0068  8b040c08  add       x8, x0, x4, lsl #3
006c  f100089f  cmp       x4, #0x2
0070  54000083  b.lo      +0x80
0074  f85f8109  ldur      x9, [x8, #-0x8]
0078  eb06013f  cmp       x9, x6
007c  54000280  b.eq      +0xcc
0080  8b04014b  add       x11, x10, x4
0084  eb01017f  cmp       x11, x1
0088  54000082  b.hs      +0x98
008c  f86b7809  ldr       x9, [x0, x11, lsl #3]
0090  eb06013f  cmp       x9, x6
0094  540001c0  b.eq      +0xcc
0098  f9400109  ldr       x9, [x8]
009c  eb06013f  cmp       x9, x6
00a0  54000161  b.ne      +0xcc
00a4  5280002d  mov       w13, #0x1
00a8  aa0d03e9  mov       x9, x13
00ac  eb0d015f  cmp       x10, x13
00b0  540000a0  b.eq      +0xc4
00b4  f869790e  ldr       x14, [x8, x9, lsl #3]
00b8  9100052d  add       x13, x9, #0x1
00bc  eb0601df  cmp       x14, x6
00c0  54ffff40  b.eq      +0xa8
00c4  eb0a013f  cmp       x9, x10
00c8  54000142  b.hs      +0xf0
00cc  d2800009  mov       x9, #0x0
00d0  aa0903e0  mov       x0, x9
00d4  a9457bfd  ldp       x29, x30, [sp, #0x50]
00d8  a9444ff4  ldp       x20, x19, [sp, #0x40]
00dc  a94357f6  ldp       x22, x21, [sp, #0x30]
00e0  a9425ff8  ldp       x24, x23, [sp, #0x20]
00e4  a94167fa  ldp       x26, x25, [sp, #0x10]
00e8  a8c66ffc  ldp       x28, x27, [sp], #0x60
00ec  d65f03c0  ret
00f0  d2800009  mov       x9, #0x0
00f4  b4fffef5  cbz       x21, +0xd0
00f8  eb0102bf  cmp       x21, x1
00fc  54fffea2  b.hs      +0xd0
0100  b100059f  cmn       x12, #0x1
0104  54fffe60  b.eq      +0xd0
0108  52800036  mov       w22, #0x1
010c  52800029  mov       w9, #0x1
0110  eb01013f  cmp       x9, x1
0114  54fffdc0  b.eq      +0xcc
0118  f869780c  ldr       x12, [x0, x9, lsl #3]
011c  eb0b013f  cmp       x9, x11
0120  fa443120  ccmp      x9, x4, #0x0, lo
0124  9100052d  add       x13, x9, #0x1
0128  9a8926ce  csinc     x14, x22, x9, hs
012c  f100019f  cmp       x12, #0x0
0130  9a9611d6  csel      x22, x14, x22, ne
0134  9a8905a9  csinc     x9, x13, x9, eq
0138  cb16012c  sub       x12, x9, x22
013c  eb15019f  cmp       x12, x21
0140  54fffe81  b.ne      +0x110
0144  b4fffc56  cbz       x22, +0xcc
0148  aa0203f7  mov       x23, x2
014c  aa0403f8  mov       x24, x4
0150  aa0503f9  mov       x25, x5
0154  aa0703fa  mov       x26, x7
0158  d37df141  lsl       x1, x10, #3
015c  aa0003fb  mov       x27, x0
0160  aa0803e0  mov       x0, x8
0164  94000038  bl        bzero.stub
0168  aa1b03ee  mov       x14, x27
016c  f9400368  ldr       x8, [x27]
0170  91000508  add       x8, x8, #0x1
0174  f9000368  str       x8, [x27]
0178  f10022bf  cmp       x21, #0x8
017c  54000102  b.hs      +0x19c
0180  d280000f  mov       x15, #0x0
0184  aa1a03e9  mov       x9, x26
0188  aa1903ea  mov       x10, x25
018c  aa1803ec  mov       x12, x24
0190  aa1703ed  mov       x13, x23
0194  aa1603eb  mov       x11, x22
0198  14000011  b         +0x1dc
019c  927ddeaf  and       x15, x21, #0x7fffffffffffff8
01a0  4e080d00  dup.2d    v0, x8
01a4  aa1603eb  mov       x11, x22
01a8  8b160dc9  add       x9, x14, x22, lsl #3
01ac  91008130  add       x16, x9, #0x20
01b0  aa0f03f1  mov       x17, x15
01b4  aa1a03e9  mov       x9, x26
01b8  aa1903ea  mov       x10, x25
01bc  aa1803ec  mov       x12, x24
01c0  aa1703ed  mov       x13, x23
01c4  ad3f0200  stp       q0, q0, [x16, #-0x20]
01c8  ac820200  stp       q0, q0, [x16], #0x40
01cc  f1002231  subs      x17, x17, #0x8
01d0  54ffffa1  b.ne      +0x1c4
01d4  eb0f02bf  cmp       x21, x15
01d8  54000100  b.eq      +0x1f8
01dc  8b140270  add       x16, x19, x20
01e0  cb0f0210  sub       x16, x16, x15
01e4  8b0f0dce  add       x14, x14, x15, lsl #3
01e8  8b0b0dce  add       x14, x14, x11, lsl #3
01ec  f80085c8  str       x8, [x14], #0x8
01f0  f1000610  subs      x16, x16, #0x1
01f4  54ffffc1  b.ne      +0x1ec
01f8  eb0c017f  cmp       x11, x12
01fc  54000061  b.ne      +0x208
0200  aa0c03e9  mov       x9, x12
0204  17ffffb3  b         +0xd0
0208  8b0b19a8  add       x8, x13, x11, lsl #6
020c  d1010100  sub       x0, x8, #0x40
0210  8b0c19a8  add       x8, x13, x12, lsl #6
0214  d1010101  sub       x1, x8, #0x40
0218  eb09015f  cmp       x10, x9
021c  9a893142  csel      x2, x10, x9, lo
0220  94000027  bl        memmove.stub
0224  aa1603e9  mov       x9, x22
0228  17ffffaa  b         +0xd0
