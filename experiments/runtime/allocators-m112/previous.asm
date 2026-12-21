heap_allocate:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007f4  str       x20, [sp, #0x8]
000c  f9000bf5  str       x21, [sp, #0x10]
0010  f9000ff6  str       x22, [sp, #0x18]
0014  f90013f7  str       x23, [sp, #0x20]
0018  f90017f8  str       x24, [sp, #0x28]
001c  f9001bfd  str       x29, [sp, #0x30]
0020  f9001ffe  str       x30, [sp, #0x38]
0024  1000093d  adr       x29, 0x100000b88
0028  d280000a  mov       x10, #0x0
002c  f86a780a  ldr       x10, [x0, x10, lsl #3]
0030  d29fffeb  mov       x11, #0xffff
0034  d282000c  mov       x12, #0x1000
0038  9b0c7d6b  mul       x11, x11, x12
003c  913ffd6b  add       x11, x11, #0xfff
0040  d374cd6b  lsl       x11, x11, #12
0044  913ffd6b  add       x11, x11, #0xfff
0048  d374cd6b  lsl       x11, x11, #12
004c  913ffd6b  add       x11, x11, #0xfff
0050  d374cd6b  lsl       x11, x11, #12
0054  913ffd6b  add       x11, x11, #0xfff
0058  eb0b015f  cmp       x10, x11
005c  54000061  b.ne      +0x68
0060  d2800003  mov       x3, #0x0
0064  1400002e  b         +0x11c
0068  d2800023  mov       x3, #0x1
006c  d2800005  mov       x5, #0x0
0070  aa0003f3  mov       x19, x0
0074  aa0103f4  mov       x20, x1
0078  aa0203f5  mov       x21, x2
007c  aa0303f6  mov       x22, x3
0080  aa0503e2  mov       x2, x5
0084  aa0503e3  mov       x3, x5
0088  aa1503e4  mov       x4, x21
008c  aa1603e7  mov       x7, x22
0090  d63f03a0  blr       x29
0094  aa0003ea  mov       x10, x0
0098  aa1303e0  mov       x0, x19
009c  aa1403e1  mov       x1, x20
00a0  aa1503e2  mov       x2, x21
00a4  aa0a03e4  mov       x4, x10
00a8  d280000b  mov       x11, #0x0
00ac  eb0b009f  cmp       x4, x11
00b0  54000061  b.ne      +0xbc
00b4  d2800003  mov       x3, #0x0
00b8  14000019  b         +0x11c
00bc  d280000a  mov       x10, #0x0
00c0  f86a780a  ldr       x10, [x0, x10, lsl #3]
00c4  91000545  add       x5, x10, #0x1
00c8  d2800003  mov       x3, #0x0
00cc  aa0003f3  mov       x19, x0
00d0  aa0103f4  mov       x20, x1
00d4  aa0203f5  mov       x21, x2
00d8  aa0303f6  mov       x22, x3
00dc  aa0403f7  mov       x23, x4
00e0  aa0503f8  mov       x24, x5
00e4  aa1703e2  mov       x2, x23
00e8  aa1503e3  mov       x3, x21
00ec  aa1803e4  mov       x4, x24
00f0  aa1603e7  mov       x7, x22
00f4  d63f03a0  blr       x29
00f8  aa0003ea  mov       x10, x0
00fc  aa1303e0  mov       x0, x19
0100  aa1403e1  mov       x1, x20
0104  aa1703e4  mov       x4, x23
0108  aa1803e5  mov       x5, x24
010c  aa0a03e6  mov       x6, x10
0110  d280000a  mov       x10, #0x0
0114  f82a7805  str       x5, [x0, x10, lsl #3]
0118  aa0403e3  mov       x3, x4
011c  aa0303e0  mov       x0, x3
0120  f94003f3  ldr       x19, [sp]
0124  f94007f4  ldr       x20, [sp, #0x8]
0128  f9400bf5  ldr       x21, [sp, #0x10]
012c  f9400ff6  ldr       x22, [sp, #0x18]
0130  f94013f7  ldr       x23, [sp, #0x20]
0134  f94017f8  ldr       x24, [sp, #0x28]
0138  f9401bfd  ldr       x29, [sp, #0x30]
013c  f9401ffe  ldr       x30, [sp, #0x38]
0140  910183ff  add       sp, sp, #0x60
0144  d65f03c0  ret
0148  b4000067  cbz       x7, +0x154
014c  d10004e7  sub       x7, x7, #0x1
0150  14000002  b         +0x158
0154  14000055  b         +0x2a8
0158  14000001  b         +0x15c
015c  d10183ff  sub       sp, sp, #0x60
0160  f90003fd  str       x29, [sp]
0164  f90007fe  str       x30, [sp, #0x8]
0168  10000a1d  adr       x29, 0x100000ce8
016c  d280000b  mov       x11, #0x0
0170  eb0b009f  cmp       x4, x11
0174  9a9f17ea  cset      x10, eq
0178  d280000b  mov       x11, #0x0
017c  eb0b015f  cmp       x10, x11
0180  9a9f17ea  cset      x10, eq
0184  eb01009f  cmp       x4, x1
0188  9a9f27eb  cset      x11, lo
018c  d280000c  mov       x12, #0x0
0190  eb0c017f  cmp       x11, x12
0194  9a9f17eb  cset      x11, eq
0198  d280000c  mov       x12, #0x0
019c  eb0c017f  cmp       x11, x12
01a0  9a9f17eb  cset      x11, eq
01a4  8b0b014a  add       x10, x10, x11
01a8  d280004b  mov       x11, #0x2
01ac  eb0b015f  cmp       x10, x11
01b0  9a9f17ea  cset      x10, eq
01b4  d280000b  mov       x11, #0x0
01b8  eb0b015f  cmp       x10, x11
01bc  54000061  b.ne      +0x1c8
01c0  d2800005  mov       x5, #0x0
01c4  14000034  b         +0x294
01c8  d2800026  mov       x6, #0x1
01cc  d2800027  mov       x7, #0x1
01d0  eb0100df  cmp       x6, x1
01d4  9a9f27ea  cset      x10, lo
01d8  cb0700cb  sub       x11, x6, x7
01dc  eb04017f  cmp       x11, x4
01e0  9a9f27eb  cset      x11, lo
01e4  8b0b014a  add       x10, x10, x11
01e8  d280004b  mov       x11, #0x2
01ec  eb0b015f  cmp       x10, x11
01f0  54000461  b.ne      +0x27c
01f4  f866780a  ldr       x10, [x0, x6, lsl #3]
01f8  d280000b  mov       x11, #0x0
01fc  eb0b015f  cmp       x10, x11
0200  9a9f17ea  cset      x10, eq
0204  d280000b  mov       x11, #0x0
0208  eb0b015f  cmp       x10, x11
020c  9a9f17ea  cset      x10, eq
0210  eb0200df  cmp       x6, x2
0214  9a9f27eb  cset      x11, lo
0218  d280000c  mov       x12, #0x0
021c  eb0c017f  cmp       x11, x12
0220  9a9f17eb  cset      x11, eq
0224  eb0300df  cmp       x6, x3
0228  9a9f27ec  cset      x12, lo
022c  d280000d  mov       x13, #0x0
0230  eb0d019f  cmp       x12, x13
0234  9a9f17ec  cset      x12, eq
0238  d280000d  mov       x13, #0x0
023c  eb0d019f  cmp       x12, x13
0240  9a9f17ec  cset      x12, eq
0244  8b0c016b  add       x11, x11, x12
0248  d280004c  mov       x12, #0x2
024c  eb0c017f  cmp       x11, x12
0250  9a9f17eb  cset      x11, eq
0254  d280000c  mov       x12, #0x0
0258  eb0c017f  cmp       x11, x12
025c  9a9f17eb  cset      x11, eq
0260  8b0b014a  add       x10, x10, x11
0264  d280004b  mov       x11, #0x2
0268  eb0b015f  cmp       x10, x11
026c  54000041  b.ne      +0x274
0270  910004c7  add       x7, x6, #0x1
0274  910004c6  add       x6, x6, #0x1
0278  17ffffd6  b         +0x1d0
027c  cb0700ca  sub       x10, x6, x7
0280  eb04015f  cmp       x10, x4
0284  54000061  b.ne      +0x290
0288  aa0703e5  mov       x5, x7
028c  14000002  b         +0x294
0290  d2800005  mov       x5, #0x0
0294  aa0503e0  mov       x0, x5
0298  f94003fd  ldr       x29, [sp]
029c  f94007fe  ldr       x30, [sp, #0x8]
02a0  910183ff  add       sp, sp, #0x60
02a4  d65f03c0  ret
02a8  d2800006  mov       x6, #0x0
02ac  14000004  b         +0x2bc
02b0  8b06004a  add       x10, x2, x6
02b4  f82a7804  str       x4, [x0, x10, lsl #3]
02b8  910004c6  add       x6, x6, #0x1
02bc  eb0300df  cmp       x6, x3
02c0  54ffff83  b.lo      +0x2b0
02c4  aa0303e0  mov       x0, x3
02c8  d65f03c0  ret

heap_release:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007f4  str       x20, [sp, #0x8]
000c  f9000bf5  str       x21, [sp, #0x10]
0010  f9000ff6  str       x22, [sp, #0x18]
0014  f90013f9  str       x25, [sp, #0x20]
0018  f90017fd  str       x29, [sp, #0x28]
001c  f9001bfe  str       x30, [sp, #0x30]
0020  100004dd  adr       x29, 0x100000dc8
0024  d2800025  mov       x5, #0x1
0028  aa0003f3  mov       x19, x0
002c  aa0103f4  mov       x20, x1
0030  aa0203f5  mov       x21, x2
0034  aa0303f6  mov       x22, x3
0038  aa0503e7  mov       x7, x5
003c  d63f03a0  blr       x29
0040  aa0003ea  mov       x10, x0
0044  aa1303e0  mov       x0, x19
0048  aa1403e1  mov       x1, x20
004c  aa1503e2  mov       x2, x21
0050  aa1603e3  mov       x3, x22
0054  aa0a03e6  mov       x6, x10
0058  d280000b  mov       x11, #0x0
005c  eb0b00df  cmp       x6, x11
0060  54000061  b.ne      +0x6c
0064  d2800005  mov       x5, #0x0
0068  1400000a  b         +0x90
006c  d2800005  mov       x5, #0x0
0070  d2800008  mov       x8, #0x0
0074  aa0603f9  mov       x25, x6
0078  aa0803e4  mov       x4, x8
007c  aa0503e7  mov       x7, x5
0080  d63f03a0  blr       x29
0084  aa1903e6  mov       x6, x25
0088  aa0003e7  mov       x7, x0
008c  d2800025  mov       x5, #0x1
0090  aa0503e0  mov       x0, x5
0094  f94003f3  ldr       x19, [sp]
0098  f94007f4  ldr       x20, [sp, #0x8]
009c  f9400bf5  ldr       x21, [sp, #0x10]
00a0  f9400ff6  ldr       x22, [sp, #0x18]
00a4  f94013f9  ldr       x25, [sp, #0x20]
00a8  f94017fd  ldr       x29, [sp, #0x28]
00ac  f9401bfe  ldr       x30, [sp, #0x30]
00b0  910183ff  add       sp, sp, #0x60
00b4  d65f03c0  ret
00b8  b4000067  cbz       x7, +0xc4
00bc  d10004e7  sub       x7, x7, #0x1
00c0  14000002  b         +0xc8
00c4  14000091  b         +0x308
00c8  14000001  b         +0xcc
00cc  d2800005  mov       x5, #0x0
00d0  d2800006  mov       x6, #0x0
00d4  d280000b  mov       x11, #0x0
00d8  eb0b005f  cmp       x2, x11
00dc  9a9f17ea  cset      x10, eq
00e0  d280000b  mov       x11, #0x0
00e4  eb0b015f  cmp       x10, x11
00e8  9a9f17ea  cset      x10, eq
00ec  eb01005f  cmp       x2, x1
00f0  9a9f27eb  cset      x11, lo
00f4  d280000c  mov       x12, #0x0
00f8  eb0c017f  cmp       x11, x12
00fc  9a9f17eb  cset      x11, eq
0100  d280000c  mov       x12, #0x0
0104  eb0c017f  cmp       x11, x12
0108  9a9f17eb  cset      x11, eq
010c  8b0b014a  add       x10, x10, x11
0110  d280004b  mov       x11, #0x2
0114  eb0b015f  cmp       x10, x11
0118  9a9f17ea  cset      x10, eq
011c  d280000b  mov       x11, #0x0
0120  eb0b015f  cmp       x10, x11
0124  9a9f17ea  cset      x10, eq
0128  d280000b  mov       x11, #0x0
012c  eb0b015f  cmp       x10, x11
0130  9a9f17ea  cset      x10, eq
0134  d280000c  mov       x12, #0x0
0138  eb0c007f  cmp       x3, x12
013c  9a9f17eb  cset      x11, eq
0140  d280000c  mov       x12, #0x0
0144  eb0c017f  cmp       x11, x12
0148  9a9f17eb  cset      x11, eq
014c  8b0b014a  add       x10, x10, x11
0150  d280004b  mov       x11, #0x2
0154  eb0b015f  cmp       x10, x11
0158  9a9f17ea  cset      x10, eq
015c  d280000b  mov       x11, #0x0
0160  eb0b015f  cmp       x10, x11
0164  9a9f17ea  cset      x10, eq
0168  d280000b  mov       x11, #0x0
016c  eb0b015f  cmp       x10, x11
0170  9a9f17ea  cset      x10, eq
0174  d280000c  mov       x12, #0x0
0178  eb0c009f  cmp       x4, x12
017c  9a9f17eb  cset      x11, eq
0180  d280000c  mov       x12, #0x0
0184  eb0c017f  cmp       x11, x12
0188  9a9f17eb  cset      x11, eq
018c  8b0b014a  add       x10, x10, x11
0190  d280004b  mov       x11, #0x2
0194  eb0b015f  cmp       x10, x11
0198  9a9f17ea  cset      x10, eq
019c  d280000b  mov       x11, #0x0
01a0  eb0b015f  cmp       x10, x11
01a4  54000061  b.ne      +0x1b0
01a8  d2800005  mov       x5, #0x0
01ac  d2800026  mov       x6, #0x1
01b0  d280000b  mov       x11, #0x0
01b4  eb0b00df  cmp       x6, x11
01b8  54000a41  b.ne      +0x300
01bc  cb02002a  sub       x10, x1, x2
01c0  eb03015f  cmp       x10, x3
01c4  9a9f27ea  cset      x10, lo
01c8  d280000b  mov       x11, #0x0
01cc  eb0b015f  cmp       x10, x11
01d0  9a9f17ea  cset      x10, eq
01d4  d280000b  mov       x11, #0x0
01d8  f86b780b  ldr       x11, [x0, x11, lsl #3]
01dc  eb04017f  cmp       x11, x4
01e0  9a9f27eb  cset      x11, lo
01e4  d280000c  mov       x12, #0x0
01e8  eb0c017f  cmp       x11, x12
01ec  9a9f17eb  cset      x11, eq
01f0  8b0b014a  add       x10, x10, x11
01f4  d280004b  mov       x11, #0x2
01f8  eb0b015f  cmp       x10, x11
01fc  9a9f17ea  cset      x10, eq
0200  d280000b  mov       x11, #0x0
0204  eb0b015f  cmp       x10, x11
0208  54000061  b.ne      +0x214
020c  d2800005  mov       x5, #0x0
0210  d2800026  mov       x6, #0x1
0214  d280000b  mov       x11, #0x0
0218  eb0b00df  cmp       x6, x11
021c  54000701  b.ne      +0x2fc
0220  d280002a  mov       x10, #0x1
0224  eb02015f  cmp       x10, x2
0228  540000e2  b.hs      +0x244
022c  d100044a  sub       x10, x2, #0x1
0230  f86a780a  ldr       x10, [x0, x10, lsl #3]
0234  eb04015f  cmp       x10, x4
0238  54000061  b.ne      +0x244
023c  d2800005  mov       x5, #0x0
0240  d2800026  mov       x6, #0x1
0244  d280000b  mov       x11, #0x0
0248  eb0b00df  cmp       x6, x11
024c  54000561  b.ne      +0x2f8
0250  8b030047  add       x7, x2, x3
0254  eb0100ff  cmp       x7, x1
0258  540000c2  b.hs      +0x270
025c  f867780a  ldr       x10, [x0, x7, lsl #3]
0260  eb04015f  cmp       x10, x4
0264  54000061  b.ne      +0x270
0268  d2800005  mov       x5, #0x0
026c  d2800026  mov       x6, #0x1
0270  d280000b  mov       x11, #0x0
0274  eb0b00df  cmp       x6, x11
0278  540003e1  b.ne      +0x2f4
027c  aa0203e8  mov       x8, x2
0280  d280000b  mov       x11, #0x0
0284  eb0b00df  cmp       x6, x11
0288  9a9f17ea  cset      x10, eq
028c  eb07011f  cmp       x8, x7
0290  9a9f27eb  cset      x11, lo
0294  8b0b014a  add       x10, x10, x11
0298  d280004b  mov       x11, #0x2
029c  eb0b015f  cmp       x10, x11
02a0  540001c1  b.ne      +0x2d8
02a4  f868780a  ldr       x10, [x0, x8, lsl #3]
02a8  eb04015f  cmp       x10, x4
02ac  9a9f17ea  cset      x10, eq
02b0  d280000b  mov       x11, #0x0
02b4  eb0b015f  cmp       x10, x11
02b8  54000061  b.ne      +0x2c4
02bc  d2800005  mov       x5, #0x0
02c0  d2800026  mov       x6, #0x1
02c4  d280000b  mov       x11, #0x0
02c8  eb0b00df  cmp       x6, x11
02cc  54000041  b.ne      +0x2d4
02d0  91000508  add       x8, x8, #0x1
02d4  17ffffeb  b         +0x280
02d8  d280000b  mov       x11, #0x0
02dc  eb0b00df  cmp       x6, x11
02e0  54000081  b.ne      +0x2f0
02e4  d2800025  mov       x5, #0x1
02e8  d2800026  mov       x6, #0x1
02ec  14000001  b         +0x2f0
02f0  14000001  b         +0x2f4
02f4  14000001  b         +0x2f8
02f8  14000001  b         +0x2fc
02fc  14000001  b         +0x300
0300  aa0503e0  mov       x0, x5
0304  d65f03c0  ret
0308  d2800006  mov       x6, #0x0
030c  14000004  b         +0x31c
0310  8b06004a  add       x10, x2, x6
0314  f82a7804  str       x4, [x0, x10, lsl #3]
0318  910004c6  add       x6, x6, #0x1
031c  eb0300df  cmp       x6, x3
0320  54ffff83  b.lo      +0x310
0324  aa0303e0  mov       x0, x3
0328  d65f03c0  ret

heap_resize8:
0000  d10243ff  sub       sp, sp, #0x90
0004  f90003f5  str       x21, [sp]
0008  f90007f6  str       x22, [sp, #0x8]
000c  f9000bfc  str       x28, [sp, #0x10]
0010  f9000ffd  str       x29, [sp, #0x18]
0014  f90013fe  str       x30, [sp, #0x20]
0018  10000b9d  adr       x29, 0x1000011c8
001c  910183e9  add       x9, sp, #0x60
0020  d280000a  mov       x10, #0x0
0024  f82a7924  str       x4, [x9, x10, lsl #3]
0028  d280002a  mov       x10, #0x1
002c  f82a7925  str       x5, [x9, x10, lsl #3]
0030  d280004a  mov       x10, #0x2
0034  f82a7926  str       x6, [x9, x10, lsl #3]
0038  d280006a  mov       x10, #0x3
003c  f82a7927  str       x7, [x9, x10, lsl #3]
0040  d2800028  mov       x8, #0x1
0044  d280000a  mov       x10, #0x0
0048  f86a792c  ldr       x12, [x9, x10, lsl #3]
004c  d280002a  mov       x10, #0x1
0050  f86a792d  ldr       x13, [x9, x10, lsl #3]
0054  d280004a  mov       x10, #0x2
0058  f86a792e  ldr       x14, [x9, x10, lsl #3]
005c  d280006a  mov       x10, #0x3
0060  f86a792f  ldr       x15, [x9, x10, lsl #3]
0064  aa0203f5  mov       x21, x2
0068  aa0303f6  mov       x22, x3
006c  aa0903fc  mov       x28, x9
0070  aa0c03e2  mov       x2, x12
0074  aa0d03e3  mov       x3, x13
0078  aa0e03e4  mov       x4, x14
007c  aa0f03e5  mov       x5, x15
0080  aa0803e7  mov       x7, x8
0084  d63f03a0  blr       x29
0088  aa1503e2  mov       x2, x21
008c  aa1603e3  mov       x3, x22
0090  aa1c03e9  mov       x9, x28
0094  aa0003e4  mov       x4, x0
0098  d280008a  mov       x10, #0x4
009c  f82a7924  str       x4, [x9, x10, lsl #3]
00a0  d280008a  mov       x10, #0x4
00a4  f86a792a  ldr       x10, [x9, x10, lsl #3]
00a8  d280000b  mov       x11, #0x0
00ac  eb0b015f  cmp       x10, x11
00b0  54000061  b.ne      +0xbc
00b4  d2800008  mov       x8, #0x0
00b8  1400002c  b         +0x168
00bc  d280006a  mov       x10, #0x3
00c0  f86a792a  ldr       x10, [x9, x10, lsl #3]
00c4  d280002b  mov       x11, #0x1
00c8  f86b792b  ldr       x11, [x9, x11, lsl #3]
00cc  eb0b015f  cmp       x10, x11
00d0  54000263  b.lo      +0x11c
00d4  d2800008  mov       x8, #0x0
00d8  d280000a  mov       x10, #0x0
00dc  f86a792c  ldr       x12, [x9, x10, lsl #3]
00e0  d280008a  mov       x10, #0x4
00e4  f86a792d  ldr       x13, [x9, x10, lsl #3]
00e8  d280002a  mov       x10, #0x1
00ec  f86a792e  ldr       x14, [x9, x10, lsl #3]
00f0  aa0903fc  mov       x28, x9
00f4  aa0203e0  mov       x0, x2
00f8  aa0303e1  mov       x1, x3
00fc  aa0c03e2  mov       x2, x12
0100  aa0d03e3  mov       x3, x13
0104  aa0e03e4  mov       x4, x14
0108  aa0803e7  mov       x7, x8
010c  d63f03a0  blr       x29
0110  aa1c03e9  mov       x9, x28
0114  aa0003e4  mov       x4, x0
0118  14000012  b         +0x160
011c  d2800008  mov       x8, #0x0
0120  d280000a  mov       x10, #0x0
0124  f86a792c  ldr       x12, [x9, x10, lsl #3]
0128  d280008a  mov       x10, #0x4
012c  f86a792d  ldr       x13, [x9, x10, lsl #3]
0130  d280006a  mov       x10, #0x3
0134  f86a792e  ldr       x14, [x9, x10, lsl #3]
0138  aa0903fc  mov       x28, x9
013c  aa0203e0  mov       x0, x2
0140  aa0303e1  mov       x1, x3
0144  aa0c03e2  mov       x2, x12
0148  aa0d03e3  mov       x3, x13
014c  aa0e03e4  mov       x4, x14
0150  aa0803e7  mov       x7, x8
0154  d63f03a0  blr       x29
0158  aa1c03e9  mov       x9, x28
015c  aa0003e4  mov       x4, x0
0160  d280008a  mov       x10, #0x4
0164  f86a7928  ldr       x8, [x9, x10, lsl #3]
0168  aa0803e0  mov       x0, x8
016c  f94003f5  ldr       x21, [sp]
0170  f94007f6  ldr       x22, [sp, #0x8]
0174  f9400bfc  ldr       x28, [sp, #0x10]
0178  f9400ffd  ldr       x29, [sp, #0x18]
017c  f94013fe  ldr       x30, [sp, #0x20]
0180  910243ff  add       sp, sp, #0x90
0184  d65f03c0  ret
0188  b4000067  cbz       x7, +0x194
018c  d10004e7  sub       x7, x7, #0x1
0190  14000002  b         +0x198
0194  14000183  b         +0x7a0
0198  14000001  b         +0x19c
019c  d10203ff  sub       sp, sp, #0x80
01a0  f90003f3  str       x19, [sp]
01a4  f90007f4  str       x20, [sp, #0x8]
01a8  f9000bf5  str       x21, [sp, #0x10]
01ac  f9000ff6  str       x22, [sp, #0x18]
01b0  f90013f8  str       x24, [sp, #0x20]
01b4  f90017fa  str       x26, [sp, #0x28]
01b8  f9001bfd  str       x29, [sp, #0x30]
01bc  f9001ffe  str       x30, [sp, #0x38]
01c0  1000109d  adr       x29, 0x100001410
01c4  910183e7  add       x7, sp, #0x60
01c8  d280000a  mov       x10, #0x0
01cc  f86a780a  ldr       x10, [x0, x10, lsl #3]
01d0  d29fffeb  mov       x11, #0xffff
01d4  d282000c  mov       x12, #0x1000
01d8  9b0c7d6b  mul       x11, x11, x12
01dc  913ffd6b  add       x11, x11, #0xfff
01e0  d374cd6b  lsl       x11, x11, #12
01e4  913ffd6b  add       x11, x11, #0xfff
01e8  d374cd6b  lsl       x11, x11, #12
01ec  913ffd6b  add       x11, x11, #0xfff
01f0  d374cd6b  lsl       x11, x11, #12
01f4  913ffd6b  add       x11, x11, #0xfff
01f8  eb0b015f  cmp       x10, x11
01fc  54000061  b.ne      +0x208
0200  d2800006  mov       x6, #0x0
0204  14000068  b         +0x3a4
0208  d2800046  mov       x6, #0x2
020c  aa0003f3  mov       x19, x0
0210  aa0103f4  mov       x20, x1
0214  aa0203f5  mov       x21, x2
0218  aa0303f6  mov       x22, x3
021c  aa0503f8  mov       x24, x5
0220  aa0703fa  mov       x26, x7
0224  aa0603e7  mov       x7, x6
0228  d63f03a0  blr       x29
022c  aa0003ea  mov       x10, x0
0230  aa1303e0  mov       x0, x19
0234  aa1403e1  mov       x1, x20
0238  aa1503e2  mov       x2, x21
023c  aa1603e3  mov       x3, x22
0240  aa1803e5  mov       x5, x24
0244  aa1a03e7  mov       x7, x26
0248  aa0a03e8  mov       x8, x10
024c  d280000a  mov       x10, #0x0
0250  f82a78e8  str       x8, [x7, x10, lsl #3]
0254  d280000a  mov       x10, #0x0
0258  f86a78ea  ldr       x10, [x7, x10, lsl #3]
025c  d280000b  mov       x11, #0x0
0260  eb0b015f  cmp       x10, x11
0264  54000061  b.ne      +0x270
0268  d2800006  mov       x6, #0x0
026c  1400004e  b         +0x3a4
0270  d280002a  mov       x10, #0x1
0274  8b03004b  add       x11, x2, x3
0278  f82a78eb  str       x11, [x7, x10, lsl #3]
027c  d2800026  mov       x6, #0x1
0280  d280002a  mov       x10, #0x1
0284  f86a78e8  ldr       x8, [x7, x10, lsl #3]
0288  aa0003f3  mov       x19, x0
028c  aa0103f4  mov       x20, x1
0290  aa0203f5  mov       x21, x2
0294  aa0303f6  mov       x22, x3
0298  aa0503f8  mov       x24, x5
029c  aa0703fa  mov       x26, x7
02a0  aa0803e3  mov       x3, x8
02a4  aa1803e4  mov       x4, x24
02a8  aa0603e7  mov       x7, x6
02ac  d63f03a0  blr       x29
02b0  aa0003ea  mov       x10, x0
02b4  aa1303e0  mov       x0, x19
02b8  aa1403e1  mov       x1, x20
02bc  aa1503e2  mov       x2, x21
02c0  aa1603e3  mov       x3, x22
02c4  aa1803e5  mov       x5, x24
02c8  aa1a03e7  mov       x7, x26
02cc  aa0a03e8  mov       x8, x10
02d0  d280004a  mov       x10, #0x2
02d4  f82a78e8  str       x8, [x7, x10, lsl #3]
02d8  d280004a  mov       x10, #0x2
02dc  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02e0  d280000b  mov       x11, #0x0
02e4  eb0b015f  cmp       x10, x11
02e8  54000061  b.ne      +0x2f4
02ec  d2800006  mov       x6, #0x0
02f0  1400002d  b         +0x3a4
02f4  d280006a  mov       x10, #0x3
02f8  d280000b  mov       x11, #0x0
02fc  f86b780b  ldr       x11, [x0, x11, lsl #3]
0300  9100056b  add       x11, x11, #0x1
0304  f82a78eb  str       x11, [x7, x10, lsl #3]
0308  d2800006  mov       x6, #0x0
030c  d2800008  mov       x8, #0x0
0310  aa0003f3  mov       x19, x0
0314  aa0103f4  mov       x20, x1
0318  aa0503f8  mov       x24, x5
031c  aa0703fa  mov       x26, x7
0320  aa0803e4  mov       x4, x8
0324  aa0603e7  mov       x7, x6
0328  d63f03a0  blr       x29
032c  aa0003ea  mov       x10, x0
0330  aa1303e0  mov       x0, x19
0334  aa1403e1  mov       x1, x20
0338  aa1803e5  mov       x5, x24
033c  aa1a03e7  mov       x7, x26
0340  aa0a03e8  mov       x8, x10
0344  d2800006  mov       x6, #0x0
0348  d280004a  mov       x10, #0x2
034c  f86a78e8  ldr       x8, [x7, x10, lsl #3]
0350  d280006a  mov       x10, #0x3
0354  f86a78e9  ldr       x9, [x7, x10, lsl #3]
0358  aa0003f3  mov       x19, x0
035c  aa0103f4  mov       x20, x1
0360  aa0703fa  mov       x26, x7
0364  aa0803e2  mov       x2, x8
0368  aa0503e3  mov       x3, x5
036c  aa0903e4  mov       x4, x9
0370  aa0603e7  mov       x7, x6
0374  d63f03a0  blr       x29
0378  aa0003ea  mov       x10, x0
037c  aa1303e0  mov       x0, x19
0380  aa1403e1  mov       x1, x20
0384  aa1a03e7  mov       x7, x26
0388  aa0a03e8  mov       x8, x10
038c  d280000a  mov       x10, #0x0
0390  d280006b  mov       x11, #0x3
0394  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0398  f82a780b  str       x11, [x0, x10, lsl #3]
039c  d280004a  mov       x10, #0x2
03a0  f86a78e6  ldr       x6, [x7, x10, lsl #3]
03a4  aa0603e0  mov       x0, x6
03a8  f94003f3  ldr       x19, [sp]
03ac  f94007f4  ldr       x20, [sp, #0x8]
03b0  f9400bf5  ldr       x21, [sp, #0x10]
03b4  f9400ff6  ldr       x22, [sp, #0x18]
03b8  f94013f8  ldr       x24, [sp, #0x20]
03bc  f94017fa  ldr       x26, [sp, #0x28]
03c0  f9401bfd  ldr       x29, [sp, #0x30]
03c4  f9401ffe  ldr       x30, [sp, #0x38]
03c8  910203ff  add       sp, sp, #0x80
03cc  d65f03c0  ret
03d0  b4000067  cbz       x7, +0x3dc
03d4  d10004e7  sub       x7, x7, #0x1
03d8  14000002  b         +0x3e0
03dc  140000e8  b         +0x77c
03e0  b4000067  cbz       x7, +0x3ec
03e4  d10004e7  sub       x7, x7, #0x1
03e8  14000002  b         +0x3f0
03ec  14000091  b         +0x630
03f0  14000001  b         +0x3f4
03f4  d2800005  mov       x5, #0x0
03f8  d2800006  mov       x6, #0x0
03fc  d280000b  mov       x11, #0x0
0400  eb0b005f  cmp       x2, x11
0404  9a9f17ea  cset      x10, eq
0408  d280000b  mov       x11, #0x0
040c  eb0b015f  cmp       x10, x11
0410  9a9f17ea  cset      x10, eq
0414  eb01005f  cmp       x2, x1
0418  9a9f27eb  cset      x11, lo
041c  d280000c  mov       x12, #0x0
0420  eb0c017f  cmp       x11, x12
0424  9a9f17eb  cset      x11, eq
0428  d280000c  mov       x12, #0x0
042c  eb0c017f  cmp       x11, x12
0430  9a9f17eb  cset      x11, eq
0434  8b0b014a  add       x10, x10, x11
0438  d280004b  mov       x11, #0x2
043c  eb0b015f  cmp       x10, x11
0440  9a9f17ea  cset      x10, eq
0444  d280000b  mov       x11, #0x0
0448  eb0b015f  cmp       x10, x11
044c  9a9f17ea  cset      x10, eq
0450  d280000b  mov       x11, #0x0
0454  eb0b015f  cmp       x10, x11
0458  9a9f17ea  cset      x10, eq
045c  d280000c  mov       x12, #0x0
0460  eb0c007f  cmp       x3, x12
0464  9a9f17eb  cset      x11, eq
0468  d280000c  mov       x12, #0x0
046c  eb0c017f  cmp       x11, x12
0470  9a9f17eb  cset      x11, eq
0474  8b0b014a  add       x10, x10, x11
0478  d280004b  mov       x11, #0x2
047c  eb0b015f  cmp       x10, x11
0480  9a9f17ea  cset      x10, eq
0484  d280000b  mov       x11, #0x0
0488  eb0b015f  cmp       x10, x11
048c  9a9f17ea  cset      x10, eq
0490  d280000b  mov       x11, #0x0
0494  eb0b015f  cmp       x10, x11
0498  9a9f17ea  cset      x10, eq
049c  d280000c  mov       x12, #0x0
04a0  eb0c009f  cmp       x4, x12
04a4  9a9f17eb  cset      x11, eq
04a8  d280000c  mov       x12, #0x0
04ac  eb0c017f  cmp       x11, x12
04b0  9a9f17eb  cset      x11, eq
04b4  8b0b014a  add       x10, x10, x11
04b8  d280004b  mov       x11, #0x2
04bc  eb0b015f  cmp       x10, x11
04c0  9a9f17ea  cset      x10, eq
04c4  d280000b  mov       x11, #0x0
04c8  eb0b015f  cmp       x10, x11
04cc  54000061  b.ne      +0x4d8
04d0  d2800005  mov       x5, #0x0
04d4  d2800026  mov       x6, #0x1
04d8  d280000b  mov       x11, #0x0
04dc  eb0b00df  cmp       x6, x11
04e0  54000a41  b.ne      +0x628
04e4  cb02002a  sub       x10, x1, x2
04e8  eb03015f  cmp       x10, x3
04ec  9a9f27ea  cset      x10, lo
04f0  d280000b  mov       x11, #0x0
04f4  eb0b015f  cmp       x10, x11
04f8  9a9f17ea  cset      x10, eq
04fc  d280000b  mov       x11, #0x0
0500  f86b780b  ldr       x11, [x0, x11, lsl #3]
0504  eb04017f  cmp       x11, x4
0508  9a9f27eb  cset      x11, lo
050c  d280000c  mov       x12, #0x0
0510  eb0c017f  cmp       x11, x12
0514  9a9f17eb  cset      x11, eq
0518  8b0b014a  add       x10, x10, x11
051c  d280004b  mov       x11, #0x2
0520  eb0b015f  cmp       x10, x11
0524  9a9f17ea  cset      x10, eq
0528  d280000b  mov       x11, #0x0
052c  eb0b015f  cmp       x10, x11
0530  54000061  b.ne      +0x53c
0534  d2800005  mov       x5, #0x0
0538  d2800026  mov       x6, #0x1
053c  d280000b  mov       x11, #0x0
0540  eb0b00df  cmp       x6, x11
0544  54000701  b.ne      +0x624
0548  d280002a  mov       x10, #0x1
054c  eb02015f  cmp       x10, x2
0550  540000e2  b.hs      +0x56c
0554  d100044a  sub       x10, x2, #0x1
0558  f86a780a  ldr       x10, [x0, x10, lsl #3]
055c  eb04015f  cmp       x10, x4
0560  54000061  b.ne      +0x56c
0564  d2800005  mov       x5, #0x0
0568  d2800026  mov       x6, #0x1
056c  d280000b  mov       x11, #0x0
0570  eb0b00df  cmp       x6, x11
0574  54000561  b.ne      +0x620
0578  8b030047  add       x7, x2, x3
057c  eb0100ff  cmp       x7, x1
0580  540000c2  b.hs      +0x598
0584  f867780a  ldr       x10, [x0, x7, lsl #3]
0588  eb04015f  cmp       x10, x4
058c  54000061  b.ne      +0x598
0590  d2800005  mov       x5, #0x0
0594  d2800026  mov       x6, #0x1
0598  d280000b  mov       x11, #0x0
059c  eb0b00df  cmp       x6, x11
05a0  540003e1  b.ne      +0x61c
05a4  aa0203e8  mov       x8, x2
05a8  d280000b  mov       x11, #0x0
05ac  eb0b00df  cmp       x6, x11
05b0  9a9f17ea  cset      x10, eq
05b4  eb07011f  cmp       x8, x7
05b8  9a9f27eb  cset      x11, lo
05bc  8b0b014a  add       x10, x10, x11
05c0  d280004b  mov       x11, #0x2
05c4  eb0b015f  cmp       x10, x11
05c8  540001c1  b.ne      +0x600
05cc  f868780a  ldr       x10, [x0, x8, lsl #3]
05d0  eb04015f  cmp       x10, x4
05d4  9a9f17ea  cset      x10, eq
05d8  d280000b  mov       x11, #0x0
05dc  eb0b015f  cmp       x10, x11
05e0  54000061  b.ne      +0x5ec
05e4  d2800005  mov       x5, #0x0
05e8  d2800026  mov       x6, #0x1
05ec  d280000b  mov       x11, #0x0
05f0  eb0b00df  cmp       x6, x11
05f4  54000041  b.ne      +0x5fc
05f8  91000508  add       x8, x8, #0x1
05fc  17ffffeb  b         +0x5a8
0600  d280000b  mov       x11, #0x0
0604  eb0b00df  cmp       x6, x11
0608  54000081  b.ne      +0x618
060c  d2800025  mov       x5, #0x1
0610  d2800026  mov       x6, #0x1
0614  14000001  b         +0x618
0618  14000001  b         +0x61c
061c  14000001  b         +0x620
0620  14000001  b         +0x624
0624  14000001  b         +0x628
0628  aa0503e0  mov       x0, x5
062c  d65f03c0  ret
0630  d10183ff  sub       sp, sp, #0x60
0634  f90003fd  str       x29, [sp]
0638  f90007fe  str       x30, [sp, #0x8]
063c  10000a1d  adr       x29, 0x1000017bc
0640  d280000b  mov       x11, #0x0
0644  eb0b009f  cmp       x4, x11
0648  9a9f17ea  cset      x10, eq
064c  d280000b  mov       x11, #0x0
0650  eb0b015f  cmp       x10, x11
0654  9a9f17ea  cset      x10, eq
0658  eb01009f  cmp       x4, x1
065c  9a9f27eb  cset      x11, lo
0660  d280000c  mov       x12, #0x0
0664  eb0c017f  cmp       x11, x12
0668  9a9f17eb  cset      x11, eq
066c  d280000c  mov       x12, #0x0
0670  eb0c017f  cmp       x11, x12
0674  9a9f17eb  cset      x11, eq
0678  8b0b014a  add       x10, x10, x11
067c  d280004b  mov       x11, #0x2
0680  eb0b015f  cmp       x10, x11
0684  9a9f17ea  cset      x10, eq
0688  d280000b  mov       x11, #0x0
068c  eb0b015f  cmp       x10, x11
0690  54000061  b.ne      +0x69c
0694  d2800005  mov       x5, #0x0
0698  14000034  b         +0x768
069c  d2800026  mov       x6, #0x1
06a0  d2800027  mov       x7, #0x1
06a4  eb0100df  cmp       x6, x1
06a8  9a9f27ea  cset      x10, lo
06ac  cb0700cb  sub       x11, x6, x7
06b0  eb04017f  cmp       x11, x4
06b4  9a9f27eb  cset      x11, lo
06b8  8b0b014a  add       x10, x10, x11
06bc  d280004b  mov       x11, #0x2
06c0  eb0b015f  cmp       x10, x11
06c4  54000461  b.ne      +0x750
06c8  f866780a  ldr       x10, [x0, x6, lsl #3]
06cc  d280000b  mov       x11, #0x0
06d0  eb0b015f  cmp       x10, x11
06d4  9a9f17ea  cset      x10, eq
06d8  d280000b  mov       x11, #0x0
06dc  eb0b015f  cmp       x10, x11
06e0  9a9f17ea  cset      x10, eq
06e4  eb0200df  cmp       x6, x2
06e8  9a9f27eb  cset      x11, lo
06ec  d280000c  mov       x12, #0x0
06f0  eb0c017f  cmp       x11, x12
06f4  9a9f17eb  cset      x11, eq
06f8  eb0300df  cmp       x6, x3
06fc  9a9f27ec  cset      x12, lo
0700  d280000d  mov       x13, #0x0
0704  eb0d019f  cmp       x12, x13
0708  9a9f17ec  cset      x12, eq
070c  d280000d  mov       x13, #0x0
0710  eb0d019f  cmp       x12, x13
0714  9a9f17ec  cset      x12, eq
0718  8b0c016b  add       x11, x11, x12
071c  d280004c  mov       x12, #0x2
0720  eb0c017f  cmp       x11, x12
0724  9a9f17eb  cset      x11, eq
0728  d280000c  mov       x12, #0x0
072c  eb0c017f  cmp       x11, x12
0730  9a9f17eb  cset      x11, eq
0734  8b0b014a  add       x10, x10, x11
0738  d280004b  mov       x11, #0x2
073c  eb0b015f  cmp       x10, x11
0740  54000041  b.ne      +0x748
0744  910004c7  add       x7, x6, #0x1
0748  910004c6  add       x6, x6, #0x1
074c  17ffffd6  b         +0x6a4
0750  cb0700ca  sub       x10, x6, x7
0754  eb04015f  cmp       x10, x4
0758  54000061  b.ne      +0x764
075c  aa0703e5  mov       x5, x7
0760  14000002  b         +0x768
0764  d2800005  mov       x5, #0x0
0768  aa0503e0  mov       x0, x5
076c  f94003fd  ldr       x29, [sp]
0770  f94007fe  ldr       x30, [sp, #0x8]
0774  910183ff  add       sp, sp, #0x60
0778  d65f03c0  ret
077c  d2800006  mov       x6, #0x0
0780  14000004  b         +0x790
0784  8b06004a  add       x10, x2, x6
0788  f82a7804  str       x4, [x0, x10, lsl #3]
078c  910004c6  add       x6, x6, #0x1
0790  eb0300df  cmp       x6, x3
0794  54ffff83  b.lo      +0x784
0798  aa0303e0  mov       x0, x3
079c  d65f03c0  ret
07a0  eb03005f  cmp       x2, x3
07a4  54000282  b.hs      +0x7f4
07a8  aa0403e7  mov       x7, x4
07ac  d280000a  mov       x10, #0x0
07b0  eb07015f  cmp       x10, x7
07b4  54000422  b.hs      +0x838
07b8  d280010c  mov       x12, #0x8
07bc  eb0c00ff  cmp       x7, x12
07c0  540000e3  b.lo      +0x7dc
07c4  d10020e7  sub       x7, x7, #0x8
07c8  8b07006a  add       x10, x3, x7
07cc  8b07004b  add       x11, x2, x7
07d0  f86b680b  ldr       x11, [x0, x11]
07d4  f82a680b  str       x11, [x0, x10]
07d8  17fffff5  b         +0x7ac
07dc  d10004e7  sub       x7, x7, #0x1
07e0  8b07006a  add       x10, x3, x7
07e4  8b07004b  add       x11, x2, x7
07e8  386b680b  ldrb      w11, [x0, x11]
07ec  382a680b  strb      w11, [x0, x10]
07f0  17ffffef  b         +0x7ac
07f4  d2800008  mov       x8, #0x0
07f8  eb04011f  cmp       x8, x4
07fc  540001e2  b.hs      +0x838
0800  8b08006a  add       x10, x3, x8
0804  8b08004b  add       x11, x2, x8
0808  d280010c  mov       x12, #0x8
080c  cb08008d  sub       x13, x4, x8
0810  eb0c01bf  cmp       x13, x12
0814  540000a3  b.lo      +0x828
0818  f86b680b  ldr       x11, [x0, x11]
081c  f82a680b  str       x11, [x0, x10]
0820  91002108  add       x8, x8, #0x8
0824  17fffff5  b         +0x7f8
0828  386b680b  ldrb      w11, [x0, x11]
082c  382a680b  strb      w11, [x0, x10]
0830  91000508  add       x8, x8, #0x1
0834  17fffff1  b         +0x7f8
0838  aa0403e0  mov       x0, x4
083c  d65f03c0  ret
