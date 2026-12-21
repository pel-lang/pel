bench_floor:
0000  d65f03c0  ret

propagate_consume:
0000  d10243ff  sub       sp, sp, #0x90
0004  f90003fa  str       x26, [sp]
0008  f90007fd  str       x29, [sp, #0x8]
000c  f9000bfe  str       x30, [sp, #0x10]
0010  100005bd  adr       x29, 0x1000017e4
0014  910183e7  add       x7, sp, #0x60
0018  d280000a  mov       x10, #0x0
001c  f82a78e1  str       x1, [x7, x10, lsl #3]
0020  d280002a  mov       x10, #0x1
0024  f82a78e2  str       x2, [x7, x10, lsl #3]
0028  910080e9  add       x9, x7, #0x20
002c  d280000a  mov       x10, #0x0
0030  f82a792a  str       x10, [x9, x10, lsl #3]
0034  910080e9  add       x9, x7, #0x20
0038  d280002b  mov       x11, #0x1
003c  f82b792a  str       x10, [x9, x11, lsl #3]
0040  d280002a  mov       x10, #0x1
0044  f86a78e8  ldr       x8, [x7, x10, lsl #3]
0048  910080e6  add       x6, x7, #0x20
004c  d2800049  mov       x9, #0x2
0050  aa0703fa  mov       x26, x7
0054  aa0803e2  mov       x2, x8
0058  aa0903e7  mov       x7, x9
005c  d63f03a0  blr       x29
0060  aa1a03e7  mov       x7, x26
0064  aa0003e8  mov       x8, x0
0068  d280004a  mov       x10, #0x2
006c  f82a78e8  str       x8, [x7, x10, lsl #3]
0070  d280002b  mov       x11, #0x1
0074  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0078  f82b78ea  str       x10, [x7, x11, lsl #3]
007c  910080e9  add       x9, x7, #0x20
0080  d280000a  mov       x10, #0x0
0084  f86a792a  ldr       x10, [x9, x10, lsl #3]
0088  d280000b  mov       x11, #0x0
008c  eb0b015f  cmp       x10, x11
0090  54000081  b.ne      +0xa0
0094  d280002a  mov       x10, #0x1
0098  f86a78e6  ldr       x6, [x7, x10, lsl #3]
009c  14000004  b         +0xac
00a0  910080e9  add       x9, x7, #0x20
00a4  d280002a  mov       x10, #0x1
00a8  f86a7926  ldr       x6, [x9, x10, lsl #3]
00ac  aa0603e0  mov       x0, x6
00b0  f94003fa  ldr       x26, [sp]
00b4  f94007fd  ldr       x29, [sp, #0x8]
00b8  f9400bfe  ldr       x30, [sp, #0x10]
00bc  910243ff  add       sp, sp, #0x90
00c0  d65f03c0  ret
00c4  14000001  b         +0xc8
00c8  14000001  b         +0xcc
00cc  d102c3ff  sub       sp, sp, #0xb0
00d0  f90003f6  str       x22, [sp]
00d4  f90007f9  str       x25, [sp, #0x8]
00d8  f9000bfc  str       x28, [sp, #0x10]
00dc  f9000ffd  str       x29, [sp, #0x18]
00e0  f90013fe  str       x30, [sp, #0x20]
00e4  10000a3d  adr       x29, 0x100001948
00e8  910183e9  add       x9, sp, #0x60
00ec  d280000a  mov       x10, #0x0
00f0  f82a7922  str       x2, [x9, x10, lsl #3]
00f4  d280002b  mov       x11, #0x1
00f8  f82b7925  str       x5, [x9, x11, lsl #3]
00fc  d280004b  mov       x11, #0x2
0100  f82b7921  str       x1, [x9, x11, lsl #3]
0104  d280006b  mov       x11, #0x3
0108  f86a792a  ldr       x10, [x9, x10, lsl #3]
010c  f82b792a  str       x10, [x9, x11, lsl #3]
0110  d280002b  mov       x11, #0x1
0114  eb0b009f  cmp       x4, x11
0118  54000523  b.lo      +0x1bc
011c  d280006a  mov       x10, #0x3
0120  f86a792d  ldr       x13, [x9, x10, lsl #3]
0124  d280002a  mov       x10, #0x1
0128  f86a792e  ldr       x14, [x9, x10, lsl #3]
012c  d280000a  mov       x10, #0x0
0130  386a686f  ldrb      w15, [x3, x10]
0134  aa0303f6  mov       x22, x3
0138  aa0603f9  mov       x25, x6
013c  aa0903fc  mov       x28, x9
0140  aa0d03e2  mov       x2, x13
0144  aa0e03e3  mov       x3, x14
0148  aa0f03e4  mov       x4, x15
014c  aa1903e5  mov       x5, x25
0150  aa0703e6  mov       x6, x7
0154  d63f03a0  blr       x29
0158  aa1603e3  mov       x3, x22
015c  aa1903e6  mov       x6, x25
0160  aa1c03e9  mov       x9, x28
0164  aa0003e2  mov       x2, x0
0168  d280008a  mov       x10, #0x4
016c  f82a7922  str       x2, [x9, x10, lsl #3]
0170  d280006b  mov       x11, #0x3
0174  f86a792a  ldr       x10, [x9, x10, lsl #3]
0178  f82b792a  str       x10, [x9, x11, lsl #3]
017c  d280000a  mov       x10, #0x0
0180  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0184  d280000b  mov       x11, #0x0
0188  eb0b015f  cmp       x10, x11
018c  54000080  b.eq      +0x19c
0190  d280006a  mov       x10, #0x3
0194  f86a7928  ldr       x8, [x9, x10, lsl #3]
0198  14000008  b         +0x1b8
019c  d280000a  mov       x10, #0x0
01a0  382a686a  strb      w10, [x3, x10]
01a4  f82a78ca  str       x10, [x6, x10, lsl #3]
01a8  d280002b  mov       x11, #0x1
01ac  f82b78ca  str       x10, [x6, x11, lsl #3]
01b0  d280006a  mov       x10, #0x3
01b4  f86a7928  ldr       x8, [x9, x10, lsl #3]
01b8  14000014  b         +0x208
01bc  d28000aa  mov       x10, #0x5
01c0  d29fffeb  mov       x11, #0xffff
01c4  d282000c  mov       x12, #0x1000
01c8  9b0c7d6b  mul       x11, x11, x12
01cc  913ffd6b  add       x11, x11, #0xfff
01d0  d374cd6b  lsl       x11, x11, #12
01d4  913ffd6b  add       x11, x11, #0xfff
01d8  d374cd6b  lsl       x11, x11, #12
01dc  913ffd6b  add       x11, x11, #0xfff
01e0  d374cd6b  lsl       x11, x11, #12
01e4  913ffd6b  add       x11, x11, #0xfff
01e8  f82a792b  str       x11, [x9, x10, lsl #3]
01ec  d280000b  mov       x11, #0x0
01f0  d280002c  mov       x12, #0x1
01f4  f82b78cc  str       x12, [x6, x11, lsl #3]
01f8  f86a792b  ldr       x11, [x9, x10, lsl #3]
01fc  f82c78cb  str       x11, [x6, x12, lsl #3]
0200  d280006a  mov       x10, #0x3
0204  f86a7928  ldr       x8, [x9, x10, lsl #3]
0208  aa0803e0  mov       x0, x8
020c  f94003f6  ldr       x22, [sp]
0210  f94007f9  ldr       x25, [sp, #0x8]
0214  f9400bfc  ldr       x28, [sp, #0x10]
0218  f9400ffd  ldr       x29, [sp, #0x18]
021c  f94013fe  ldr       x30, [sp, #0x20]
0220  9102c3ff  add       sp, sp, #0xb0
0224  d65f03c0  ret
0228  14000001  b         +0x22c
022c  14000001  b         +0x230
0230  aa0103e8  mov       x8, x1
0234  aa0203e9  mov       x9, x2
0238  eb09007f  cmp       x3, x9
023c  540000e3  b.lo      +0x258
0240  d280000a  mov       x10, #0x0
0244  d280002b  mov       x11, #0x1
0248  f82a78ab  str       x11, [x5, x10, lsl #3]
024c  f82b78a3  str       x3, [x5, x11, lsl #3]
0250  aa0903e7  mov       x7, x9
0254  14000007  b         +0x270
0258  38236804  strb      w4, [x0, x3]
025c  d280000a  mov       x10, #0x0
0260  f82a78aa  str       x10, [x5, x10, lsl #3]
0264  d280002b  mov       x11, #0x1
0268  f82b78aa  str       x10, [x5, x11, lsl #3]
026c  aa0903e7  mov       x7, x9
0270  aa0703e0  mov       x0, x7
0274  d65f03c0  ret

propagate_pair64:
0000  d10243ff  sub       sp, sp, #0x90
0004  f90003fa  str       x26, [sp]
0008  f90007fd  str       x29, [sp, #0x8]
000c  f9000bfe  str       x30, [sp, #0x10]
0010  100005bd  adr       x29, 0x100001a64
0014  910183e7  add       x7, sp, #0x60
0018  d280000a  mov       x10, #0x0
001c  f82a78e1  str       x1, [x7, x10, lsl #3]
0020  d280002a  mov       x10, #0x1
0024  f82a78e2  str       x2, [x7, x10, lsl #3]
0028  910080e9  add       x9, x7, #0x20
002c  d280000a  mov       x10, #0x0
0030  f82a792a  str       x10, [x9, x10, lsl #3]
0034  910080e9  add       x9, x7, #0x20
0038  d280002b  mov       x11, #0x1
003c  f82b792a  str       x10, [x9, x11, lsl #3]
0040  d280002a  mov       x10, #0x1
0044  f86a78e8  ldr       x8, [x7, x10, lsl #3]
0048  910080e6  add       x6, x7, #0x20
004c  d2800049  mov       x9, #0x2
0050  aa0703fa  mov       x26, x7
0054  aa0803e2  mov       x2, x8
0058  aa0903e7  mov       x7, x9
005c  d63f03a0  blr       x29
0060  aa1a03e7  mov       x7, x26
0064  aa0003e8  mov       x8, x0
0068  d280004a  mov       x10, #0x2
006c  f82a78e8  str       x8, [x7, x10, lsl #3]
0070  d280002b  mov       x11, #0x1
0074  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0078  f82b78ea  str       x10, [x7, x11, lsl #3]
007c  910080e9  add       x9, x7, #0x20
0080  d280000a  mov       x10, #0x0
0084  f86a792a  ldr       x10, [x9, x10, lsl #3]
0088  d280000b  mov       x11, #0x0
008c  eb0b015f  cmp       x10, x11
0090  54000081  b.ne      +0xa0
0094  d280002a  mov       x10, #0x1
0098  f86a78e6  ldr       x6, [x7, x10, lsl #3]
009c  14000004  b         +0xac
00a0  910080e9  add       x9, x7, #0x20
00a4  d280002a  mov       x10, #0x1
00a8  f86a7926  ldr       x6, [x9, x10, lsl #3]
00ac  aa0603e0  mov       x0, x6
00b0  f94003fa  ldr       x26, [sp]
00b4  f94007fd  ldr       x29, [sp, #0x8]
00b8  f9400bfe  ldr       x30, [sp, #0x10]
00bc  910243ff  add       sp, sp, #0x90
00c0  d65f03c0  ret
00c4  14000001  b         +0xc8
00c8  14000001  b         +0xcc
00cc  d10283ff  sub       sp, sp, #0xa0
00d0  f90003f3  str       x19, [sp]
00d4  f90007f4  str       x20, [sp, #0x8]
00d8  f9000bf9  str       x25, [sp, #0x10]
00dc  f9000ffa  str       x26, [sp, #0x18]
00e0  f90013fc  str       x28, [sp, #0x20]
00e4  f90017fd  str       x29, [sp, #0x28]
00e8  f9001bfe  str       x30, [sp, #0x30]
00ec  10000c3d  adr       x29, 0x100001c10
00f0  910183e9  add       x9, sp, #0x60
00f4  d280000a  mov       x10, #0x0
00f8  f82a7922  str       x2, [x9, x10, lsl #3]
00fc  d280002b  mov       x11, #0x1
0100  f82b7923  str       x3, [x9, x11, lsl #3]
0104  d280004b  mov       x11, #0x2
0108  f82b7924  str       x4, [x9, x11, lsl #3]
010c  d280006b  mov       x11, #0x3
0110  f82b7925  str       x5, [x9, x11, lsl #3]
0114  d280008b  mov       x11, #0x4
0118  f82b7921  str       x1, [x9, x11, lsl #3]
011c  d28000ab  mov       x11, #0x5
0120  f86a792a  ldr       x10, [x9, x10, lsl #3]
0124  f82b792a  str       x10, [x9, x11, lsl #3]
0128  d28000aa  mov       x10, #0x5
012c  f86a792c  ldr       x12, [x9, x10, lsl #3]
0130  d280002a  mov       x10, #0x1
0134  f86a792d  ldr       x13, [x9, x10, lsl #3]
0138  d280000e  mov       x14, #0x0
013c  aa0003f3  mov       x19, x0
0140  aa0103f4  mov       x20, x1
0144  aa0603f9  mov       x25, x6
0148  aa0703fa  mov       x26, x7
014c  aa0903fc  mov       x28, x9
0150  aa0c03e2  mov       x2, x12
0154  aa0d03e3  mov       x3, x13
0158  aa0e03e4  mov       x4, x14
015c  aa1903e5  mov       x5, x25
0160  aa1a03e6  mov       x6, x26
0164  d63f03a0  blr       x29
0168  aa0003ea  mov       x10, x0
016c  aa1303e0  mov       x0, x19
0170  aa1403e1  mov       x1, x20
0174  aa1903e6  mov       x6, x25
0178  aa1a03e7  mov       x7, x26
017c  aa1c03e9  mov       x9, x28
0180  aa0a03e2  mov       x2, x10
0184  d28000ca  mov       x10, #0x6
0188  f82a7922  str       x2, [x9, x10, lsl #3]
018c  d28000ab  mov       x11, #0x5
0190  f86a792a  ldr       x10, [x9, x10, lsl #3]
0194  f82b792a  str       x10, [x9, x11, lsl #3]
0198  d280000a  mov       x10, #0x0
019c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01a0  d280000b  mov       x11, #0x0
01a4  eb0b015f  cmp       x10, x11
01a8  54000080  b.eq      +0x1b8
01ac  d28000aa  mov       x10, #0x5
01b0  f86a7928  ldr       x8, [x9, x10, lsl #3]
01b4  14000025  b         +0x248
01b8  d28000aa  mov       x10, #0x5
01bc  f86a792c  ldr       x12, [x9, x10, lsl #3]
01c0  d280004a  mov       x10, #0x2
01c4  f86a792d  ldr       x13, [x9, x10, lsl #3]
01c8  d280006a  mov       x10, #0x3
01cc  f86a792e  ldr       x14, [x9, x10, lsl #3]
01d0  aa0603f9  mov       x25, x6
01d4  aa0903fc  mov       x28, x9
01d8  aa0c03e2  mov       x2, x12
01dc  aa0d03e3  mov       x3, x13
01e0  aa0e03e4  mov       x4, x14
01e4  aa1903e5  mov       x5, x25
01e8  aa0703e6  mov       x6, x7
01ec  d63f03a0  blr       x29
01f0  aa1903e6  mov       x6, x25
01f4  aa1c03e9  mov       x9, x28
01f8  aa0003e2  mov       x2, x0
01fc  d28000ea  mov       x10, #0x7
0200  f82a7922  str       x2, [x9, x10, lsl #3]
0204  d28000ab  mov       x11, #0x5
0208  f86a792a  ldr       x10, [x9, x10, lsl #3]
020c  f82b792a  str       x10, [x9, x11, lsl #3]
0210  d280000a  mov       x10, #0x0
0214  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0218  d280000b  mov       x11, #0x0
021c  eb0b015f  cmp       x10, x11
0220  54000080  b.eq      +0x230
0224  d28000aa  mov       x10, #0x5
0228  f86a7928  ldr       x8, [x9, x10, lsl #3]
022c  14000007  b         +0x248
0230  d280000a  mov       x10, #0x0
0234  f82a78ca  str       x10, [x6, x10, lsl #3]
0238  d280002b  mov       x11, #0x1
023c  f82b78ca  str       x10, [x6, x11, lsl #3]
0240  d28000aa  mov       x10, #0x5
0244  f86a7928  ldr       x8, [x9, x10, lsl #3]
0248  aa0803e0  mov       x0, x8
024c  f94003f3  ldr       x19, [sp]
0250  f94007f4  ldr       x20, [sp, #0x8]
0254  f9400bf9  ldr       x25, [sp, #0x10]
0258  f9400ffa  ldr       x26, [sp, #0x18]
025c  f94013fc  ldr       x28, [sp, #0x20]
0260  f94017fd  ldr       x29, [sp, #0x28]
0264  f9401bfe  ldr       x30, [sp, #0x30]
0268  910283ff  add       sp, sp, #0xa0
026c  d65f03c0  ret
0270  14000001  b         +0x274
0274  14000001  b         +0x278
0278  aa0103e8  mov       x8, x1
027c  aa0203e9  mov       x9, x2
0280  eb08013f  cmp       x9, x8
0284  54000142  b.hs      +0x2ac
0288  91000529  add       x9, x9, #0x1
028c  d100052a  sub       x10, x9, #0x1
0290  f82a7803  str       x3, [x0, x10, lsl #3]
0294  d280000a  mov       x10, #0x0
0298  f82a78aa  str       x10, [x5, x10, lsl #3]
029c  d280002b  mov       x11, #0x1
02a0  f82b78aa  str       x10, [x5, x11, lsl #3]
02a4  aa0903e7  mov       x7, x9
02a8  14000006  b         +0x2c0
02ac  d280000a  mov       x10, #0x0
02b0  d280002b  mov       x11, #0x1
02b4  f82a78ab  str       x11, [x5, x10, lsl #3]
02b8  f82b78a4  str       x4, [x5, x11, lsl #3]
02bc  aa0903e7  mov       x7, x9
02c0  aa0703e0  mov       x0, x7
02c4  d65f03c0  ret

propagate_pair8:
0000  d102c3ff  sub       sp, sp, #0xb0
0004  f90003f5  str       x21, [sp]
0008  f90007f6  str       x22, [sp, #0x8]
000c  f9000bfa  str       x26, [sp, #0x10]
0010  f9000ffd  str       x29, [sp, #0x18]
0014  f90013fe  str       x30, [sp, #0x20]
0018  100008bd  adr       x29, 0x100001d9c
001c  910183e7  add       x7, sp, #0x60
0020  d280000a  mov       x10, #0x0
0024  f82a78e2  str       x2, [x7, x10, lsl #3]
0028  d280002b  mov       x11, #0x1
002c  f82b78e3  str       x3, [x7, x11, lsl #3]
0030  d280004b  mov       x11, #0x2
0034  f82b78e4  str       x4, [x7, x11, lsl #3]
0038  d280006b  mov       x11, #0x3
003c  f82b78e5  str       x5, [x7, x11, lsl #3]
0040  d280008b  mov       x11, #0x4
0044  f82b78e1  str       x1, [x7, x11, lsl #3]
0048  d28000ab  mov       x11, #0x5
004c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0050  f82b78ea  str       x10, [x7, x11, lsl #3]
0054  910100e9  add       x9, x7, #0x40
0058  d280000a  mov       x10, #0x0
005c  f82a792a  str       x10, [x9, x10, lsl #3]
0060  910100e9  add       x9, x7, #0x40
0064  d280002b  mov       x11, #0x1
0068  f82b792a  str       x10, [x9, x11, lsl #3]
006c  d28000aa  mov       x10, #0x5
0070  f86a78ed  ldr       x13, [x7, x10, lsl #3]
0074  d280002a  mov       x10, #0x1
0078  f86a78ea  ldr       x10, [x7, x10, lsl #3]
007c  d3401d4e  ubfx      x14, x10, #0, #8
0080  d280004a  mov       x10, #0x2
0084  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0088  d3401d4f  ubfx      x15, x10, #0, #8
008c  d280006a  mov       x10, #0x3
0090  f86a78e2  ldr       x2, [x7, x10, lsl #3]
0094  910100e6  add       x6, x7, #0x40
0098  d2800043  mov       x3, #0x2
009c  aa0203f5  mov       x21, x2
00a0  aa0303f6  mov       x22, x3
00a4  aa0703fa  mov       x26, x7
00a8  aa0d03e2  mov       x2, x13
00ac  aa0e03e3  mov       x3, x14
00b0  aa0f03e4  mov       x4, x15
00b4  aa1503e5  mov       x5, x21
00b8  aa1603e7  mov       x7, x22
00bc  d63f03a0  blr       x29
00c0  aa1a03e7  mov       x7, x26
00c4  aa0003e2  mov       x2, x0
00c8  d28000ca  mov       x10, #0x6
00cc  f82a78e2  str       x2, [x7, x10, lsl #3]
00d0  d28000ab  mov       x11, #0x5
00d4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00d8  f82b78ea  str       x10, [x7, x11, lsl #3]
00dc  910100e9  add       x9, x7, #0x40
00e0  d280000a  mov       x10, #0x0
00e4  f86a792a  ldr       x10, [x9, x10, lsl #3]
00e8  d280000b  mov       x11, #0x0
00ec  eb0b015f  cmp       x10, x11
00f0  54000081  b.ne      +0x100
00f4  d28000aa  mov       x10, #0x5
00f8  f86a78e6  ldr       x6, [x7, x10, lsl #3]
00fc  14000004  b         +0x10c
0100  910100e9  add       x9, x7, #0x40
0104  d280002a  mov       x10, #0x1
0108  f86a7926  ldr       x6, [x9, x10, lsl #3]
010c  aa0603e0  mov       x0, x6
0110  f94003f5  ldr       x21, [sp]
0114  f94007f6  ldr       x22, [sp, #0x8]
0118  f9400bfa  ldr       x26, [sp, #0x10]
011c  f9400ffd  ldr       x29, [sp, #0x18]
0120  f94013fe  ldr       x30, [sp, #0x20]
0124  9102c3ff  add       sp, sp, #0xb0
0128  d65f03c0  ret
012c  14000001  b         +0x130
0130  14000001  b         +0x134
0134  d10283ff  sub       sp, sp, #0xa0
0138  f90003f3  str       x19, [sp]
013c  f90007f4  str       x20, [sp, #0x8]
0140  f9000bf9  str       x25, [sp, #0x10]
0144  f9000ffa  str       x26, [sp, #0x18]
0148  f90013fc  str       x28, [sp, #0x20]
014c  f90017fd  str       x29, [sp, #0x28]
0150  f9001bfe  str       x30, [sp, #0x30]
0154  10000c3d  adr       x29, 0x100001f48
0158  910183e9  add       x9, sp, #0x60
015c  d280000a  mov       x10, #0x0
0160  f82a7922  str       x2, [x9, x10, lsl #3]
0164  d280002b  mov       x11, #0x1
0168  f82b7923  str       x3, [x9, x11, lsl #3]
016c  d280004b  mov       x11, #0x2
0170  f82b7924  str       x4, [x9, x11, lsl #3]
0174  d280006b  mov       x11, #0x3
0178  f82b7925  str       x5, [x9, x11, lsl #3]
017c  d280008b  mov       x11, #0x4
0180  f82b7921  str       x1, [x9, x11, lsl #3]
0184  d28000ab  mov       x11, #0x5
0188  f86a792a  ldr       x10, [x9, x10, lsl #3]
018c  f82b792a  str       x10, [x9, x11, lsl #3]
0190  d28000aa  mov       x10, #0x5
0194  f86a792d  ldr       x13, [x9, x10, lsl #3]
0198  d280002a  mov       x10, #0x1
019c  f86a792e  ldr       x14, [x9, x10, lsl #3]
01a0  d280000f  mov       x15, #0x0
01a4  aa0003f3  mov       x19, x0
01a8  aa0103f4  mov       x20, x1
01ac  aa0603f9  mov       x25, x6
01b0  aa0703fa  mov       x26, x7
01b4  aa0903fc  mov       x28, x9
01b8  aa0d03e2  mov       x2, x13
01bc  aa0e03e3  mov       x3, x14
01c0  aa0f03e4  mov       x4, x15
01c4  aa1903e5  mov       x5, x25
01c8  aa1a03e6  mov       x6, x26
01cc  d63f03a0  blr       x29
01d0  aa0003ea  mov       x10, x0
01d4  aa1303e0  mov       x0, x19
01d8  aa1403e1  mov       x1, x20
01dc  aa1903e6  mov       x6, x25
01e0  aa1a03e7  mov       x7, x26
01e4  aa1c03e9  mov       x9, x28
01e8  aa0a03e2  mov       x2, x10
01ec  d28000ca  mov       x10, #0x6
01f0  f82a7922  str       x2, [x9, x10, lsl #3]
01f4  d28000ab  mov       x11, #0x5
01f8  f86a792a  ldr       x10, [x9, x10, lsl #3]
01fc  f82b792a  str       x10, [x9, x11, lsl #3]
0200  d280000a  mov       x10, #0x0
0204  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0208  d280000b  mov       x11, #0x0
020c  eb0b015f  cmp       x10, x11
0210  54000080  b.eq      +0x220
0214  d28000aa  mov       x10, #0x5
0218  f86a7928  ldr       x8, [x9, x10, lsl #3]
021c  14000025  b         +0x2b0
0220  d28000aa  mov       x10, #0x5
0224  f86a792d  ldr       x13, [x9, x10, lsl #3]
0228  d280004a  mov       x10, #0x2
022c  f86a792e  ldr       x14, [x9, x10, lsl #3]
0230  d280006a  mov       x10, #0x3
0234  f86a792f  ldr       x15, [x9, x10, lsl #3]
0238  aa0603f9  mov       x25, x6
023c  aa0903fc  mov       x28, x9
0240  aa0d03e2  mov       x2, x13
0244  aa0e03e3  mov       x3, x14
0248  aa0f03e4  mov       x4, x15
024c  aa1903e5  mov       x5, x25
0250  aa0703e6  mov       x6, x7
0254  d63f03a0  blr       x29
0258  aa1903e6  mov       x6, x25
025c  aa1c03e9  mov       x9, x28
0260  aa0003e2  mov       x2, x0
0264  d28000ea  mov       x10, #0x7
0268  f82a7922  str       x2, [x9, x10, lsl #3]
026c  d28000ab  mov       x11, #0x5
0270  f86a792a  ldr       x10, [x9, x10, lsl #3]
0274  f82b792a  str       x10, [x9, x11, lsl #3]
0278  d280000a  mov       x10, #0x0
027c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0280  d280000b  mov       x11, #0x0
0284  eb0b015f  cmp       x10, x11
0288  54000080  b.eq      +0x298
028c  d28000aa  mov       x10, #0x5
0290  f86a7928  ldr       x8, [x9, x10, lsl #3]
0294  14000007  b         +0x2b0
0298  d280000a  mov       x10, #0x0
029c  f82a78ca  str       x10, [x6, x10, lsl #3]
02a0  d280002b  mov       x11, #0x1
02a4  f82b78ca  str       x10, [x6, x11, lsl #3]
02a8  d28000aa  mov       x10, #0x5
02ac  f86a7928  ldr       x8, [x9, x10, lsl #3]
02b0  aa0803e0  mov       x0, x8
02b4  f94003f3  ldr       x19, [sp]
02b8  f94007f4  ldr       x20, [sp, #0x8]
02bc  f9400bf9  ldr       x25, [sp, #0x10]
02c0  f9400ffa  ldr       x26, [sp, #0x18]
02c4  f94013fc  ldr       x28, [sp, #0x20]
02c8  f94017fd  ldr       x29, [sp, #0x28]
02cc  f9401bfe  ldr       x30, [sp, #0x30]
02d0  910283ff  add       sp, sp, #0xa0
02d4  d65f03c0  ret
02d8  14000001  b         +0x2dc
02dc  14000001  b         +0x2e0
02e0  aa0103e8  mov       x8, x1
02e4  aa0203e9  mov       x9, x2
02e8  eb08013f  cmp       x9, x8
02ec  54000142  b.hs      +0x314
02f0  91000529  add       x9, x9, #0x1
02f4  d100052a  sub       x10, x9, #0x1
02f8  382a6803  strb      w3, [x0, x10]
02fc  d280000a  mov       x10, #0x0
0300  f82a78aa  str       x10, [x5, x10, lsl #3]
0304  d280002b  mov       x11, #0x1
0308  f82b78aa  str       x10, [x5, x11, lsl #3]
030c  aa0903e7  mov       x7, x9
0310  14000006  b         +0x328
0314  d280000a  mov       x10, #0x0
0318  d280002b  mov       x11, #0x1
031c  f82a78ab  str       x11, [x5, x10, lsl #3]
0320  f82b78a4  str       x4, [x5, x11, lsl #3]
0324  aa0903e7  mov       x7, x9
0328  aa0703e0  mov       x0, x7
032c  d65f03c0  ret
