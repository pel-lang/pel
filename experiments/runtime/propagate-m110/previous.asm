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
00cc  d10383ff  sub       sp, sp, #0xe0
00d0  f90003f3  str       x19, [sp]
00d4  f90007f4  str       x20, [sp, #0x8]
00d8  f9000bf9  str       x25, [sp, #0x10]
00dc  f9000ffc  str       x28, [sp, #0x18]
00e0  f90013fd  str       x29, [sp, #0x20]
00e4  f90017fe  str       x30, [sp, #0x28]
00e8  1000111d  adr       x29, 0x100001ca8
00ec  910183e9  add       x9, sp, #0x60
00f0  d280000a  mov       x10, #0x0
00f4  f82a7922  str       x2, [x9, x10, lsl #3]
00f8  d280002b  mov       x11, #0x1
00fc  f82b7923  str       x3, [x9, x11, lsl #3]
0100  d280004b  mov       x11, #0x2
0104  f82b7924  str       x4, [x9, x11, lsl #3]
0108  d280006b  mov       x11, #0x3
010c  f82b7925  str       x5, [x9, x11, lsl #3]
0110  d280008b  mov       x11, #0x4
0114  f82b7921  str       x1, [x9, x11, lsl #3]
0118  d28000ab  mov       x11, #0x5
011c  f86a792a  ldr       x10, [x9, x10, lsl #3]
0120  f82b792a  str       x10, [x9, x11, lsl #3]
0124  91018125  add       x5, x9, #0x60
0128  d280000a  mov       x10, #0x0
012c  f82a78aa  str       x10, [x5, x10, lsl #3]
0130  91018125  add       x5, x9, #0x60
0134  d280002b  mov       x11, #0x1
0138  f82b78aa  str       x10, [x5, x11, lsl #3]
013c  d28000aa  mov       x10, #0x5
0140  f86a792c  ldr       x12, [x9, x10, lsl #3]
0144  d280002a  mov       x10, #0x1
0148  f86a792d  ldr       x13, [x9, x10, lsl #3]
014c  d280000e  mov       x14, #0x0
0150  91018128  add       x8, x9, #0x60
0154  d280004f  mov       x15, #0x2
0158  aa0003f3  mov       x19, x0
015c  aa0103f4  mov       x20, x1
0160  aa0603f9  mov       x25, x6
0164  aa0903fc  mov       x28, x9
0168  aa0c03e2  mov       x2, x12
016c  aa0d03e3  mov       x3, x13
0170  aa0e03e4  mov       x4, x14
0174  aa0803e5  mov       x5, x8
0178  aa0f03e6  mov       x6, x15
017c  d63f03a0  blr       x29
0180  aa0003ea  mov       x10, x0
0184  aa1303e0  mov       x0, x19
0188  aa1403e1  mov       x1, x20
018c  aa1903e6  mov       x6, x25
0190  aa1c03e9  mov       x9, x28
0194  aa0a03e2  mov       x2, x10
0198  d28000ca  mov       x10, #0x6
019c  f82a7922  str       x2, [x9, x10, lsl #3]
01a0  d28000ab  mov       x11, #0x5
01a4  f86a792a  ldr       x10, [x9, x10, lsl #3]
01a8  f82b792a  str       x10, [x9, x11, lsl #3]
01ac  91018125  add       x5, x9, #0x60
01b0  d280000a  mov       x10, #0x0
01b4  f86a78aa  ldr       x10, [x5, x10, lsl #3]
01b8  d280000b  mov       x11, #0x0
01bc  eb0b015f  cmp       x10, x11
01c0  54000761  b.ne      +0x2ac
01c4  9101c125  add       x5, x9, #0x70
01c8  d280000a  mov       x10, #0x0
01cc  f82a78aa  str       x10, [x5, x10, lsl #3]
01d0  9101c125  add       x5, x9, #0x70
01d4  d280002b  mov       x11, #0x1
01d8  f82b78aa  str       x10, [x5, x11, lsl #3]
01dc  d28000aa  mov       x10, #0x5
01e0  f86a792c  ldr       x12, [x9, x10, lsl #3]
01e4  d280004a  mov       x10, #0x2
01e8  f86a792d  ldr       x13, [x9, x10, lsl #3]
01ec  d280006a  mov       x10, #0x3
01f0  f86a792e  ldr       x14, [x9, x10, lsl #3]
01f4  9101c128  add       x8, x9, #0x70
01f8  d280004f  mov       x15, #0x2
01fc  aa0603f9  mov       x25, x6
0200  aa0903fc  mov       x28, x9
0204  aa0c03e2  mov       x2, x12
0208  aa0d03e3  mov       x3, x13
020c  aa0e03e4  mov       x4, x14
0210  aa0803e5  mov       x5, x8
0214  aa0f03e6  mov       x6, x15
0218  d63f03a0  blr       x29
021c  aa1903e6  mov       x6, x25
0220  aa1c03e9  mov       x9, x28
0224  aa0003e2  mov       x2, x0
0228  d28000ea  mov       x10, #0x7
022c  f82a7922  str       x2, [x9, x10, lsl #3]
0230  d28000ab  mov       x11, #0x5
0234  f86a792a  ldr       x10, [x9, x10, lsl #3]
0238  f82b792a  str       x10, [x9, x11, lsl #3]
023c  9101c125  add       x5, x9, #0x70
0240  d280000a  mov       x10, #0x0
0244  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0248  d280000b  mov       x11, #0x0
024c  eb0b015f  cmp       x10, x11
0250  54000101  b.ne      +0x270
0254  d280000a  mov       x10, #0x0
0258  f82a78ca  str       x10, [x6, x10, lsl #3]
025c  d280002b  mov       x11, #0x1
0260  f82b78ca  str       x10, [x6, x11, lsl #3]
0264  d28000aa  mov       x10, #0x5
0268  f86a7928  ldr       x8, [x9, x10, lsl #3]
026c  1400000f  b         +0x2a8
0270  9101c125  add       x5, x9, #0x70
0274  d280010a  mov       x10, #0x8
0278  d280002b  mov       x11, #0x1
027c  f86b78ac  ldr       x12, [x5, x11, lsl #3]
0280  f82a792c  str       x12, [x9, x10, lsl #3]
0284  d280012c  mov       x12, #0x9
0288  f86a792a  ldr       x10, [x9, x10, lsl #3]
028c  f82c792a  str       x10, [x9, x12, lsl #3]
0290  d280000a  mov       x10, #0x0
0294  f82a78cb  str       x11, [x6, x10, lsl #3]
0298  f86c792a  ldr       x10, [x9, x12, lsl #3]
029c  f82b78ca  str       x10, [x6, x11, lsl #3]
02a0  d28000aa  mov       x10, #0x5
02a4  f86a7928  ldr       x8, [x9, x10, lsl #3]
02a8  1400000f  b         +0x2e4
02ac  91018125  add       x5, x9, #0x60
02b0  d280014a  mov       x10, #0xa
02b4  d280002b  mov       x11, #0x1
02b8  f86b78ac  ldr       x12, [x5, x11, lsl #3]
02bc  f82a792c  str       x12, [x9, x10, lsl #3]
02c0  d280016c  mov       x12, #0xb
02c4  f86a792a  ldr       x10, [x9, x10, lsl #3]
02c8  f82c792a  str       x10, [x9, x12, lsl #3]
02cc  d280000a  mov       x10, #0x0
02d0  f82a78cb  str       x11, [x6, x10, lsl #3]
02d4  f86c792a  ldr       x10, [x9, x12, lsl #3]
02d8  f82b78ca  str       x10, [x6, x11, lsl #3]
02dc  d28000aa  mov       x10, #0x5
02e0  f86a7928  ldr       x8, [x9, x10, lsl #3]
02e4  aa0803e0  mov       x0, x8
02e8  f94003f3  ldr       x19, [sp]
02ec  f94007f4  ldr       x20, [sp, #0x8]
02f0  f9400bf9  ldr       x25, [sp, #0x10]
02f4  f9400ffc  ldr       x28, [sp, #0x18]
02f8  f94013fd  ldr       x29, [sp, #0x20]
02fc  f94017fe  ldr       x30, [sp, #0x28]
0300  910383ff  add       sp, sp, #0xe0
0304  d65f03c0  ret
0308  14000001  b         +0x30c
030c  14000001  b         +0x310
0310  aa0103e8  mov       x8, x1
0314  aa0203e9  mov       x9, x2
0318  eb08013f  cmp       x9, x8
031c  54000142  b.hs      +0x344
0320  91000529  add       x9, x9, #0x1
0324  d100052a  sub       x10, x9, #0x1
0328  f82a7803  str       x3, [x0, x10, lsl #3]
032c  d280000a  mov       x10, #0x0
0330  f82a78aa  str       x10, [x5, x10, lsl #3]
0334  d280002b  mov       x11, #0x1
0338  f82b78aa  str       x10, [x5, x11, lsl #3]
033c  aa0903e7  mov       x7, x9
0340  14000006  b         +0x358
0344  d280000a  mov       x10, #0x0
0348  d280002b  mov       x11, #0x1
034c  f82a78ab  str       x11, [x5, x10, lsl #3]
0350  f82b78a4  str       x4, [x5, x11, lsl #3]
0354  aa0903e7  mov       x7, x9
0358  aa0703e0  mov       x0, x7
035c  d65f03c0  ret

propagate_pair8:
0000  d102c3ff  sub       sp, sp, #0xb0
0004  f90003f5  str       x21, [sp]
0008  f90007f6  str       x22, [sp, #0x8]
000c  f9000bfa  str       x26, [sp, #0x10]
0010  f9000ffd  str       x29, [sp, #0x18]
0014  f90013fe  str       x30, [sp, #0x20]
0018  100008bd  adr       x29, 0x100001e2c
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
0134  d10383ff  sub       sp, sp, #0xe0
0138  f90003f3  str       x19, [sp]
013c  f90007f4  str       x20, [sp, #0x8]
0140  f9000bf5  str       x21, [sp, #0x10]
0144  f9000ff9  str       x25, [sp, #0x18]
0148  f90013fc  str       x28, [sp, #0x20]
014c  f90017fd  str       x29, [sp, #0x28]
0150  f9001bfe  str       x30, [sp, #0x30]
0154  1000117d  adr       x29, 0x100002080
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
0190  91018125  add       x5, x9, #0x60
0194  d280000a  mov       x10, #0x0
0198  f82a78aa  str       x10, [x5, x10, lsl #3]
019c  91018125  add       x5, x9, #0x60
01a0  d280002b  mov       x11, #0x1
01a4  f82b78aa  str       x10, [x5, x11, lsl #3]
01a8  d28000aa  mov       x10, #0x5
01ac  f86a792d  ldr       x13, [x9, x10, lsl #3]
01b0  d280002a  mov       x10, #0x1
01b4  f86a792e  ldr       x14, [x9, x10, lsl #3]
01b8  d280000f  mov       x15, #0x0
01bc  91018128  add       x8, x9, #0x60
01c0  d2800042  mov       x2, #0x2
01c4  aa0003f3  mov       x19, x0
01c8  aa0103f4  mov       x20, x1
01cc  aa0203f5  mov       x21, x2
01d0  aa0603f9  mov       x25, x6
01d4  aa0903fc  mov       x28, x9
01d8  aa0d03e2  mov       x2, x13
01dc  aa0e03e3  mov       x3, x14
01e0  aa0f03e4  mov       x4, x15
01e4  aa0803e5  mov       x5, x8
01e8  aa1503e6  mov       x6, x21
01ec  d63f03a0  blr       x29
01f0  aa0003ea  mov       x10, x0
01f4  aa1303e0  mov       x0, x19
01f8  aa1403e1  mov       x1, x20
01fc  aa1903e6  mov       x6, x25
0200  aa1c03e9  mov       x9, x28
0204  aa0a03e2  mov       x2, x10
0208  d28000ca  mov       x10, #0x6
020c  f82a7922  str       x2, [x9, x10, lsl #3]
0210  d28000ab  mov       x11, #0x5
0214  f86a792a  ldr       x10, [x9, x10, lsl #3]
0218  f82b792a  str       x10, [x9, x11, lsl #3]
021c  91018125  add       x5, x9, #0x60
0220  d280000a  mov       x10, #0x0
0224  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0228  d280000b  mov       x11, #0x0
022c  eb0b015f  cmp       x10, x11
0230  54000781  b.ne      +0x320
0234  9101c125  add       x5, x9, #0x70
0238  d280000a  mov       x10, #0x0
023c  f82a78aa  str       x10, [x5, x10, lsl #3]
0240  9101c125  add       x5, x9, #0x70
0244  d280002b  mov       x11, #0x1
0248  f82b78aa  str       x10, [x5, x11, lsl #3]
024c  d28000aa  mov       x10, #0x5
0250  f86a792d  ldr       x13, [x9, x10, lsl #3]
0254  d280004a  mov       x10, #0x2
0258  f86a792e  ldr       x14, [x9, x10, lsl #3]
025c  d280006a  mov       x10, #0x3
0260  f86a792f  ldr       x15, [x9, x10, lsl #3]
0264  9101c128  add       x8, x9, #0x70
0268  d2800042  mov       x2, #0x2
026c  aa0203f5  mov       x21, x2
0270  aa0603f9  mov       x25, x6
0274  aa0903fc  mov       x28, x9
0278  aa0d03e2  mov       x2, x13
027c  aa0e03e3  mov       x3, x14
0280  aa0f03e4  mov       x4, x15
0284  aa0803e5  mov       x5, x8
0288  aa1503e6  mov       x6, x21
028c  d63f03a0  blr       x29
0290  aa1903e6  mov       x6, x25
0294  aa1c03e9  mov       x9, x28
0298  aa0003e2  mov       x2, x0
029c  d28000ea  mov       x10, #0x7
02a0  f82a7922  str       x2, [x9, x10, lsl #3]
02a4  d28000ab  mov       x11, #0x5
02a8  f86a792a  ldr       x10, [x9, x10, lsl #3]
02ac  f82b792a  str       x10, [x9, x11, lsl #3]
02b0  9101c125  add       x5, x9, #0x70
02b4  d280000a  mov       x10, #0x0
02b8  f86a78aa  ldr       x10, [x5, x10, lsl #3]
02bc  d280000b  mov       x11, #0x0
02c0  eb0b015f  cmp       x10, x11
02c4  54000101  b.ne      +0x2e4
02c8  d280000a  mov       x10, #0x0
02cc  f82a78ca  str       x10, [x6, x10, lsl #3]
02d0  d280002b  mov       x11, #0x1
02d4  f82b78ca  str       x10, [x6, x11, lsl #3]
02d8  d28000aa  mov       x10, #0x5
02dc  f86a7928  ldr       x8, [x9, x10, lsl #3]
02e0  1400000f  b         +0x31c
02e4  9101c125  add       x5, x9, #0x70
02e8  d280010a  mov       x10, #0x8
02ec  d280002b  mov       x11, #0x1
02f0  f86b78ac  ldr       x12, [x5, x11, lsl #3]
02f4  f82a792c  str       x12, [x9, x10, lsl #3]
02f8  d280012c  mov       x12, #0x9
02fc  f86a792a  ldr       x10, [x9, x10, lsl #3]
0300  f82c792a  str       x10, [x9, x12, lsl #3]
0304  d280000a  mov       x10, #0x0
0308  f82a78cb  str       x11, [x6, x10, lsl #3]
030c  f86c792a  ldr       x10, [x9, x12, lsl #3]
0310  f82b78ca  str       x10, [x6, x11, lsl #3]
0314  d28000aa  mov       x10, #0x5
0318  f86a7928  ldr       x8, [x9, x10, lsl #3]
031c  1400000f  b         +0x358
0320  91018125  add       x5, x9, #0x60
0324  d280014a  mov       x10, #0xa
0328  d280002b  mov       x11, #0x1
032c  f86b78ac  ldr       x12, [x5, x11, lsl #3]
0330  f82a792c  str       x12, [x9, x10, lsl #3]
0334  d280016c  mov       x12, #0xb
0338  f86a792a  ldr       x10, [x9, x10, lsl #3]
033c  f82c792a  str       x10, [x9, x12, lsl #3]
0340  d280000a  mov       x10, #0x0
0344  f82a78cb  str       x11, [x6, x10, lsl #3]
0348  f86c792a  ldr       x10, [x9, x12, lsl #3]
034c  f82b78ca  str       x10, [x6, x11, lsl #3]
0350  d28000aa  mov       x10, #0x5
0354  f86a7928  ldr       x8, [x9, x10, lsl #3]
0358  aa0803e0  mov       x0, x8
035c  f94003f3  ldr       x19, [sp]
0360  f94007f4  ldr       x20, [sp, #0x8]
0364  f9400bf5  ldr       x21, [sp, #0x10]
0368  f9400ff9  ldr       x25, [sp, #0x18]
036c  f94013fc  ldr       x28, [sp, #0x20]
0370  f94017fd  ldr       x29, [sp, #0x28]
0374  f9401bfe  ldr       x30, [sp, #0x30]
0378  910383ff  add       sp, sp, #0xe0
037c  d65f03c0  ret
0380  14000001  b         +0x384
0384  14000001  b         +0x388
0388  aa0103e8  mov       x8, x1
038c  aa0203e9  mov       x9, x2
0390  eb08013f  cmp       x9, x8
0394  54000142  b.hs      +0x3bc
0398  91000529  add       x9, x9, #0x1
039c  d100052a  sub       x10, x9, #0x1
03a0  382a6803  strb      w3, [x0, x10]
03a4  d280000a  mov       x10, #0x0
03a8  f82a78aa  str       x10, [x5, x10, lsl #3]
03ac  d280002b  mov       x11, #0x1
03b0  f82b78aa  str       x10, [x5, x11, lsl #3]
03b4  aa0903e7  mov       x7, x9
03b8  14000006  b         +0x3d0
03bc  d280000a  mov       x10, #0x0
03c0  d280002b  mov       x11, #0x1
03c4  f82a78ab  str       x11, [x5, x10, lsl #3]
03c8  f82b78a4  str       x4, [x5, x11, lsl #3]
03cc  aa0903e7  mov       x7, x9
03d0  aa0703e0  mov       x0, x7
03d4  d65f03c0  ret
