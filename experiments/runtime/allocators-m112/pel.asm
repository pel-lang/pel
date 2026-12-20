extents_allocate8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100000a6c
0010  d63f03a0  blr       x29
0014  aa0003e3  mov       x3, x0
0018  aa0303e0  mov       x0, x3
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10183ff  sub       sp, sp, #0x60
0038  f90003f3  str       x19, [sp]
003c  f90007f4  str       x20, [sp, #0x8]
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  100002fd  adr       x29, 0x100000ae4
004c  d2800023  mov       x3, #0x1
0050  aa0003f3  mov       x19, x0
0054  aa0103f4  mov       x20, x1
0058  aa0203e0  mov       x0, x2
005c  aa0303e7  mov       x7, x3
0060  d63f03a0  blr       x29
0064  aa0003ea  mov       x10, x0
0068  aa1303e0  mov       x0, x19
006c  aa1403e1  mov       x1, x20
0070  aa0a03e4  mov       x4, x10
0074  d2800003  mov       x3, #0x0
0078  aa0403e2  mov       x2, x4
007c  aa0303e7  mov       x7, x3
0080  d63f03a0  blr       x29
0084  aa0003e3  mov       x3, x0
0088  aa0303e0  mov       x0, x3
008c  f94003f3  ldr       x19, [sp]
0090  f94007f4  ldr       x20, [sp, #0x8]
0094  f9400bfd  ldr       x29, [sp, #0x10]
0098  f9400ffe  ldr       x30, [sp, #0x18]
009c  910183ff  add       sp, sp, #0x60
00a0  d65f03c0  ret
00a4  b4000067  cbz       x7, +0xb0
00a8  d10004e7  sub       x7, x7, #0x1
00ac  14000002  b         +0xb4
00b0  1400000d  b         +0xe4
00b4  14000001  b         +0xb8
00b8  d280000b  mov       x11, #0x0
00bc  eb0b001f  cmp       x0, x11
00c0  54000061  b.ne      +0xcc
00c4  d2800001  mov       x1, #0x0
00c8  14000005  b         +0xdc
00cc  d280002a  mov       x10, #0x1
00d0  d100040b  sub       x11, x0, #0x1
00d4  d346fd6b  lsr       x11, x11, #6
00d8  8b0b0141  add       x1, x10, x11
00dc  aa0103e0  mov       x0, x1
00e0  d65f03c0  ret
00e4  d10183ff  sub       sp, sp, #0x60
00e8  f90003f3  str       x19, [sp]
00ec  f90007f4  str       x20, [sp, #0x8]
00f0  f9000bf5  str       x21, [sp, #0x10]
00f4  f9000ff6  str       x22, [sp, #0x18]
00f8  f90013f7  str       x23, [sp, #0x20]
00fc  f90017f8  str       x24, [sp, #0x28]
0100  f9001bfd  str       x29, [sp, #0x30]
0104  f9001ffe  str       x30, [sp, #0x38]
0108  1000093d  adr       x29, 0x100000c6c
010c  d280000a  mov       x10, #0x0
0110  f86a780a  ldr       x10, [x0, x10, lsl #3]
0114  d29fffeb  mov       x11, #0xffff
0118  d282000c  mov       x12, #0x1000
011c  9b0c7d6b  mul       x11, x11, x12
0120  913ffd6b  add       x11, x11, #0xfff
0124  d374cd6b  lsl       x11, x11, #12
0128  913ffd6b  add       x11, x11, #0xfff
012c  d374cd6b  lsl       x11, x11, #12
0130  913ffd6b  add       x11, x11, #0xfff
0134  d374cd6b  lsl       x11, x11, #12
0138  913ffd6b  add       x11, x11, #0xfff
013c  eb0b015f  cmp       x10, x11
0140  54000061  b.ne      +0x14c
0144  d2800003  mov       x3, #0x0
0148  1400002e  b         +0x200
014c  d2800023  mov       x3, #0x1
0150  d2800005  mov       x5, #0x0
0154  aa0003f3  mov       x19, x0
0158  aa0103f4  mov       x20, x1
015c  aa0203f5  mov       x21, x2
0160  aa0303f6  mov       x22, x3
0164  aa0503e2  mov       x2, x5
0168  aa0503e3  mov       x3, x5
016c  aa1503e4  mov       x4, x21
0170  aa1603e7  mov       x7, x22
0174  d63f03a0  blr       x29
0178  aa0003ea  mov       x10, x0
017c  aa1303e0  mov       x0, x19
0180  aa1403e1  mov       x1, x20
0184  aa1503e2  mov       x2, x21
0188  aa0a03e4  mov       x4, x10
018c  d280000b  mov       x11, #0x0
0190  eb0b009f  cmp       x4, x11
0194  54000061  b.ne      +0x1a0
0198  d2800003  mov       x3, #0x0
019c  14000019  b         +0x200
01a0  d280000a  mov       x10, #0x0
01a4  f86a780a  ldr       x10, [x0, x10, lsl #3]
01a8  91000545  add       x5, x10, #0x1
01ac  d2800003  mov       x3, #0x0
01b0  aa0003f3  mov       x19, x0
01b4  aa0103f4  mov       x20, x1
01b8  aa0203f5  mov       x21, x2
01bc  aa0303f6  mov       x22, x3
01c0  aa0403f7  mov       x23, x4
01c4  aa0503f8  mov       x24, x5
01c8  aa1703e2  mov       x2, x23
01cc  aa1503e3  mov       x3, x21
01d0  aa1803e4  mov       x4, x24
01d4  aa1603e7  mov       x7, x22
01d8  d63f03a0  blr       x29
01dc  aa0003ea  mov       x10, x0
01e0  aa1303e0  mov       x0, x19
01e4  aa1403e1  mov       x1, x20
01e8  aa1703e4  mov       x4, x23
01ec  aa1803e5  mov       x5, x24
01f0  aa0a03e6  mov       x6, x10
01f4  d280000a  mov       x10, #0x0
01f8  f82a7805  str       x5, [x0, x10, lsl #3]
01fc  aa0403e3  mov       x3, x4
0200  aa0303e0  mov       x0, x3
0204  f94003f3  ldr       x19, [sp]
0208  f94007f4  ldr       x20, [sp, #0x8]
020c  f9400bf5  ldr       x21, [sp, #0x10]
0210  f9400ff6  ldr       x22, [sp, #0x18]
0214  f94013f7  ldr       x23, [sp, #0x20]
0218  f94017f8  ldr       x24, [sp, #0x28]
021c  f9401bfd  ldr       x29, [sp, #0x30]
0220  f9401ffe  ldr       x30, [sp, #0x38]
0224  910183ff  add       sp, sp, #0x60
0228  d65f03c0  ret
022c  b4000067  cbz       x7, +0x238
0230  d10004e7  sub       x7, x7, #0x1
0234  14000002  b         +0x23c
0238  14000055  b         +0x38c
023c  14000001  b         +0x240
0240  d10183ff  sub       sp, sp, #0x60
0244  f90003fd  str       x29, [sp]
0248  f90007fe  str       x30, [sp, #0x8]
024c  10000a1d  adr       x29, 0x100000dcc
0250  d280000b  mov       x11, #0x0
0254  eb0b009f  cmp       x4, x11
0258  9a9f17ea  cset      x10, eq
025c  d280000b  mov       x11, #0x0
0260  eb0b015f  cmp       x10, x11
0264  9a9f17ea  cset      x10, eq
0268  eb01009f  cmp       x4, x1
026c  9a9f27eb  cset      x11, lo
0270  d280000c  mov       x12, #0x0
0274  eb0c017f  cmp       x11, x12
0278  9a9f17eb  cset      x11, eq
027c  d280000c  mov       x12, #0x0
0280  eb0c017f  cmp       x11, x12
0284  9a9f17eb  cset      x11, eq
0288  8b0b014a  add       x10, x10, x11
028c  d280004b  mov       x11, #0x2
0290  eb0b015f  cmp       x10, x11
0294  9a9f17ea  cset      x10, eq
0298  d280000b  mov       x11, #0x0
029c  eb0b015f  cmp       x10, x11
02a0  54000061  b.ne      +0x2ac
02a4  d2800005  mov       x5, #0x0
02a8  14000034  b         +0x378
02ac  d2800026  mov       x6, #0x1
02b0  d2800027  mov       x7, #0x1
02b4  eb0100df  cmp       x6, x1
02b8  9a9f27ea  cset      x10, lo
02bc  cb0700cb  sub       x11, x6, x7
02c0  eb04017f  cmp       x11, x4
02c4  9a9f27eb  cset      x11, lo
02c8  8b0b014a  add       x10, x10, x11
02cc  d280004b  mov       x11, #0x2
02d0  eb0b015f  cmp       x10, x11
02d4  54000461  b.ne      +0x360
02d8  f866780a  ldr       x10, [x0, x6, lsl #3]
02dc  d280000b  mov       x11, #0x0
02e0  eb0b015f  cmp       x10, x11
02e4  9a9f17ea  cset      x10, eq
02e8  d280000b  mov       x11, #0x0
02ec  eb0b015f  cmp       x10, x11
02f0  9a9f17ea  cset      x10, eq
02f4  eb0200df  cmp       x6, x2
02f8  9a9f27eb  cset      x11, lo
02fc  d280000c  mov       x12, #0x0
0300  eb0c017f  cmp       x11, x12
0304  9a9f17eb  cset      x11, eq
0308  eb0300df  cmp       x6, x3
030c  9a9f27ec  cset      x12, lo
0310  d280000d  mov       x13, #0x0
0314  eb0d019f  cmp       x12, x13
0318  9a9f17ec  cset      x12, eq
031c  d280000d  mov       x13, #0x0
0320  eb0d019f  cmp       x12, x13
0324  9a9f17ec  cset      x12, eq
0328  8b0c016b  add       x11, x11, x12
032c  d280004c  mov       x12, #0x2
0330  eb0c017f  cmp       x11, x12
0334  9a9f17eb  cset      x11, eq
0338  d280000c  mov       x12, #0x0
033c  eb0c017f  cmp       x11, x12
0340  9a9f17eb  cset      x11, eq
0344  8b0b014a  add       x10, x10, x11
0348  d280004b  mov       x11, #0x2
034c  eb0b015f  cmp       x10, x11
0350  54000041  b.ne      +0x358
0354  910004c7  add       x7, x6, #0x1
0358  910004c6  add       x6, x6, #0x1
035c  17ffffd6  b         +0x2b4
0360  cb0700ca  sub       x10, x6, x7
0364  eb04015f  cmp       x10, x4
0368  54000061  b.ne      +0x374
036c  aa0703e5  mov       x5, x7
0370  14000002  b         +0x378
0374  d2800005  mov       x5, #0x0
0378  aa0503e0  mov       x0, x5
037c  f94003fd  ldr       x29, [sp]
0380  f94007fe  ldr       x30, [sp, #0x8]
0384  910183ff  add       sp, sp, #0x60
0388  d65f03c0  ret
038c  d2800006  mov       x6, #0x0
0390  14000004  b         +0x3a0
0394  8b06004a  add       x10, x2, x6
0398  f82a7804  str       x4, [x0, x10, lsl #3]
039c  910004c6  add       x6, x6, #0x1
03a0  eb0300df  cmp       x6, x3
03a4  54ffff83  b.lo      +0x394
03a8  aa0303e0  mov       x0, x3
03ac  d65f03c0  ret

extents_release8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100000e1c
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10183ff  sub       sp, sp, #0x60
0038  f90003f3  str       x19, [sp]
003c  f90007f4  str       x20, [sp, #0x8]
0040  f9000bf5  str       x21, [sp, #0x10]
0044  f9000ff7  str       x23, [sp, #0x18]
0048  f90013fd  str       x29, [sp, #0x20]
004c  f90017fe  str       x30, [sp, #0x28]
0050  100003bd  adr       x29, 0x100000eb4
0054  d2800025  mov       x5, #0x1
0058  aa0003f3  mov       x19, x0
005c  aa0103f4  mov       x20, x1
0060  aa0203f5  mov       x21, x2
0064  aa0403f7  mov       x23, x4
0068  aa0303e0  mov       x0, x3
006c  aa0503e7  mov       x7, x5
0070  d63f03a0  blr       x29
0074  aa0003ea  mov       x10, x0
0078  aa1303e0  mov       x0, x19
007c  aa1403e1  mov       x1, x20
0080  aa1503e2  mov       x2, x21
0084  aa1703e4  mov       x4, x23
0088  aa0a03e6  mov       x6, x10
008c  d2800005  mov       x5, #0x0
0090  aa0603e3  mov       x3, x6
0094  aa0503e7  mov       x7, x5
0098  d63f03a0  blr       x29
009c  aa0003e5  mov       x5, x0
00a0  aa0503e0  mov       x0, x5
00a4  f94003f3  ldr       x19, [sp]
00a8  f94007f4  ldr       x20, [sp, #0x8]
00ac  f9400bf5  ldr       x21, [sp, #0x10]
00b0  f9400ff7  ldr       x23, [sp, #0x18]
00b4  f94013fd  ldr       x29, [sp, #0x20]
00b8  f94017fe  ldr       x30, [sp, #0x28]
00bc  910183ff  add       sp, sp, #0x60
00c0  d65f03c0  ret
00c4  b4000067  cbz       x7, +0xd0
00c8  d10004e7  sub       x7, x7, #0x1
00cc  14000002  b         +0xd4
00d0  1400000d  b         +0x104
00d4  14000001  b         +0xd8
00d8  d280000b  mov       x11, #0x0
00dc  eb0b001f  cmp       x0, x11
00e0  54000061  b.ne      +0xec
00e4  d2800001  mov       x1, #0x0
00e8  14000005  b         +0xfc
00ec  d280002a  mov       x10, #0x1
00f0  d100040b  sub       x11, x0, #0x1
00f4  d346fd6b  lsr       x11, x11, #6
00f8  8b0b0141  add       x1, x10, x11
00fc  aa0103e0  mov       x0, x1
0100  d65f03c0  ret
0104  d10183ff  sub       sp, sp, #0x60
0108  f90003f3  str       x19, [sp]
010c  f90007f4  str       x20, [sp, #0x8]
0110  f9000bf5  str       x21, [sp, #0x10]
0114  f9000ff6  str       x22, [sp, #0x18]
0118  f90013f9  str       x25, [sp, #0x20]
011c  f90017fd  str       x29, [sp, #0x28]
0120  f9001bfe  str       x30, [sp, #0x30]
0124  100004dd  adr       x29, 0x100000fac
0128  d2800025  mov       x5, #0x1
012c  aa0003f3  mov       x19, x0
0130  aa0103f4  mov       x20, x1
0134  aa0203f5  mov       x21, x2
0138  aa0303f6  mov       x22, x3
013c  aa0503e7  mov       x7, x5
0140  d63f03a0  blr       x29
0144  aa0003ea  mov       x10, x0
0148  aa1303e0  mov       x0, x19
014c  aa1403e1  mov       x1, x20
0150  aa1503e2  mov       x2, x21
0154  aa1603e3  mov       x3, x22
0158  aa0a03e6  mov       x6, x10
015c  d280000b  mov       x11, #0x0
0160  eb0b00df  cmp       x6, x11
0164  54000061  b.ne      +0x170
0168  d2800005  mov       x5, #0x0
016c  1400000a  b         +0x194
0170  d2800005  mov       x5, #0x0
0174  d2800008  mov       x8, #0x0
0178  aa0603f9  mov       x25, x6
017c  aa0803e4  mov       x4, x8
0180  aa0503e7  mov       x7, x5
0184  d63f03a0  blr       x29
0188  aa1903e6  mov       x6, x25
018c  aa0003e7  mov       x7, x0
0190  d2800025  mov       x5, #0x1
0194  aa0503e0  mov       x0, x5
0198  f94003f3  ldr       x19, [sp]
019c  f94007f4  ldr       x20, [sp, #0x8]
01a0  f9400bf5  ldr       x21, [sp, #0x10]
01a4  f9400ff6  ldr       x22, [sp, #0x18]
01a8  f94013f9  ldr       x25, [sp, #0x20]
01ac  f94017fd  ldr       x29, [sp, #0x28]
01b0  f9401bfe  ldr       x30, [sp, #0x30]
01b4  910183ff  add       sp, sp, #0x60
01b8  d65f03c0  ret
01bc  b4000067  cbz       x7, +0x1c8
01c0  d10004e7  sub       x7, x7, #0x1
01c4  14000002  b         +0x1cc
01c8  14000091  b         +0x40c
01cc  14000001  b         +0x1d0
01d0  d2800005  mov       x5, #0x0
01d4  d2800006  mov       x6, #0x0
01d8  d280000b  mov       x11, #0x0
01dc  eb0b005f  cmp       x2, x11
01e0  9a9f17ea  cset      x10, eq
01e4  d280000b  mov       x11, #0x0
01e8  eb0b015f  cmp       x10, x11
01ec  9a9f17ea  cset      x10, eq
01f0  eb01005f  cmp       x2, x1
01f4  9a9f27eb  cset      x11, lo
01f8  d280000c  mov       x12, #0x0
01fc  eb0c017f  cmp       x11, x12
0200  9a9f17eb  cset      x11, eq
0204  d280000c  mov       x12, #0x0
0208  eb0c017f  cmp       x11, x12
020c  9a9f17eb  cset      x11, eq
0210  8b0b014a  add       x10, x10, x11
0214  d280004b  mov       x11, #0x2
0218  eb0b015f  cmp       x10, x11
021c  9a9f17ea  cset      x10, eq
0220  d280000b  mov       x11, #0x0
0224  eb0b015f  cmp       x10, x11
0228  9a9f17ea  cset      x10, eq
022c  d280000b  mov       x11, #0x0
0230  eb0b015f  cmp       x10, x11
0234  9a9f17ea  cset      x10, eq
0238  d280000c  mov       x12, #0x0
023c  eb0c007f  cmp       x3, x12
0240  9a9f17eb  cset      x11, eq
0244  d280000c  mov       x12, #0x0
0248  eb0c017f  cmp       x11, x12
024c  9a9f17eb  cset      x11, eq
0250  8b0b014a  add       x10, x10, x11
0254  d280004b  mov       x11, #0x2
0258  eb0b015f  cmp       x10, x11
025c  9a9f17ea  cset      x10, eq
0260  d280000b  mov       x11, #0x0
0264  eb0b015f  cmp       x10, x11
0268  9a9f17ea  cset      x10, eq
026c  d280000b  mov       x11, #0x0
0270  eb0b015f  cmp       x10, x11
0274  9a9f17ea  cset      x10, eq
0278  d280000c  mov       x12, #0x0
027c  eb0c009f  cmp       x4, x12
0280  9a9f17eb  cset      x11, eq
0284  d280000c  mov       x12, #0x0
0288  eb0c017f  cmp       x11, x12
028c  9a9f17eb  cset      x11, eq
0290  8b0b014a  add       x10, x10, x11
0294  d280004b  mov       x11, #0x2
0298  eb0b015f  cmp       x10, x11
029c  9a9f17ea  cset      x10, eq
02a0  d280000b  mov       x11, #0x0
02a4  eb0b015f  cmp       x10, x11
02a8  54000061  b.ne      +0x2b4
02ac  d2800005  mov       x5, #0x0
02b0  d2800026  mov       x6, #0x1
02b4  d280000b  mov       x11, #0x0
02b8  eb0b00df  cmp       x6, x11
02bc  54000a41  b.ne      +0x404
02c0  cb02002a  sub       x10, x1, x2
02c4  eb03015f  cmp       x10, x3
02c8  9a9f27ea  cset      x10, lo
02cc  d280000b  mov       x11, #0x0
02d0  eb0b015f  cmp       x10, x11
02d4  9a9f17ea  cset      x10, eq
02d8  d280000b  mov       x11, #0x0
02dc  f86b780b  ldr       x11, [x0, x11, lsl #3]
02e0  eb04017f  cmp       x11, x4
02e4  9a9f27eb  cset      x11, lo
02e8  d280000c  mov       x12, #0x0
02ec  eb0c017f  cmp       x11, x12
02f0  9a9f17eb  cset      x11, eq
02f4  8b0b014a  add       x10, x10, x11
02f8  d280004b  mov       x11, #0x2
02fc  eb0b015f  cmp       x10, x11
0300  9a9f17ea  cset      x10, eq
0304  d280000b  mov       x11, #0x0
0308  eb0b015f  cmp       x10, x11
030c  54000061  b.ne      +0x318
0310  d2800005  mov       x5, #0x0
0314  d2800026  mov       x6, #0x1
0318  d280000b  mov       x11, #0x0
031c  eb0b00df  cmp       x6, x11
0320  54000701  b.ne      +0x400
0324  d280002a  mov       x10, #0x1
0328  eb02015f  cmp       x10, x2
032c  540000e2  b.hs      +0x348
0330  d100044a  sub       x10, x2, #0x1
0334  f86a780a  ldr       x10, [x0, x10, lsl #3]
0338  eb04015f  cmp       x10, x4
033c  54000061  b.ne      +0x348
0340  d2800005  mov       x5, #0x0
0344  d2800026  mov       x6, #0x1
0348  d280000b  mov       x11, #0x0
034c  eb0b00df  cmp       x6, x11
0350  54000561  b.ne      +0x3fc
0354  8b030047  add       x7, x2, x3
0358  eb0100ff  cmp       x7, x1
035c  540000c2  b.hs      +0x374
0360  f867780a  ldr       x10, [x0, x7, lsl #3]
0364  eb04015f  cmp       x10, x4
0368  54000061  b.ne      +0x374
036c  d2800005  mov       x5, #0x0
0370  d2800026  mov       x6, #0x1
0374  d280000b  mov       x11, #0x0
0378  eb0b00df  cmp       x6, x11
037c  540003e1  b.ne      +0x3f8
0380  aa0203e8  mov       x8, x2
0384  d280000b  mov       x11, #0x0
0388  eb0b00df  cmp       x6, x11
038c  9a9f17ea  cset      x10, eq
0390  eb07011f  cmp       x8, x7
0394  9a9f27eb  cset      x11, lo
0398  8b0b014a  add       x10, x10, x11
039c  d280004b  mov       x11, #0x2
03a0  eb0b015f  cmp       x10, x11
03a4  540001c1  b.ne      +0x3dc
03a8  f868780a  ldr       x10, [x0, x8, lsl #3]
03ac  eb04015f  cmp       x10, x4
03b0  9a9f17ea  cset      x10, eq
03b4  d280000b  mov       x11, #0x0
03b8  eb0b015f  cmp       x10, x11
03bc  54000061  b.ne      +0x3c8
03c0  d2800005  mov       x5, #0x0
03c4  d2800026  mov       x6, #0x1
03c8  d280000b  mov       x11, #0x0
03cc  eb0b00df  cmp       x6, x11
03d0  54000041  b.ne      +0x3d8
03d4  91000508  add       x8, x8, #0x1
03d8  17ffffeb  b         +0x384
03dc  d280000b  mov       x11, #0x0
03e0  eb0b00df  cmp       x6, x11
03e4  54000081  b.ne      +0x3f4
03e8  d2800025  mov       x5, #0x1
03ec  d2800026  mov       x6, #0x1
03f0  14000001  b         +0x3f4
03f4  14000001  b         +0x3f8
03f8  14000001  b         +0x3fc
03fc  14000001  b         +0x400
0400  14000001  b         +0x404
0404  aa0503e0  mov       x0, x5
0408  d65f03c0  ret
040c  d2800006  mov       x6, #0x0
0410  14000004  b         +0x420
0414  8b06004a  add       x10, x2, x6
0418  f82a7804  str       x4, [x0, x10, lsl #3]
041c  910004c6  add       x6, x6, #0x1
0420  eb0300df  cmp       x6, x3
0424  54ffff83  b.lo      +0x414
0428  aa0303e0  mov       x0, x3
042c  d65f03c0  ret

extents_resize8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000124c
0010  d63f03a0  blr       x29
0014  aa0003e8  mov       x8, x0
0018  aa0803e0  mov       x0, x8
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d102c3ff  sub       sp, sp, #0xb0
0038  f90003f3  str       x19, [sp]
003c  f90007f4  str       x20, [sp, #0x8]
0040  f9000bf5  str       x21, [sp, #0x10]
0044  f9000ff6  str       x22, [sp, #0x18]
0048  f90013fc  str       x28, [sp, #0x20]
004c  f90017fd  str       x29, [sp, #0x28]
0050  f9001bfe  str       x30, [sp, #0x30]
0054  1000125d  adr       x29, 0x1000014bc
0058  910183e9  add       x9, sp, #0x60
005c  d280000a  mov       x10, #0x0
0060  f82a7924  str       x4, [x9, x10, lsl #3]
0064  d280002a  mov       x10, #0x1
0068  f82a7925  str       x5, [x9, x10, lsl #3]
006c  d280004a  mov       x10, #0x2
0070  f82a7926  str       x6, [x9, x10, lsl #3]
0074  d280006a  mov       x10, #0x3
0078  f82a7927  str       x7, [x9, x10, lsl #3]
007c  d2800048  mov       x8, #0x2
0080  d280002a  mov       x10, #0x1
0084  f86a792c  ldr       x12, [x9, x10, lsl #3]
0088  aa0003f3  mov       x19, x0
008c  aa0103f4  mov       x20, x1
0090  aa0203f5  mov       x21, x2
0094  aa0303f6  mov       x22, x3
0098  aa0903fc  mov       x28, x9
009c  aa0c03e0  mov       x0, x12
00a0  aa0803e7  mov       x7, x8
00a4  d63f03a0  blr       x29
00a8  aa0003ea  mov       x10, x0
00ac  aa1303e0  mov       x0, x19
00b0  aa1403e1  mov       x1, x20
00b4  aa1503e2  mov       x2, x21
00b8  aa1603e3  mov       x3, x22
00bc  aa1c03e9  mov       x9, x28
00c0  aa0a03e4  mov       x4, x10
00c4  d280008a  mov       x10, #0x4
00c8  f82a7924  str       x4, [x9, x10, lsl #3]
00cc  d2800048  mov       x8, #0x2
00d0  d280006a  mov       x10, #0x3
00d4  f86a792c  ldr       x12, [x9, x10, lsl #3]
00d8  aa0003f3  mov       x19, x0
00dc  aa0103f4  mov       x20, x1
00e0  aa0203f5  mov       x21, x2
00e4  aa0303f6  mov       x22, x3
00e8  aa0903fc  mov       x28, x9
00ec  aa0c03e0  mov       x0, x12
00f0  aa0803e7  mov       x7, x8
00f4  d63f03a0  blr       x29
00f8  aa0003ea  mov       x10, x0
00fc  aa1303e0  mov       x0, x19
0100  aa1403e1  mov       x1, x20
0104  aa1503e2  mov       x2, x21
0108  aa1603e3  mov       x3, x22
010c  aa1c03e9  mov       x9, x28
0110  aa0a03e4  mov       x4, x10
0114  d28000aa  mov       x10, #0x5
0118  f82a7924  str       x4, [x9, x10, lsl #3]
011c  d2800028  mov       x8, #0x1
0120  d280000a  mov       x10, #0x0
0124  f86a792c  ldr       x12, [x9, x10, lsl #3]
0128  d280008a  mov       x10, #0x4
012c  f86a792d  ldr       x13, [x9, x10, lsl #3]
0130  d280004a  mov       x10, #0x2
0134  f86a792e  ldr       x14, [x9, x10, lsl #3]
0138  d28000aa  mov       x10, #0x5
013c  f86a792f  ldr       x15, [x9, x10, lsl #3]
0140  aa0203f5  mov       x21, x2
0144  aa0303f6  mov       x22, x3
0148  aa0903fc  mov       x28, x9
014c  aa0c03e2  mov       x2, x12
0150  aa0d03e3  mov       x3, x13
0154  aa0e03e4  mov       x4, x14
0158  aa0f03e5  mov       x5, x15
015c  aa0803e7  mov       x7, x8
0160  d63f03a0  blr       x29
0164  aa1503e2  mov       x2, x21
0168  aa1603e3  mov       x3, x22
016c  aa1c03e9  mov       x9, x28
0170  aa0003e4  mov       x4, x0
0174  d28000ca  mov       x10, #0x6
0178  f82a7924  str       x4, [x9, x10, lsl #3]
017c  d28000ca  mov       x10, #0x6
0180  f86a792a  ldr       x10, [x9, x10, lsl #3]
0184  d280000b  mov       x11, #0x0
0188  eb0b015f  cmp       x10, x11
018c  54000061  b.ne      +0x198
0190  d2800008  mov       x8, #0x0
0194  14000038  b         +0x274
0198  d28000ea  mov       x10, #0x7
019c  d280000b  mov       x11, #0x0
01a0  f86b792b  ldr       x11, [x9, x11, lsl #3]
01a4  d100056b  sub       x11, x11, #0x1
01a8  d37ae56b  lsl       x11, x11, #6
01ac  f82a792b  str       x11, [x9, x10, lsl #3]
01b0  d280010a  mov       x10, #0x8
01b4  d28000cb  mov       x11, #0x6
01b8  f86b792b  ldr       x11, [x9, x11, lsl #3]
01bc  d100056b  sub       x11, x11, #0x1
01c0  d37ae56b  lsl       x11, x11, #6
01c4  f82a792b  str       x11, [x9, x10, lsl #3]
01c8  d280006a  mov       x10, #0x3
01cc  f86a792a  ldr       x10, [x9, x10, lsl #3]
01d0  d280002b  mov       x11, #0x1
01d4  f86b792b  ldr       x11, [x9, x11, lsl #3]
01d8  eb0b015f  cmp       x10, x11
01dc  54000263  b.lo      +0x228
01e0  d2800008  mov       x8, #0x0
01e4  d28000ea  mov       x10, #0x7
01e8  f86a792c  ldr       x12, [x9, x10, lsl #3]
01ec  d280010a  mov       x10, #0x8
01f0  f86a792d  ldr       x13, [x9, x10, lsl #3]
01f4  d280002a  mov       x10, #0x1
01f8  f86a792e  ldr       x14, [x9, x10, lsl #3]
01fc  aa0903fc  mov       x28, x9
0200  aa0203e0  mov       x0, x2
0204  aa0303e1  mov       x1, x3
0208  aa0c03e2  mov       x2, x12
020c  aa0d03e3  mov       x3, x13
0210  aa0e03e4  mov       x4, x14
0214  aa0803e7  mov       x7, x8
0218  d63f03a0  blr       x29
021c  aa1c03e9  mov       x9, x28
0220  aa0003e4  mov       x4, x0
0224  14000012  b         +0x26c
0228  d2800008  mov       x8, #0x0
022c  d28000ea  mov       x10, #0x7
0230  f86a792c  ldr       x12, [x9, x10, lsl #3]
0234  d280010a  mov       x10, #0x8
0238  f86a792d  ldr       x13, [x9, x10, lsl #3]
023c  d280006a  mov       x10, #0x3
0240  f86a792e  ldr       x14, [x9, x10, lsl #3]
0244  aa0903fc  mov       x28, x9
0248  aa0203e0  mov       x0, x2
024c  aa0303e1  mov       x1, x3
0250  aa0c03e2  mov       x2, x12
0254  aa0d03e3  mov       x3, x13
0258  aa0e03e4  mov       x4, x14
025c  aa0803e7  mov       x7, x8
0260  d63f03a0  blr       x29
0264  aa1c03e9  mov       x9, x28
0268  aa0003e4  mov       x4, x0
026c  d28000ca  mov       x10, #0x6
0270  f86a7928  ldr       x8, [x9, x10, lsl #3]
0274  aa0803e0  mov       x0, x8
0278  f94003f3  ldr       x19, [sp]
027c  f94007f4  ldr       x20, [sp, #0x8]
0280  f9400bf5  ldr       x21, [sp, #0x10]
0284  f9400ff6  ldr       x22, [sp, #0x18]
0288  f94013fc  ldr       x28, [sp, #0x20]
028c  f94017fd  ldr       x29, [sp, #0x28]
0290  f9401bfe  ldr       x30, [sp, #0x30]
0294  9102c3ff  add       sp, sp, #0xb0
0298  d65f03c0  ret
029c  b4000067  cbz       x7, +0x2a8
02a0  d10004e7  sub       x7, x7, #0x1
02a4  14000002  b         +0x2ac
02a8  14000192  b         +0x8f0
02ac  b4000067  cbz       x7, +0x2b8
02b0  d10004e7  sub       x7, x7, #0x1
02b4  14000002  b         +0x2bc
02b8  1400000d  b         +0x2ec
02bc  14000001  b         +0x2c0
02c0  d280000b  mov       x11, #0x0
02c4  eb0b001f  cmp       x0, x11
02c8  54000061  b.ne      +0x2d4
02cc  d2800001  mov       x1, #0x0
02d0  14000005  b         +0x2e4
02d4  d280002a  mov       x10, #0x1
02d8  d100040b  sub       x11, x0, #0x1
02dc  d346fd6b  lsr       x11, x11, #6
02e0  8b0b0141  add       x1, x10, x11
02e4  aa0103e0  mov       x0, x1
02e8  d65f03c0  ret
02ec  d10203ff  sub       sp, sp, #0x80
02f0  f90003f3  str       x19, [sp]
02f4  f90007f4  str       x20, [sp, #0x8]
02f8  f9000bf5  str       x21, [sp, #0x10]
02fc  f9000ff6  str       x22, [sp, #0x18]
0300  f90013f8  str       x24, [sp, #0x20]
0304  f90017fa  str       x26, [sp, #0x28]
0308  f9001bfd  str       x29, [sp, #0x30]
030c  f9001ffe  str       x30, [sp, #0x38]
0310  1000109d  adr       x29, 0x100001740
0314  910183e7  add       x7, sp, #0x60
0318  d280000a  mov       x10, #0x0
031c  f86a780a  ldr       x10, [x0, x10, lsl #3]
0320  d29fffeb  mov       x11, #0xffff
0324  d282000c  mov       x12, #0x1000
0328  9b0c7d6b  mul       x11, x11, x12
032c  913ffd6b  add       x11, x11, #0xfff
0330  d374cd6b  lsl       x11, x11, #12
0334  913ffd6b  add       x11, x11, #0xfff
0338  d374cd6b  lsl       x11, x11, #12
033c  913ffd6b  add       x11, x11, #0xfff
0340  d374cd6b  lsl       x11, x11, #12
0344  913ffd6b  add       x11, x11, #0xfff
0348  eb0b015f  cmp       x10, x11
034c  54000061  b.ne      +0x358
0350  d2800006  mov       x6, #0x0
0354  14000068  b         +0x4f4
0358  d2800046  mov       x6, #0x2
035c  aa0003f3  mov       x19, x0
0360  aa0103f4  mov       x20, x1
0364  aa0203f5  mov       x21, x2
0368  aa0303f6  mov       x22, x3
036c  aa0503f8  mov       x24, x5
0370  aa0703fa  mov       x26, x7
0374  aa0603e7  mov       x7, x6
0378  d63f03a0  blr       x29
037c  aa0003ea  mov       x10, x0
0380  aa1303e0  mov       x0, x19
0384  aa1403e1  mov       x1, x20
0388  aa1503e2  mov       x2, x21
038c  aa1603e3  mov       x3, x22
0390  aa1803e5  mov       x5, x24
0394  aa1a03e7  mov       x7, x26
0398  aa0a03e8  mov       x8, x10
039c  d280000a  mov       x10, #0x0
03a0  f82a78e8  str       x8, [x7, x10, lsl #3]
03a4  d280000a  mov       x10, #0x0
03a8  f86a78ea  ldr       x10, [x7, x10, lsl #3]
03ac  d280000b  mov       x11, #0x0
03b0  eb0b015f  cmp       x10, x11
03b4  54000061  b.ne      +0x3c0
03b8  d2800006  mov       x6, #0x0
03bc  1400004e  b         +0x4f4
03c0  d280002a  mov       x10, #0x1
03c4  8b03004b  add       x11, x2, x3
03c8  f82a78eb  str       x11, [x7, x10, lsl #3]
03cc  d2800026  mov       x6, #0x1
03d0  d280002a  mov       x10, #0x1
03d4  f86a78e8  ldr       x8, [x7, x10, lsl #3]
03d8  aa0003f3  mov       x19, x0
03dc  aa0103f4  mov       x20, x1
03e0  aa0203f5  mov       x21, x2
03e4  aa0303f6  mov       x22, x3
03e8  aa0503f8  mov       x24, x5
03ec  aa0703fa  mov       x26, x7
03f0  aa0803e3  mov       x3, x8
03f4  aa1803e4  mov       x4, x24
03f8  aa0603e7  mov       x7, x6
03fc  d63f03a0  blr       x29
0400  aa0003ea  mov       x10, x0
0404  aa1303e0  mov       x0, x19
0408  aa1403e1  mov       x1, x20
040c  aa1503e2  mov       x2, x21
0410  aa1603e3  mov       x3, x22
0414  aa1803e5  mov       x5, x24
0418  aa1a03e7  mov       x7, x26
041c  aa0a03e8  mov       x8, x10
0420  d280004a  mov       x10, #0x2
0424  f82a78e8  str       x8, [x7, x10, lsl #3]
0428  d280004a  mov       x10, #0x2
042c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0430  d280000b  mov       x11, #0x0
0434  eb0b015f  cmp       x10, x11
0438  54000061  b.ne      +0x444
043c  d2800006  mov       x6, #0x0
0440  1400002d  b         +0x4f4
0444  d280006a  mov       x10, #0x3
0448  d280000b  mov       x11, #0x0
044c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0450  9100056b  add       x11, x11, #0x1
0454  f82a78eb  str       x11, [x7, x10, lsl #3]
0458  d2800006  mov       x6, #0x0
045c  d2800008  mov       x8, #0x0
0460  aa0003f3  mov       x19, x0
0464  aa0103f4  mov       x20, x1
0468  aa0503f8  mov       x24, x5
046c  aa0703fa  mov       x26, x7
0470  aa0803e4  mov       x4, x8
0474  aa0603e7  mov       x7, x6
0478  d63f03a0  blr       x29
047c  aa0003ea  mov       x10, x0
0480  aa1303e0  mov       x0, x19
0484  aa1403e1  mov       x1, x20
0488  aa1803e5  mov       x5, x24
048c  aa1a03e7  mov       x7, x26
0490  aa0a03e8  mov       x8, x10
0494  d2800006  mov       x6, #0x0
0498  d280004a  mov       x10, #0x2
049c  f86a78e8  ldr       x8, [x7, x10, lsl #3]
04a0  d280006a  mov       x10, #0x3
04a4  f86a78e9  ldr       x9, [x7, x10, lsl #3]
04a8  aa0003f3  mov       x19, x0
04ac  aa0103f4  mov       x20, x1
04b0  aa0703fa  mov       x26, x7
04b4  aa0803e2  mov       x2, x8
04b8  aa0503e3  mov       x3, x5
04bc  aa0903e4  mov       x4, x9
04c0  aa0603e7  mov       x7, x6
04c4  d63f03a0  blr       x29
04c8  aa0003ea  mov       x10, x0
04cc  aa1303e0  mov       x0, x19
04d0  aa1403e1  mov       x1, x20
04d4  aa1a03e7  mov       x7, x26
04d8  aa0a03e8  mov       x8, x10
04dc  d280000a  mov       x10, #0x0
04e0  d280006b  mov       x11, #0x3
04e4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
04e8  f82a780b  str       x11, [x0, x10, lsl #3]
04ec  d280004a  mov       x10, #0x2
04f0  f86a78e6  ldr       x6, [x7, x10, lsl #3]
04f4  aa0603e0  mov       x0, x6
04f8  f94003f3  ldr       x19, [sp]
04fc  f94007f4  ldr       x20, [sp, #0x8]
0500  f9400bf5  ldr       x21, [sp, #0x10]
0504  f9400ff6  ldr       x22, [sp, #0x18]
0508  f94013f8  ldr       x24, [sp, #0x20]
050c  f94017fa  ldr       x26, [sp, #0x28]
0510  f9401bfd  ldr       x29, [sp, #0x30]
0514  f9401ffe  ldr       x30, [sp, #0x38]
0518  910203ff  add       sp, sp, #0x80
051c  d65f03c0  ret
0520  b4000067  cbz       x7, +0x52c
0524  d10004e7  sub       x7, x7, #0x1
0528  14000002  b         +0x530
052c  140000e8  b         +0x8cc
0530  b4000067  cbz       x7, +0x53c
0534  d10004e7  sub       x7, x7, #0x1
0538  14000002  b         +0x540
053c  14000091  b         +0x780
0540  14000001  b         +0x544
0544  d2800005  mov       x5, #0x0
0548  d2800006  mov       x6, #0x0
054c  d280000b  mov       x11, #0x0
0550  eb0b005f  cmp       x2, x11
0554  9a9f17ea  cset      x10, eq
0558  d280000b  mov       x11, #0x0
055c  eb0b015f  cmp       x10, x11
0560  9a9f17ea  cset      x10, eq
0564  eb01005f  cmp       x2, x1
0568  9a9f27eb  cset      x11, lo
056c  d280000c  mov       x12, #0x0
0570  eb0c017f  cmp       x11, x12
0574  9a9f17eb  cset      x11, eq
0578  d280000c  mov       x12, #0x0
057c  eb0c017f  cmp       x11, x12
0580  9a9f17eb  cset      x11, eq
0584  8b0b014a  add       x10, x10, x11
0588  d280004b  mov       x11, #0x2
058c  eb0b015f  cmp       x10, x11
0590  9a9f17ea  cset      x10, eq
0594  d280000b  mov       x11, #0x0
0598  eb0b015f  cmp       x10, x11
059c  9a9f17ea  cset      x10, eq
05a0  d280000b  mov       x11, #0x0
05a4  eb0b015f  cmp       x10, x11
05a8  9a9f17ea  cset      x10, eq
05ac  d280000c  mov       x12, #0x0
05b0  eb0c007f  cmp       x3, x12
05b4  9a9f17eb  cset      x11, eq
05b8  d280000c  mov       x12, #0x0
05bc  eb0c017f  cmp       x11, x12
05c0  9a9f17eb  cset      x11, eq
05c4  8b0b014a  add       x10, x10, x11
05c8  d280004b  mov       x11, #0x2
05cc  eb0b015f  cmp       x10, x11
05d0  9a9f17ea  cset      x10, eq
05d4  d280000b  mov       x11, #0x0
05d8  eb0b015f  cmp       x10, x11
05dc  9a9f17ea  cset      x10, eq
05e0  d280000b  mov       x11, #0x0
05e4  eb0b015f  cmp       x10, x11
05e8  9a9f17ea  cset      x10, eq
05ec  d280000c  mov       x12, #0x0
05f0  eb0c009f  cmp       x4, x12
05f4  9a9f17eb  cset      x11, eq
05f8  d280000c  mov       x12, #0x0
05fc  eb0c017f  cmp       x11, x12
0600  9a9f17eb  cset      x11, eq
0604  8b0b014a  add       x10, x10, x11
0608  d280004b  mov       x11, #0x2
060c  eb0b015f  cmp       x10, x11
0610  9a9f17ea  cset      x10, eq
0614  d280000b  mov       x11, #0x0
0618  eb0b015f  cmp       x10, x11
061c  54000061  b.ne      +0x628
0620  d2800005  mov       x5, #0x0
0624  d2800026  mov       x6, #0x1
0628  d280000b  mov       x11, #0x0
062c  eb0b00df  cmp       x6, x11
0630  54000a41  b.ne      +0x778
0634  cb02002a  sub       x10, x1, x2
0638  eb03015f  cmp       x10, x3
063c  9a9f27ea  cset      x10, lo
0640  d280000b  mov       x11, #0x0
0644  eb0b015f  cmp       x10, x11
0648  9a9f17ea  cset      x10, eq
064c  d280000b  mov       x11, #0x0
0650  f86b780b  ldr       x11, [x0, x11, lsl #3]
0654  eb04017f  cmp       x11, x4
0658  9a9f27eb  cset      x11, lo
065c  d280000c  mov       x12, #0x0
0660  eb0c017f  cmp       x11, x12
0664  9a9f17eb  cset      x11, eq
0668  8b0b014a  add       x10, x10, x11
066c  d280004b  mov       x11, #0x2
0670  eb0b015f  cmp       x10, x11
0674  9a9f17ea  cset      x10, eq
0678  d280000b  mov       x11, #0x0
067c  eb0b015f  cmp       x10, x11
0680  54000061  b.ne      +0x68c
0684  d2800005  mov       x5, #0x0
0688  d2800026  mov       x6, #0x1
068c  d280000b  mov       x11, #0x0
0690  eb0b00df  cmp       x6, x11
0694  54000701  b.ne      +0x774
0698  d280002a  mov       x10, #0x1
069c  eb02015f  cmp       x10, x2
06a0  540000e2  b.hs      +0x6bc
06a4  d100044a  sub       x10, x2, #0x1
06a8  f86a780a  ldr       x10, [x0, x10, lsl #3]
06ac  eb04015f  cmp       x10, x4
06b0  54000061  b.ne      +0x6bc
06b4  d2800005  mov       x5, #0x0
06b8  d2800026  mov       x6, #0x1
06bc  d280000b  mov       x11, #0x0
06c0  eb0b00df  cmp       x6, x11
06c4  54000561  b.ne      +0x770
06c8  8b030047  add       x7, x2, x3
06cc  eb0100ff  cmp       x7, x1
06d0  540000c2  b.hs      +0x6e8
06d4  f867780a  ldr       x10, [x0, x7, lsl #3]
06d8  eb04015f  cmp       x10, x4
06dc  54000061  b.ne      +0x6e8
06e0  d2800005  mov       x5, #0x0
06e4  d2800026  mov       x6, #0x1
06e8  d280000b  mov       x11, #0x0
06ec  eb0b00df  cmp       x6, x11
06f0  540003e1  b.ne      +0x76c
06f4  aa0203e8  mov       x8, x2
06f8  d280000b  mov       x11, #0x0
06fc  eb0b00df  cmp       x6, x11
0700  9a9f17ea  cset      x10, eq
0704  eb07011f  cmp       x8, x7
0708  9a9f27eb  cset      x11, lo
070c  8b0b014a  add       x10, x10, x11
0710  d280004b  mov       x11, #0x2
0714  eb0b015f  cmp       x10, x11
0718  540001c1  b.ne      +0x750
071c  f868780a  ldr       x10, [x0, x8, lsl #3]
0720  eb04015f  cmp       x10, x4
0724  9a9f17ea  cset      x10, eq
0728  d280000b  mov       x11, #0x0
072c  eb0b015f  cmp       x10, x11
0730  54000061  b.ne      +0x73c
0734  d2800005  mov       x5, #0x0
0738  d2800026  mov       x6, #0x1
073c  d280000b  mov       x11, #0x0
0740  eb0b00df  cmp       x6, x11
0744  54000041  b.ne      +0x74c
0748  91000508  add       x8, x8, #0x1
074c  17ffffeb  b         +0x6f8
0750  d280000b  mov       x11, #0x0
0754  eb0b00df  cmp       x6, x11
0758  54000081  b.ne      +0x768
075c  d2800025  mov       x5, #0x1
0760  d2800026  mov       x6, #0x1
0764  14000001  b         +0x768
0768  14000001  b         +0x76c
076c  14000001  b         +0x770
0770  14000001  b         +0x774
0774  14000001  b         +0x778
0778  aa0503e0  mov       x0, x5
077c  d65f03c0  ret
0780  d10183ff  sub       sp, sp, #0x60
0784  f90003fd  str       x29, [sp]
0788  f90007fe  str       x30, [sp, #0x8]
078c  10000a1d  adr       x29, 0x100001aec
0790  d280000b  mov       x11, #0x0
0794  eb0b009f  cmp       x4, x11
0798  9a9f17ea  cset      x10, eq
079c  d280000b  mov       x11, #0x0
07a0  eb0b015f  cmp       x10, x11
07a4  9a9f17ea  cset      x10, eq
07a8  eb01009f  cmp       x4, x1
07ac  9a9f27eb  cset      x11, lo
07b0  d280000c  mov       x12, #0x0
07b4  eb0c017f  cmp       x11, x12
07b8  9a9f17eb  cset      x11, eq
07bc  d280000c  mov       x12, #0x0
07c0  eb0c017f  cmp       x11, x12
07c4  9a9f17eb  cset      x11, eq
07c8  8b0b014a  add       x10, x10, x11
07cc  d280004b  mov       x11, #0x2
07d0  eb0b015f  cmp       x10, x11
07d4  9a9f17ea  cset      x10, eq
07d8  d280000b  mov       x11, #0x0
07dc  eb0b015f  cmp       x10, x11
07e0  54000061  b.ne      +0x7ec
07e4  d2800005  mov       x5, #0x0
07e8  14000034  b         +0x8b8
07ec  d2800026  mov       x6, #0x1
07f0  d2800027  mov       x7, #0x1
07f4  eb0100df  cmp       x6, x1
07f8  9a9f27ea  cset      x10, lo
07fc  cb0700cb  sub       x11, x6, x7
0800  eb04017f  cmp       x11, x4
0804  9a9f27eb  cset      x11, lo
0808  8b0b014a  add       x10, x10, x11
080c  d280004b  mov       x11, #0x2
0810  eb0b015f  cmp       x10, x11
0814  54000461  b.ne      +0x8a0
0818  f866780a  ldr       x10, [x0, x6, lsl #3]
081c  d280000b  mov       x11, #0x0
0820  eb0b015f  cmp       x10, x11
0824  9a9f17ea  cset      x10, eq
0828  d280000b  mov       x11, #0x0
082c  eb0b015f  cmp       x10, x11
0830  9a9f17ea  cset      x10, eq
0834  eb0200df  cmp       x6, x2
0838  9a9f27eb  cset      x11, lo
083c  d280000c  mov       x12, #0x0
0840  eb0c017f  cmp       x11, x12
0844  9a9f17eb  cset      x11, eq
0848  eb0300df  cmp       x6, x3
084c  9a9f27ec  cset      x12, lo
0850  d280000d  mov       x13, #0x0
0854  eb0d019f  cmp       x12, x13
0858  9a9f17ec  cset      x12, eq
085c  d280000d  mov       x13, #0x0
0860  eb0d019f  cmp       x12, x13
0864  9a9f17ec  cset      x12, eq
0868  8b0c016b  add       x11, x11, x12
086c  d280004c  mov       x12, #0x2
0870  eb0c017f  cmp       x11, x12
0874  9a9f17eb  cset      x11, eq
0878  d280000c  mov       x12, #0x0
087c  eb0c017f  cmp       x11, x12
0880  9a9f17eb  cset      x11, eq
0884  8b0b014a  add       x10, x10, x11
0888  d280004b  mov       x11, #0x2
088c  eb0b015f  cmp       x10, x11
0890  54000041  b.ne      +0x898
0894  910004c7  add       x7, x6, #0x1
0898  910004c6  add       x6, x6, #0x1
089c  17ffffd6  b         +0x7f4
08a0  cb0700ca  sub       x10, x6, x7
08a4  eb04015f  cmp       x10, x4
08a8  54000061  b.ne      +0x8b4
08ac  aa0703e5  mov       x5, x7
08b0  14000002  b         +0x8b8
08b4  d2800005  mov       x5, #0x0
08b8  aa0503e0  mov       x0, x5
08bc  f94003fd  ldr       x29, [sp]
08c0  f94007fe  ldr       x30, [sp, #0x8]
08c4  910183ff  add       sp, sp, #0x60
08c8  d65f03c0  ret
08cc  d2800006  mov       x6, #0x0
08d0  14000004  b         +0x8e0
08d4  8b06004a  add       x10, x2, x6
08d8  f82a7804  str       x4, [x0, x10, lsl #3]
08dc  910004c6  add       x6, x6, #0x1
08e0  eb0300df  cmp       x6, x3
08e4  54ffff83  b.lo      +0x8d4
08e8  aa0303e0  mov       x0, x3
08ec  d65f03c0  ret
08f0  eb03005f  cmp       x2, x3
08f4  54000282  b.hs      +0x944
08f8  aa0403e7  mov       x7, x4
08fc  d280000a  mov       x10, #0x0
0900  eb07015f  cmp       x10, x7
0904  54000422  b.hs      +0x988
0908  d280010c  mov       x12, #0x8
090c  eb0c00ff  cmp       x7, x12
0910  540000e3  b.lo      +0x92c
0914  d10020e7  sub       x7, x7, #0x8
0918  8b07006a  add       x10, x3, x7
091c  8b07004b  add       x11, x2, x7
0920  f86b680b  ldr       x11, [x0, x11]
0924  f82a680b  str       x11, [x0, x10]
0928  17fffff5  b         +0x8fc
092c  d10004e7  sub       x7, x7, #0x1
0930  8b07006a  add       x10, x3, x7
0934  8b07004b  add       x11, x2, x7
0938  386b680b  ldrb      w11, [x0, x11]
093c  382a680b  strb      w11, [x0, x10]
0940  17ffffef  b         +0x8fc
0944  d2800008  mov       x8, #0x0
0948  eb04011f  cmp       x8, x4
094c  540001e2  b.hs      +0x988
0950  8b08006a  add       x10, x3, x8
0954  8b08004b  add       x11, x2, x8
0958  d280010c  mov       x12, #0x8
095c  cb08008d  sub       x13, x4, x8
0960  eb0c01bf  cmp       x13, x12
0964  540000a3  b.lo      +0x978
0968  f86b680b  ldr       x11, [x0, x11]
096c  f82a680b  str       x11, [x0, x10]
0970  91002108  add       x8, x8, #0x8
0974  17fffff5  b         +0x948
0978  386b680b  ldrb      w11, [x0, x11]
097c  382a680b  strb      w11, [x0, x10]
0980  91000508  add       x8, x8, #0x1
0984  17fffff1  b         +0x948
0988  aa0403e0  mov       x0, x4
098c  d65f03c0  ret
