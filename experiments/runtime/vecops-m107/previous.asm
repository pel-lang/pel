vectors_extend64:
0000  aa0203e5  mov       x5, x2
0004  aa0103e4  mov       x4, x1
0008  d2800061  mov       x1, #0x3
000c  d2800002  mov       x2, #0x0
0010  f8627802  ldr       x2, [x0, x2, lsl #3]
0014  d2800043  mov       x3, #0x2
0018  f8637803  ldr       x3, [x0, x3, lsl #3]
001c  d10183ff  sub       sp, sp, #0x60
0020  f90003f3  str       x19, [sp]
0024  f90007fa  str       x26, [sp, #0x8]
0028  f9000bfb  str       x27, [sp, #0x10]
002c  f9000ffd  str       x29, [sp, #0x18]
0030  f90013fe  str       x30, [sp, #0x20]
0034  1000043d  adr       x29, 0x100033c78
0038  aa0303e7  mov       x7, x3
003c  d280002a  mov       x10, #0x1
0040  f86a780a  ldr       x10, [x0, x10, lsl #3]
0044  aa0a03e8  mov       x8, x10
0048  aa0003f3  mov       x19, x0
004c  aa0703fa  mov       x26, x7
0050  aa0803fb  mov       x27, x8
0054  aa0203e0  mov       x0, x2
0058  aa1a03e1  mov       x1, x26
005c  aa1b03e2  mov       x2, x27
0060  aa0403e3  mov       x3, x4
0064  aa0503e4  mov       x4, x5
0068  d63f03a0  blr       x29
006c  aa0003ea  mov       x10, x0
0070  aa1303e0  mov       x0, x19
0074  aa1a03e7  mov       x7, x26
0078  aa1b03e8  mov       x8, x27
007c  aa0a03e9  mov       x9, x10
0080  aa0903ea  mov       x10, x9
0084  aa0903e8  mov       x8, x9
0088  d280002a  mov       x10, #0x1
008c  f82a7808  str       x8, [x0, x10, lsl #3]
0090  d280002a  mov       x10, #0x1
0094  f86a7806  ldr       x6, [x0, x10, lsl #3]
0098  aa0603e0  mov       x0, x6
009c  f94003f3  ldr       x19, [sp]
00a0  f94007fa  ldr       x26, [sp, #0x8]
00a4  f9400bfb  ldr       x27, [sp, #0x10]
00a8  f9400ffd  ldr       x29, [sp, #0x18]
00ac  f94013fe  ldr       x30, [sp, #0x20]
00b0  910183ff  add       sp, sp, #0x60
00b4  d65f03c0  ret
00b8  14000001  b         +0xbc
00bc  14000001  b         +0xc0
00c0  d10243ff  sub       sp, sp, #0x90
00c4  f90003f3  str       x19, [sp]
00c8  f90007f5  str       x21, [sp, #0x8]
00cc  f9000bf9  str       x25, [sp, #0x10]
00d0  f9000ffd  str       x29, [sp, #0x18]
00d4  f90013fe  str       x30, [sp, #0x20]
00d8  100008fd  adr       x29, 0x100033db4
00dc  910183e6  add       x6, sp, #0x60
00e0  d280000a  mov       x10, #0x0
00e4  f82a78c2  str       x2, [x6, x10, lsl #3]
00e8  d280002a  mov       x10, #0x1
00ec  f82a78c1  str       x1, [x6, x10, lsl #3]
00f0  d280004a  mov       x10, #0x2
00f4  d280000b  mov       x11, #0x0
00f8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00fc  f82a78cb  str       x11, [x6, x10, lsl #3]
0100  d280006a  mov       x10, #0x3
0104  f82a78c4  str       x4, [x6, x10, lsl #3]
0108  d280002a  mov       x10, #0x1
010c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0110  d280004b  mov       x11, #0x2
0114  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0118  cb0b014a  sub       x10, x10, x11
011c  d280006b  mov       x11, #0x3
0120  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0124  eb0b015f  cmp       x10, x11
0128  9a9f27ea  cset      x10, lo
012c  d280000b  mov       x11, #0x0
0130  eb0b015f  cmp       x10, x11
0134  540004c1  b.ne      +0x1cc
0138  d280008a  mov       x10, #0x4
013c  d280004b  mov       x11, #0x2
0140  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0144  f82a78cb  str       x11, [x6, x10, lsl #3]
0148  d280004a  mov       x10, #0x2
014c  d280004b  mov       x11, #0x2
0150  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0154  d280006c  mov       x12, #0x3
0158  f86c78cc  ldr       x12, [x6, x12, lsl #3]
015c  8b0c016b  add       x11, x11, x12
0160  f82a78cb  str       x11, [x6, x10, lsl #3]
0164  d280000d  mov       x13, #0x0
0168  d280004a  mov       x10, #0x2
016c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0170  d100014e  sub       x14, x10, #0x0
0174  d280008a  mov       x10, #0x4
0178  f86a78cf  ldr       x15, [x6, x10, lsl #3]
017c  d280006a  mov       x10, #0x3
0180  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0184  aa0003f3  mov       x19, x0
0188  aa0203f5  mov       x21, x2
018c  aa0603f9  mov       x25, x6
0190  aa0303e0  mov       x0, x3
0194  aa0403e1  mov       x1, x4
0198  aa0d03e2  mov       x2, x13
019c  aa1303e3  mov       x3, x19
01a0  aa0e03e4  mov       x4, x14
01a4  aa0f03e5  mov       x5, x15
01a8  aa1503e6  mov       x6, x21
01ac  d63f03a0  blr       x29
01b0  aa1903e6  mov       x6, x25
01b4  aa0003e2  mov       x2, x0
01b8  d28000aa  mov       x10, #0x5
01bc  f82a78c2  str       x2, [x6, x10, lsl #3]
01c0  d280004a  mov       x10, #0x2
01c4  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01c8  14000003  b         +0x1d4
01cc  d280004a  mov       x10, #0x2
01d0  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01d4  aa0503e0  mov       x0, x5
01d8  f94003f3  ldr       x19, [sp]
01dc  f94007f5  ldr       x21, [sp, #0x8]
01e0  f9400bf9  ldr       x25, [sp, #0x10]
01e4  f9400ffd  ldr       x29, [sp, #0x18]
01e8  f94013fe  ldr       x30, [sp, #0x20]
01ec  910243ff  add       sp, sp, #0x90
01f0  d65f03c0  ret
01f4  14000001  b         +0x1f8
01f8  14000001  b         +0x1fc
01fc  d10183ff  sub       sp, sp, #0x60
0200  f90003fd  str       x29, [sp]
0204  f90007fe  str       x30, [sp, #0x8]
0208  1000021d  adr       x29, 0x100033e08
020c  d2800008  mov       x8, #0x0
0210  eb06011f  cmp       x8, x6
0214  540000e2  b.hs      +0x230
0218  8b0800aa  add       x10, x5, x8
021c  8b08004b  add       x11, x2, x8
0220  f86b780b  ldr       x11, [x0, x11, lsl #3]
0224  f82a786b  str       x11, [x3, x10, lsl #3]
0228  91000508  add       x8, x8, #0x1
022c  17fffff9  b         +0x210
0230  aa0603e7  mov       x7, x6
0234  aa0703e0  mov       x0, x7
0238  f94003fd  ldr       x29, [sp]
023c  f94007fe  ldr       x30, [sp, #0x8]
0240  910183ff  add       sp, sp, #0x60
0244  d65f03c0  ret

vectors_extend8:
0000  aa0203e5  mov       x5, x2
0004  aa0103e4  mov       x4, x1
0008  d2800061  mov       x1, #0x3
000c  d2800002  mov       x2, #0x0
0010  f8627802  ldr       x2, [x0, x2, lsl #3]
0014  d2800043  mov       x3, #0x2
0018  f8637803  ldr       x3, [x0, x3, lsl #3]
001c  d10183ff  sub       sp, sp, #0x60
0020  f90003f3  str       x19, [sp]
0024  f90007fa  str       x26, [sp, #0x8]
0028  f9000bfb  str       x27, [sp, #0x10]
002c  f9000ffd  str       x29, [sp, #0x18]
0030  f90013fe  str       x30, [sp, #0x20]
0034  1000043d  adr       x29, 0x100033ec8
0038  aa0303e7  mov       x7, x3
003c  d280002a  mov       x10, #0x1
0040  f86a780a  ldr       x10, [x0, x10, lsl #3]
0044  aa0a03e8  mov       x8, x10
0048  aa0003f3  mov       x19, x0
004c  aa0703fa  mov       x26, x7
0050  aa0803fb  mov       x27, x8
0054  aa0203e0  mov       x0, x2
0058  aa1a03e1  mov       x1, x26
005c  aa1b03e2  mov       x2, x27
0060  aa0403e3  mov       x3, x4
0064  aa0503e4  mov       x4, x5
0068  d63f03a0  blr       x29
006c  aa0003ea  mov       x10, x0
0070  aa1303e0  mov       x0, x19
0074  aa1a03e7  mov       x7, x26
0078  aa1b03e8  mov       x8, x27
007c  aa0a03e9  mov       x9, x10
0080  aa0903ea  mov       x10, x9
0084  aa0903e8  mov       x8, x9
0088  d280002a  mov       x10, #0x1
008c  f82a7808  str       x8, [x0, x10, lsl #3]
0090  d280002a  mov       x10, #0x1
0094  f86a7806  ldr       x6, [x0, x10, lsl #3]
0098  aa0603e0  mov       x0, x6
009c  f94003f3  ldr       x19, [sp]
00a0  f94007fa  ldr       x26, [sp, #0x8]
00a4  f9400bfb  ldr       x27, [sp, #0x10]
00a8  f9400ffd  ldr       x29, [sp, #0x18]
00ac  f94013fe  ldr       x30, [sp, #0x20]
00b0  910183ff  add       sp, sp, #0x60
00b4  d65f03c0  ret
00b8  14000001  b         +0xbc
00bc  14000001  b         +0xc0
00c0  d10243ff  sub       sp, sp, #0x90
00c4  f90003f3  str       x19, [sp]
00c8  f90007f5  str       x21, [sp, #0x8]
00cc  f9000bf9  str       x25, [sp, #0x10]
00d0  f9000ffd  str       x29, [sp, #0x18]
00d4  f90013fe  str       x30, [sp, #0x20]
00d8  100008fd  adr       x29, 0x100034004
00dc  910183e6  add       x6, sp, #0x60
00e0  d280000a  mov       x10, #0x0
00e4  f82a78c2  str       x2, [x6, x10, lsl #3]
00e8  d280002a  mov       x10, #0x1
00ec  f82a78c1  str       x1, [x6, x10, lsl #3]
00f0  d280004a  mov       x10, #0x2
00f4  d280000b  mov       x11, #0x0
00f8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00fc  f82a78cb  str       x11, [x6, x10, lsl #3]
0100  d280006a  mov       x10, #0x3
0104  f82a78c4  str       x4, [x6, x10, lsl #3]
0108  d280002a  mov       x10, #0x1
010c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0110  d280004b  mov       x11, #0x2
0114  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0118  cb0b014a  sub       x10, x10, x11
011c  d280006b  mov       x11, #0x3
0120  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0124  eb0b015f  cmp       x10, x11
0128  9a9f27ea  cset      x10, lo
012c  d280000b  mov       x11, #0x0
0130  eb0b015f  cmp       x10, x11
0134  540004c1  b.ne      +0x1cc
0138  d280008a  mov       x10, #0x4
013c  d280004b  mov       x11, #0x2
0140  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0144  f82a78cb  str       x11, [x6, x10, lsl #3]
0148  d280004a  mov       x10, #0x2
014c  d280004b  mov       x11, #0x2
0150  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0154  d280006c  mov       x12, #0x3
0158  f86c78cc  ldr       x12, [x6, x12, lsl #3]
015c  8b0c016b  add       x11, x11, x12
0160  f82a78cb  str       x11, [x6, x10, lsl #3]
0164  d280000d  mov       x13, #0x0
0168  d280004a  mov       x10, #0x2
016c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0170  d100014e  sub       x14, x10, #0x0
0174  d280008a  mov       x10, #0x4
0178  f86a78cf  ldr       x15, [x6, x10, lsl #3]
017c  d280006a  mov       x10, #0x3
0180  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0184  aa0003f3  mov       x19, x0
0188  aa0203f5  mov       x21, x2
018c  aa0603f9  mov       x25, x6
0190  aa0303e0  mov       x0, x3
0194  aa0403e1  mov       x1, x4
0198  aa0d03e2  mov       x2, x13
019c  aa1303e3  mov       x3, x19
01a0  aa0e03e4  mov       x4, x14
01a4  aa0f03e5  mov       x5, x15
01a8  aa1503e6  mov       x6, x21
01ac  d63f03a0  blr       x29
01b0  aa1903e6  mov       x6, x25
01b4  aa0003e2  mov       x2, x0
01b8  d28000aa  mov       x10, #0x5
01bc  f82a78c2  str       x2, [x6, x10, lsl #3]
01c0  d280004a  mov       x10, #0x2
01c4  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01c8  14000003  b         +0x1d4
01cc  d280004a  mov       x10, #0x2
01d0  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01d4  aa0503e0  mov       x0, x5
01d8  f94003f3  ldr       x19, [sp]
01dc  f94007f5  ldr       x21, [sp, #0x8]
01e0  f9400bf9  ldr       x25, [sp, #0x10]
01e4  f9400ffd  ldr       x29, [sp, #0x18]
01e8  f94013fe  ldr       x30, [sp, #0x20]
01ec  910243ff  add       sp, sp, #0x90
01f0  d65f03c0  ret
01f4  14000001  b         +0x1f8
01f8  14000001  b         +0x1fc
01fc  d10183ff  sub       sp, sp, #0x60
0200  f90003fd  str       x29, [sp]
0204  f90007fe  str       x30, [sp, #0x8]
0208  1000021d  adr       x29, 0x100034058
020c  d2800008  mov       x8, #0x0
0210  eb06011f  cmp       x8, x6
0214  540000e2  b.hs      +0x230
0218  8b0800aa  add       x10, x5, x8
021c  8b08004b  add       x11, x2, x8
0220  386b680b  ldrb      w11, [x0, x11]
0224  382a686b  strb      w11, [x3, x10]
0228  91000508  add       x8, x8, #0x1
022c  17fffff9  b         +0x210
0230  aa0603e7  mov       x7, x6
0234  aa0703e0  mov       x0, x7
0238  f94003fd  ldr       x29, [sp]
023c  f94007fe  ldr       x30, [sp, #0x8]
0240  910183ff  add       sp, sp, #0x60
0244  d65f03c0  ret

vectors_insert64:
0000  aa0203e5  mov       x5, x2
0004  aa0103e4  mov       x4, x1
0008  d2800061  mov       x1, #0x3
000c  d2800002  mov       x2, #0x0
0010  f8627802  ldr       x2, [x0, x2, lsl #3]
0014  d2800043  mov       x3, #0x2
0018  f8637803  ldr       x3, [x0, x3, lsl #3]
001c  d10183ff  sub       sp, sp, #0x60
0020  f90003f3  str       x19, [sp]
0024  f90007fa  str       x26, [sp, #0x8]
0028  f9000bfb  str       x27, [sp, #0x10]
002c  f9000ffd  str       x29, [sp, #0x18]
0030  f90013fe  str       x30, [sp, #0x20]
0034  1000043d  adr       x29, 0x100034118
0038  aa0303e7  mov       x7, x3
003c  d280002a  mov       x10, #0x1
0040  f86a780a  ldr       x10, [x0, x10, lsl #3]
0044  aa0a03e8  mov       x8, x10
0048  aa0003f3  mov       x19, x0
004c  aa0703fa  mov       x26, x7
0050  aa0803fb  mov       x27, x8
0054  aa0203e0  mov       x0, x2
0058  aa1a03e1  mov       x1, x26
005c  aa1b03e2  mov       x2, x27
0060  aa0403e3  mov       x3, x4
0064  aa0503e4  mov       x4, x5
0068  d63f03a0  blr       x29
006c  aa0003ea  mov       x10, x0
0070  aa1303e0  mov       x0, x19
0074  aa1a03e7  mov       x7, x26
0078  aa1b03e8  mov       x8, x27
007c  aa0a03e9  mov       x9, x10
0080  aa0903ea  mov       x10, x9
0084  aa0903e8  mov       x8, x9
0088  d280002a  mov       x10, #0x1
008c  f82a7808  str       x8, [x0, x10, lsl #3]
0090  d280002a  mov       x10, #0x1
0094  f86a7806  ldr       x6, [x0, x10, lsl #3]
0098  aa0603e0  mov       x0, x6
009c  f94003f3  ldr       x19, [sp]
00a0  f94007fa  ldr       x26, [sp, #0x8]
00a4  f9400bfb  ldr       x27, [sp, #0x10]
00a8  f9400ffd  ldr       x29, [sp, #0x18]
00ac  f94013fe  ldr       x30, [sp, #0x20]
00b0  910183ff  add       sp, sp, #0x60
00b4  d65f03c0  ret
00b8  14000001  b         +0xbc
00bc  14000001  b         +0xc0
00c0  d10243ff  sub       sp, sp, #0x90
00c4  f90003f3  str       x19, [sp]
00c8  f90007f6  str       x22, [sp, #0x8]
00cc  f9000bf7  str       x23, [sp, #0x10]
00d0  f9000ff9  str       x25, [sp, #0x18]
00d4  f90013fd  str       x29, [sp, #0x20]
00d8  f90017fe  str       x30, [sp, #0x28]
00dc  100009bd  adr       x29, 0x100034270
00e0  910183e6  add       x6, sp, #0x60
00e4  d280000a  mov       x10, #0x0
00e8  f82a78c1  str       x1, [x6, x10, lsl #3]
00ec  d280002a  mov       x10, #0x1
00f0  aa0203eb  mov       x11, x2
00f4  f82a78c2  str       x2, [x6, x10, lsl #3]
00f8  d280004a  mov       x10, #0x2
00fc  d280002b  mov       x11, #0x1
0100  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0104  f82a78cb  str       x11, [x6, x10, lsl #3]
0108  d280004a  mov       x10, #0x2
010c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0110  eb03015f  cmp       x10, x3
0114  54000082  b.hs      +0x124
0118  d280002a  mov       x10, #0x1
011c  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0120  14000033  b         +0x1ec
0124  d280002a  mov       x10, #0x1
0128  f86a78ca  ldr       x10, [x6, x10, lsl #3]
012c  d280000b  mov       x11, #0x0
0130  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0134  eb0b015f  cmp       x10, x11
0138  54000562  b.hs      +0x1e4
013c  d280006a  mov       x10, #0x3
0140  f82a78c4  str       x4, [x6, x10, lsl #3]
0144  d280002a  mov       x10, #0x1
0148  d280002b  mov       x11, #0x1
014c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0150  d280002c  mov       x12, #0x1
0154  8b0c016b  add       x11, x11, x12
0158  f82a78cb  str       x11, [x6, x10, lsl #3]
015c  d280002a  mov       x10, #0x1
0160  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0164  d100054a  sub       x10, x10, #0x1
0168  d280006b  mov       x11, #0x3
016c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0170  f82a780b  str       x11, [x0, x10, lsl #3]
0174  d280004a  mov       x10, #0x2
0178  f86a78ca  ldr       x10, [x6, x10, lsl #3]
017c  9100054a  add       x10, x10, #0x1
0180  d1000147  sub       x7, x10, #0x0
0184  91000468  add       x8, x3, #0x1
0188  d280004a  mov       x10, #0x2
018c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0190  cb030149  sub       x9, x10, x3
0194  aa0003f3  mov       x19, x0
0198  aa0303f6  mov       x22, x3
019c  aa0403f7  mov       x23, x4
01a0  aa0603f9  mov       x25, x6
01a4  aa0703e1  mov       x1, x7
01a8  aa1603e2  mov       x2, x22
01ac  aa0803e3  mov       x3, x8
01b0  aa0903e4  mov       x4, x9
01b4  d63f03a0  blr       x29
01b8  aa0003ea  mov       x10, x0
01bc  aa1303e0  mov       x0, x19
01c0  aa1603e3  mov       x3, x22
01c4  aa1703e4  mov       x4, x23
01c8  aa1903e6  mov       x6, x25
01cc  aa0a03e7  mov       x7, x10
01d0  d280008a  mov       x10, #0x4
01d4  aa0703eb  mov       x11, x7
01d8  f82a78c7  str       x7, [x6, x10, lsl #3]
01dc  f8237804  str       x4, [x0, x3, lsl #3]
01e0  14000001  b         +0x1e4
01e4  d280002a  mov       x10, #0x1
01e8  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01ec  aa0503e0  mov       x0, x5
01f0  f94003f3  ldr       x19, [sp]
01f4  f94007f6  ldr       x22, [sp, #0x8]
01f8  f9400bf7  ldr       x23, [sp, #0x10]
01fc  f9400ff9  ldr       x25, [sp, #0x18]
0200  f94013fd  ldr       x29, [sp, #0x20]
0204  f94017fe  ldr       x30, [sp, #0x28]
0208  910243ff  add       sp, sp, #0x90
020c  d65f03c0  ret
0210  14000001  b         +0x214
0214  14000001  b         +0x218
0218  d10183ff  sub       sp, sp, #0x60
021c  f90003fd  str       x29, [sp]
0220  f90007fe  str       x30, [sp, #0x8]
0224  100003dd  adr       x29, 0x1000342fc
0228  eb03005f  cmp       x2, x3
022c  540001a2  b.hs      +0x260
0230  aa0403e6  mov       x6, x4
0234  d280000a  mov       x10, #0x0
0238  eb06015f  cmp       x10, x6
023c  540000e2  b.hs      +0x258
0240  d10004c6  sub       x6, x6, #0x1
0244  8b06006a  add       x10, x3, x6
0248  8b06004b  add       x11, x2, x6
024c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0250  f82a780b  str       x11, [x0, x10, lsl #3]
0254  17fffff8  b         +0x234
0258  aa0403e5  mov       x5, x4
025c  1400000b  b         +0x288
0260  d2800007  mov       x7, #0x0
0264  eb0400ff  cmp       x7, x4
0268  540000e2  b.hs      +0x284
026c  8b07006a  add       x10, x3, x7
0270  8b07004b  add       x11, x2, x7
0274  f86b780b  ldr       x11, [x0, x11, lsl #3]
0278  f82a780b  str       x11, [x0, x10, lsl #3]
027c  910004e7  add       x7, x7, #0x1
0280  17fffff9  b         +0x264
0284  aa0403e5  mov       x5, x4
0288  aa0503e0  mov       x0, x5
028c  f94003fd  ldr       x29, [sp]
0290  f94007fe  ldr       x30, [sp, #0x8]
0294  910183ff  add       sp, sp, #0x60
0298  d65f03c0  ret

vectors_insert8:
0000  aa0203e5  mov       x5, x2
0004  aa0103e4  mov       x4, x1
0008  d2800061  mov       x1, #0x3
000c  d2800002  mov       x2, #0x0
0010  f8627802  ldr       x2, [x0, x2, lsl #3]
0014  d2800043  mov       x3, #0x2
0018  f8637803  ldr       x3, [x0, x3, lsl #3]
001c  d10243ff  sub       sp, sp, #0x90
0020  f90003f3  str       x19, [sp]
0024  f90007fa  str       x26, [sp, #0x8]
0028  f9000bfd  str       x29, [sp, #0x10]
002c  f9000ffe  str       x30, [sp, #0x18]
0030  1000069d  adr       x29, 0x100034400
0034  910183e7  add       x7, sp, #0x60
0038  d280000a  mov       x10, #0x0
003c  f82a78e4  str       x4, [x7, x10, lsl #3]
0040  d280002a  mov       x10, #0x1
0044  f82a78e5  str       x5, [x7, x10, lsl #3]
0048  d280004a  mov       x10, #0x2
004c  f82a78e3  str       x3, [x7, x10, lsl #3]
0050  d280006a  mov       x10, #0x3
0054  d280002b  mov       x11, #0x1
0058  f86b780b  ldr       x11, [x0, x11, lsl #3]
005c  f82a78eb  str       x11, [x7, x10, lsl #3]
0060  d280004a  mov       x10, #0x2
0064  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0068  d100014d  sub       x13, x10, #0x0
006c  d280006a  mov       x10, #0x3
0070  f86a78ee  ldr       x14, [x7, x10, lsl #3]
0074  d280000a  mov       x10, #0x0
0078  f86a78ef  ldr       x15, [x7, x10, lsl #3]
007c  d280002a  mov       x10, #0x1
0080  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0084  d3401d44  ubfx      x4, x10, #0, #8
0088  aa0003f3  mov       x19, x0
008c  aa0703fa  mov       x26, x7
0090  aa0203e0  mov       x0, x2
0094  aa0d03e1  mov       x1, x13
0098  aa0e03e2  mov       x2, x14
009c  aa0f03e3  mov       x3, x15
00a0  d63f03a0  blr       x29
00a4  aa0003ea  mov       x10, x0
00a8  aa1303e0  mov       x0, x19
00ac  aa1a03e7  mov       x7, x26
00b0  aa0a03e4  mov       x4, x10
00b4  d280008a  mov       x10, #0x4
00b8  f82a78e4  str       x4, [x7, x10, lsl #3]
00bc  d280006a  mov       x10, #0x3
00c0  d280008b  mov       x11, #0x4
00c4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00c8  f82a78eb  str       x11, [x7, x10, lsl #3]
00cc  d280002a  mov       x10, #0x1
00d0  d280006b  mov       x11, #0x3
00d4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00d8  f82a780b  str       x11, [x0, x10, lsl #3]
00dc  d280002a  mov       x10, #0x1
00e0  f86a7806  ldr       x6, [x0, x10, lsl #3]
00e4  aa0603e0  mov       x0, x6
00e8  f94003f3  ldr       x19, [sp]
00ec  f94007fa  ldr       x26, [sp, #0x8]
00f0  f9400bfd  ldr       x29, [sp, #0x10]
00f4  f9400ffe  ldr       x30, [sp, #0x18]
00f8  910243ff  add       sp, sp, #0x90
00fc  d65f03c0  ret
0100  14000001  b         +0x104
0104  14000001  b         +0x108
0108  d10243ff  sub       sp, sp, #0x90
010c  f90003f3  str       x19, [sp]
0110  f90007f6  str       x22, [sp, #0x8]
0114  f9000bf7  str       x23, [sp, #0x10]
0118  f9000ff9  str       x25, [sp, #0x18]
011c  f90013fd  str       x29, [sp, #0x20]
0120  f90017fe  str       x30, [sp, #0x28]
0124  100009bd  adr       x29, 0x100034558
0128  910183e6  add       x6, sp, #0x60
012c  d280000a  mov       x10, #0x0
0130  f82a78c1  str       x1, [x6, x10, lsl #3]
0134  d280002a  mov       x10, #0x1
0138  aa0203eb  mov       x11, x2
013c  f82a78c2  str       x2, [x6, x10, lsl #3]
0140  d280004a  mov       x10, #0x2
0144  d280002b  mov       x11, #0x1
0148  f86b78cb  ldr       x11, [x6, x11, lsl #3]
014c  f82a78cb  str       x11, [x6, x10, lsl #3]
0150  d280004a  mov       x10, #0x2
0154  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0158  eb03015f  cmp       x10, x3
015c  54000082  b.hs      +0x16c
0160  d280002a  mov       x10, #0x1
0164  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0168  14000033  b         +0x234
016c  d280002a  mov       x10, #0x1
0170  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0174  d280000b  mov       x11, #0x0
0178  f86b78cb  ldr       x11, [x6, x11, lsl #3]
017c  eb0b015f  cmp       x10, x11
0180  54000562  b.hs      +0x22c
0184  d280006a  mov       x10, #0x3
0188  f82a78c4  str       x4, [x6, x10, lsl #3]
018c  d280002a  mov       x10, #0x1
0190  d280002b  mov       x11, #0x1
0194  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0198  d280002c  mov       x12, #0x1
019c  8b0c016b  add       x11, x11, x12
01a0  f82a78cb  str       x11, [x6, x10, lsl #3]
01a4  d280002a  mov       x10, #0x1
01a8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01ac  d100054a  sub       x10, x10, #0x1
01b0  d280006b  mov       x11, #0x3
01b4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01b8  382a680b  strb      w11, [x0, x10]
01bc  d280004a  mov       x10, #0x2
01c0  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01c4  9100054a  add       x10, x10, #0x1
01c8  d1000147  sub       x7, x10, #0x0
01cc  91000468  add       x8, x3, #0x1
01d0  d280004a  mov       x10, #0x2
01d4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01d8  cb030149  sub       x9, x10, x3
01dc  aa0003f3  mov       x19, x0
01e0  aa0303f6  mov       x22, x3
01e4  aa0403f7  mov       x23, x4
01e8  aa0603f9  mov       x25, x6
01ec  aa0703e1  mov       x1, x7
01f0  aa1603e2  mov       x2, x22
01f4  aa0803e3  mov       x3, x8
01f8  aa0903e4  mov       x4, x9
01fc  d63f03a0  blr       x29
0200  aa0003ea  mov       x10, x0
0204  aa1303e0  mov       x0, x19
0208  aa1603e3  mov       x3, x22
020c  aa1703e4  mov       x4, x23
0210  aa1903e6  mov       x6, x25
0214  aa0a03e7  mov       x7, x10
0218  d280008a  mov       x10, #0x4
021c  aa0703eb  mov       x11, x7
0220  f82a78c7  str       x7, [x6, x10, lsl #3]
0224  38236804  strb      w4, [x0, x3]
0228  14000001  b         +0x22c
022c  d280002a  mov       x10, #0x1
0230  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0234  aa0503e0  mov       x0, x5
0238  f94003f3  ldr       x19, [sp]
023c  f94007f6  ldr       x22, [sp, #0x8]
0240  f9400bf7  ldr       x23, [sp, #0x10]
0244  f9400ff9  ldr       x25, [sp, #0x18]
0248  f94013fd  ldr       x29, [sp, #0x20]
024c  f94017fe  ldr       x30, [sp, #0x28]
0250  910243ff  add       sp, sp, #0x90
0254  d65f03c0  ret
0258  14000001  b         +0x25c
025c  14000001  b         +0x260
0260  d10183ff  sub       sp, sp, #0x60
0264  f90003fd  str       x29, [sp]
0268  f90007fe  str       x30, [sp, #0x8]
026c  100003dd  adr       x29, 0x1000345e4
0270  eb03005f  cmp       x2, x3
0274  540001a2  b.hs      +0x2a8
0278  aa0403e6  mov       x6, x4
027c  d280000a  mov       x10, #0x0
0280  eb06015f  cmp       x10, x6
0284  540000e2  b.hs      +0x2a0
0288  d10004c6  sub       x6, x6, #0x1
028c  8b06006a  add       x10, x3, x6
0290  8b06004b  add       x11, x2, x6
0294  386b680b  ldrb      w11, [x0, x11]
0298  382a680b  strb      w11, [x0, x10]
029c  17fffff8  b         +0x27c
02a0  aa0403e5  mov       x5, x4
02a4  1400000b  b         +0x2d0
02a8  d2800007  mov       x7, #0x0
02ac  eb0400ff  cmp       x7, x4
02b0  540000e2  b.hs      +0x2cc
02b4  8b07006a  add       x10, x3, x7
02b8  8b07004b  add       x11, x2, x7
02bc  386b680b  ldrb      w11, [x0, x11]
02c0  382a680b  strb      w11, [x0, x10]
02c4  910004e7  add       x7, x7, #0x1
02c8  17fffff9  b         +0x2ac
02cc  aa0403e5  mov       x5, x4
02d0  aa0503e0  mov       x0, x5
02d4  f94003fd  ldr       x29, [sp]
02d8  f94007fe  ldr       x30, [sp, #0x8]
02dc  910183ff  add       sp, sp, #0x60
02e0  d65f03c0  ret

vectors_push64:
0000  aa0103e4  mov       x4, x1
0004  d2800061  mov       x1, #0x3
0008  d2800002  mov       x2, #0x0
000c  f8627802  ldr       x2, [x0, x2, lsl #3]
0010  d2800043  mov       x3, #0x2
0014  f8637803  ldr       x3, [x0, x3, lsl #3]
0018  d10183ff  sub       sp, sp, #0x60
001c  f90003f3  str       x19, [sp]
0020  f90007f9  str       x25, [sp, #0x8]
0024  f9000bfa  str       x26, [sp, #0x10]
0028  f9000ffd  str       x29, [sp, #0x18]
002c  f90013fe  str       x30, [sp, #0x20]
0030  1000041d  adr       x29, 0x1000346a0
0034  aa0303e6  mov       x6, x3
0038  d280002a  mov       x10, #0x1
003c  f86a780a  ldr       x10, [x0, x10, lsl #3]
0040  aa0a03e7  mov       x7, x10
0044  aa0003f3  mov       x19, x0
0048  aa0603f9  mov       x25, x6
004c  aa0703fa  mov       x26, x7
0050  aa0203e0  mov       x0, x2
0054  aa1903e1  mov       x1, x25
0058  aa1a03e2  mov       x2, x26
005c  aa0403e3  mov       x3, x4
0060  d63f03a0  blr       x29
0064  aa0003ea  mov       x10, x0
0068  aa1303e0  mov       x0, x19
006c  aa1903e6  mov       x6, x25
0070  aa1a03e7  mov       x7, x26
0074  aa0a03e8  mov       x8, x10
0078  aa0803ea  mov       x10, x8
007c  aa0803e7  mov       x7, x8
0080  d280002a  mov       x10, #0x1
0084  f82a7807  str       x7, [x0, x10, lsl #3]
0088  d280002a  mov       x10, #0x1
008c  f86a7805  ldr       x5, [x0, x10, lsl #3]
0090  aa0503e0  mov       x0, x5
0094  f94003f3  ldr       x19, [sp]
0098  f94007f9  ldr       x25, [sp, #0x8]
009c  f9400bfa  ldr       x26, [sp, #0x10]
00a0  f9400ffd  ldr       x29, [sp, #0x18]
00a4  f94013fe  ldr       x30, [sp, #0x20]
00a8  910183ff  add       sp, sp, #0x60
00ac  d65f03c0  ret
00b0  14000001  b         +0xb4
00b4  14000001  b         +0xb8
00b8  d10183ff  sub       sp, sp, #0x60
00bc  f90003fd  str       x29, [sp]
00c0  f90007fe  str       x30, [sp, #0x8]
00c4  1000029d  adr       x29, 0x100034704
00c8  aa0103e5  mov       x5, x1
00cc  aa0203ea  mov       x10, x2
00d0  aa0203e6  mov       x6, x2
00d4  eb0500df  cmp       x6, x5
00d8  54000122  b.hs      +0xfc
00dc  aa0303e7  mov       x7, x3
00e0  d280002b  mov       x11, #0x1
00e4  8b0b00ca  add       x10, x6, x11
00e8  aa0a03e6  mov       x6, x10
00ec  d10004ca  sub       x10, x6, #0x1
00f0  f82a7807  str       x7, [x0, x10, lsl #3]
00f4  aa0603e4  mov       x4, x6
00f8  14000002  b         +0x100
00fc  aa0603e4  mov       x4, x6
0100  aa0403e0  mov       x0, x4
0104  f94003fd  ldr       x29, [sp]
0108  f94007fe  ldr       x30, [sp, #0x8]
010c  910183ff  add       sp, sp, #0x60
0110  d65f03c0  ret

vectors_push8:
0000  aa0103e4  mov       x4, x1
0004  d2800061  mov       x1, #0x3
0008  d2800002  mov       x2, #0x0
000c  f8627802  ldr       x2, [x0, x2, lsl #3]
0010  d2800043  mov       x3, #0x2
0014  f8637803  ldr       x3, [x0, x3, lsl #3]
0018  d10183ff  sub       sp, sp, #0x60
001c  f90003f3  str       x19, [sp]
0020  f90007f9  str       x25, [sp, #0x8]
0024  f9000bfa  str       x26, [sp, #0x10]
0028  f9000ffd  str       x29, [sp, #0x18]
002c  f90013fe  str       x30, [sp, #0x20]
0030  1000043d  adr       x29, 0x1000347c4
0034  aa0303e6  mov       x6, x3
0038  d280002a  mov       x10, #0x1
003c  f86a780a  ldr       x10, [x0, x10, lsl #3]
0040  aa0a03e7  mov       x7, x10
0044  d3401c89  ubfx      x9, x4, #0, #8
0048  aa0003f3  mov       x19, x0
004c  aa0603f9  mov       x25, x6
0050  aa0703fa  mov       x26, x7
0054  aa0203e0  mov       x0, x2
0058  aa1903e1  mov       x1, x25
005c  aa1a03e2  mov       x2, x26
0060  aa0903e3  mov       x3, x9
0064  d63f03a0  blr       x29
0068  aa0003ea  mov       x10, x0
006c  aa1303e0  mov       x0, x19
0070  aa1903e6  mov       x6, x25
0074  aa1a03e7  mov       x7, x26
0078  aa0a03e8  mov       x8, x10
007c  aa0803ea  mov       x10, x8
0080  aa0803e7  mov       x7, x8
0084  d280002a  mov       x10, #0x1
0088  f82a7807  str       x7, [x0, x10, lsl #3]
008c  d280002a  mov       x10, #0x1
0090  f86a7805  ldr       x5, [x0, x10, lsl #3]
0094  aa0503e0  mov       x0, x5
0098  f94003f3  ldr       x19, [sp]
009c  f94007f9  ldr       x25, [sp, #0x8]
00a0  f9400bfa  ldr       x26, [sp, #0x10]
00a4  f9400ffd  ldr       x29, [sp, #0x18]
00a8  f94013fe  ldr       x30, [sp, #0x20]
00ac  910183ff  add       sp, sp, #0x60
00b0  d65f03c0  ret
00b4  14000001  b         +0xb8
00b8  14000001  b         +0xbc
00bc  d10183ff  sub       sp, sp, #0x60
00c0  f90003fd  str       x29, [sp]
00c4  f90007fe  str       x30, [sp, #0x8]
00c8  1000029d  adr       x29, 0x100034828
00cc  aa0103e5  mov       x5, x1
00d0  aa0203ea  mov       x10, x2
00d4  aa0203e6  mov       x6, x2
00d8  eb0500df  cmp       x6, x5
00dc  54000122  b.hs      +0x100
00e0  aa0303e7  mov       x7, x3
00e4  d280002b  mov       x11, #0x1
00e8  8b0b00ca  add       x10, x6, x11
00ec  aa0a03e6  mov       x6, x10
00f0  d10004ca  sub       x10, x6, #0x1
00f4  382a6807  strb      w7, [x0, x10]
00f8  aa0603e4  mov       x4, x6
00fc  14000002  b         +0x104
0100  aa0603e4  mov       x4, x6
0104  aa0403e0  mov       x0, x4
0108  f94003fd  ldr       x29, [sp]
010c  f94007fe  ldr       x30, [sp, #0x8]
0110  910183ff  add       sp, sp, #0x60
0114  d65f03c0  ret

vectors_remove64:
0000  aa0303e6  mov       x6, x3
0004  aa0203e5  mov       x5, x2
0008  aa0103e4  mov       x4, x1
000c  d2800061  mov       x1, #0x3
0010  d2800002  mov       x2, #0x0
0014  f8627802  ldr       x2, [x0, x2, lsl #3]
0018  d2800043  mov       x3, #0x2
001c  f8637803  ldr       x3, [x0, x3, lsl #3]
0020  d10203ff  sub       sp, sp, #0x80
0024  f90003f3  str       x19, [sp]
0028  f90007fb  str       x27, [sp, #0x8]
002c  f9000bfd  str       x29, [sp, #0x10]
0030  f9000ffe  str       x30, [sp, #0x18]
0034  1000063d  adr       x29, 0x100034928
0038  910183e8  add       x8, sp, #0x60
003c  d280000a  mov       x10, #0x0
0040  f82a7904  str       x4, [x8, x10, lsl #3]
0044  d280002a  mov       x10, #0x1
0048  f82a7903  str       x3, [x8, x10, lsl #3]
004c  d280004a  mov       x10, #0x2
0050  d280002b  mov       x11, #0x1
0054  f86b780b  ldr       x11, [x0, x11, lsl #3]
0058  f82a790b  str       x11, [x8, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  f86a790a  ldr       x10, [x8, x10, lsl #3]
0064  d100014d  sub       x13, x10, #0x0
0068  d280004a  mov       x10, #0x2
006c  f86a790e  ldr       x14, [x8, x10, lsl #3]
0070  d280000a  mov       x10, #0x0
0074  f86a790f  ldr       x15, [x8, x10, lsl #3]
0078  aa0003f3  mov       x19, x0
007c  aa0803fb  mov       x27, x8
0080  aa0203e0  mov       x0, x2
0084  aa0d03e1  mov       x1, x13
0088  aa0e03e2  mov       x2, x14
008c  aa0f03e3  mov       x3, x15
0090  aa0503e4  mov       x4, x5
0094  aa0603e5  mov       x5, x6
0098  d63f03a0  blr       x29
009c  aa0003ea  mov       x10, x0
00a0  aa1303e0  mov       x0, x19
00a4  aa1b03e8  mov       x8, x27
00a8  aa0a03e4  mov       x4, x10
00ac  d280006a  mov       x10, #0x3
00b0  f82a7904  str       x4, [x8, x10, lsl #3]
00b4  d280004a  mov       x10, #0x2
00b8  d280006b  mov       x11, #0x3
00bc  f86b790b  ldr       x11, [x8, x11, lsl #3]
00c0  f82a790b  str       x11, [x8, x10, lsl #3]
00c4  d280002a  mov       x10, #0x1
00c8  d280004b  mov       x11, #0x2
00cc  f86b790b  ldr       x11, [x8, x11, lsl #3]
00d0  f82a780b  str       x11, [x0, x10, lsl #3]
00d4  d280002a  mov       x10, #0x1
00d8  f86a7807  ldr       x7, [x0, x10, lsl #3]
00dc  aa0703e0  mov       x0, x7
00e0  f94003f3  ldr       x19, [sp]
00e4  f94007fb  ldr       x27, [sp, #0x8]
00e8  f9400bfd  ldr       x29, [sp, #0x10]
00ec  f9400ffe  ldr       x30, [sp, #0x18]
00f0  910203ff  add       sp, sp, #0x80
00f4  d65f03c0  ret
00f8  14000001  b         +0xfc
00fc  14000001  b         +0x100
0100  d10283ff  sub       sp, sp, #0xa0
0104  f90003f5  str       x21, [sp]
0108  f90007fa  str       x26, [sp, #0x8]
010c  f9000bfd  str       x29, [sp, #0x10]
0110  f9000ffe  str       x30, [sp, #0x18]
0114  10000b5d  adr       x29, 0x100034aac
0118  910183e7  add       x7, sp, #0x60
011c  d280000a  mov       x10, #0x0
0120  f82a78e2  str       x2, [x7, x10, lsl #3]
0124  d280002a  mov       x10, #0x1
0128  f82a78e3  str       x3, [x7, x10, lsl #3]
012c  d280004a  mov       x10, #0x2
0130  f82a78e1  str       x1, [x7, x10, lsl #3]
0134  d280006a  mov       x10, #0x3
0138  d280000b  mov       x11, #0x0
013c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0140  f82a78eb  str       x11, [x7, x10, lsl #3]
0144  d280008a  mov       x10, #0x4
0148  d280006b  mov       x11, #0x3
014c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0150  f82a78eb  str       x11, [x7, x10, lsl #3]
0154  d280002a  mov       x10, #0x1
0158  f86a78ea  ldr       x10, [x7, x10, lsl #3]
015c  d280008b  mov       x11, #0x4
0160  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0164  eb0b015f  cmp       x10, x11
0168  9a9f27ea  cset      x10, lo
016c  d280000b  mov       x11, #0x0
0170  eb0b015f  cmp       x10, x11
0174  9a9f17ea  cset      x10, eq
0178  b400008a  cbz       x10, +0x188
017c  d280006a  mov       x10, #0x3
0180  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0184  14000037  b         +0x260
0188  d280000a  mov       x10, #0x0
018c  d280002b  mov       x11, #0x1
0190  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0194  f86b780b  ldr       x11, [x0, x11, lsl #3]
0198  f82a788b  str       x11, [x4, x10, lsl #3]
019c  d280008a  mov       x10, #0x4
01a0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01a4  d100014d  sub       x13, x10, #0x0
01a8  d280002a  mov       x10, #0x1
01ac  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01b0  9100054e  add       x14, x10, #0x1
01b4  d280002a  mov       x10, #0x1
01b8  f86a78ef  ldr       x15, [x7, x10, lsl #3]
01bc  d280008a  mov       x10, #0x4
01c0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01c4  d280002b  mov       x11, #0x1
01c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01cc  9100056b  add       x11, x11, #0x1
01d0  cb0b0142  sub       x2, x10, x11
01d4  aa0203f5  mov       x21, x2
01d8  aa0703fa  mov       x26, x7
01dc  aa0d03e1  mov       x1, x13
01e0  aa0e03e2  mov       x2, x14
01e4  aa0f03e3  mov       x3, x15
01e8  aa1503e4  mov       x4, x21
01ec  d63f03a0  blr       x29
01f0  aa1a03e7  mov       x7, x26
01f4  aa0003e2  mov       x2, x0
01f8  d28000aa  mov       x10, #0x5
01fc  f82a78e2  str       x2, [x7, x10, lsl #3]
0200  d28000ca  mov       x10, #0x6
0204  d280008b  mov       x11, #0x4
0208  f86b78eb  ldr       x11, [x7, x11, lsl #3]
020c  d280002c  mov       x12, #0x1
0210  cb0c016b  sub       x11, x11, x12
0214  f82a78eb  str       x11, [x7, x10, lsl #3]
0218  d280006a  mov       x10, #0x3
021c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0220  d28000cb  mov       x11, #0x6
0224  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0228  eb0b015f  cmp       x10, x11
022c  9a9f27ea  cset      x10, lo
0230  d280000b  mov       x11, #0x0
0234  eb0b015f  cmp       x10, x11
0238  54000101  b.ne      +0x258
023c  d280006a  mov       x10, #0x3
0240  d28000cb  mov       x11, #0x6
0244  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0248  f82a78eb  str       x11, [x7, x10, lsl #3]
024c  d280006a  mov       x10, #0x3
0250  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0254  14000003  b         +0x260
0258  d280006a  mov       x10, #0x3
025c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0260  aa0603e0  mov       x0, x6
0264  f94003f5  ldr       x21, [sp]
0268  f94007fa  ldr       x26, [sp, #0x8]
026c  f9400bfd  ldr       x29, [sp, #0x10]
0270  f9400ffe  ldr       x30, [sp, #0x18]
0274  910283ff  add       sp, sp, #0xa0
0278  d65f03c0  ret
027c  14000001  b         +0x280
0280  14000001  b         +0x284
0284  d10183ff  sub       sp, sp, #0x60
0288  f90003fd  str       x29, [sp]
028c  f90007fe  str       x30, [sp, #0x8]
0290  100003dd  adr       x29, 0x100034b38
0294  eb03005f  cmp       x2, x3
0298  540001a2  b.hs      +0x2cc
029c  aa0403e6  mov       x6, x4
02a0  d280000a  mov       x10, #0x0
02a4  eb06015f  cmp       x10, x6
02a8  540000e2  b.hs      +0x2c4
02ac  d10004c6  sub       x6, x6, #0x1
02b0  8b06006a  add       x10, x3, x6
02b4  8b06004b  add       x11, x2, x6
02b8  f86b780b  ldr       x11, [x0, x11, lsl #3]
02bc  f82a780b  str       x11, [x0, x10, lsl #3]
02c0  17fffff8  b         +0x2a0
02c4  aa0403e5  mov       x5, x4
02c8  1400000b  b         +0x2f4
02cc  d2800007  mov       x7, #0x0
02d0  eb0400ff  cmp       x7, x4
02d4  540000e2  b.hs      +0x2f0
02d8  8b07006a  add       x10, x3, x7
02dc  8b07004b  add       x11, x2, x7
02e0  f86b780b  ldr       x11, [x0, x11, lsl #3]
02e4  f82a780b  str       x11, [x0, x10, lsl #3]
02e8  910004e7  add       x7, x7, #0x1
02ec  17fffff9  b         +0x2d0
02f0  aa0403e5  mov       x5, x4
02f4  aa0503e0  mov       x0, x5
02f8  f94003fd  ldr       x29, [sp]
02fc  f94007fe  ldr       x30, [sp, #0x8]
0300  910183ff  add       sp, sp, #0x60
0304  d65f03c0  ret

vectors_remove8:
0000  aa0303e6  mov       x6, x3
0004  aa0203e5  mov       x5, x2
0008  aa0103e4  mov       x4, x1
000c  d2800061  mov       x1, #0x3
0010  d2800002  mov       x2, #0x0
0014  f8627802  ldr       x2, [x0, x2, lsl #3]
0018  d2800043  mov       x3, #0x2
001c  f8637803  ldr       x3, [x0, x3, lsl #3]
0020  d10203ff  sub       sp, sp, #0x80
0024  f90003f3  str       x19, [sp]
0028  f90007fb  str       x27, [sp, #0x8]
002c  f9000bfd  str       x29, [sp, #0x10]
0030  f9000ffe  str       x30, [sp, #0x18]
0034  1000063d  adr       x29, 0x100034c38
0038  910183e8  add       x8, sp, #0x60
003c  d280000a  mov       x10, #0x0
0040  f82a7904  str       x4, [x8, x10, lsl #3]
0044  d280002a  mov       x10, #0x1
0048  f82a7903  str       x3, [x8, x10, lsl #3]
004c  d280004a  mov       x10, #0x2
0050  d280002b  mov       x11, #0x1
0054  f86b780b  ldr       x11, [x0, x11, lsl #3]
0058  f82a790b  str       x11, [x8, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  f86a790a  ldr       x10, [x8, x10, lsl #3]
0064  d100014d  sub       x13, x10, #0x0
0068  d280004a  mov       x10, #0x2
006c  f86a790e  ldr       x14, [x8, x10, lsl #3]
0070  d280000a  mov       x10, #0x0
0074  f86a790f  ldr       x15, [x8, x10, lsl #3]
0078  aa0003f3  mov       x19, x0
007c  aa0803fb  mov       x27, x8
0080  aa0203e0  mov       x0, x2
0084  aa0d03e1  mov       x1, x13
0088  aa0e03e2  mov       x2, x14
008c  aa0f03e3  mov       x3, x15
0090  aa0503e4  mov       x4, x5
0094  aa0603e5  mov       x5, x6
0098  d63f03a0  blr       x29
009c  aa0003ea  mov       x10, x0
00a0  aa1303e0  mov       x0, x19
00a4  aa1b03e8  mov       x8, x27
00a8  aa0a03e4  mov       x4, x10
00ac  d280006a  mov       x10, #0x3
00b0  f82a7904  str       x4, [x8, x10, lsl #3]
00b4  d280004a  mov       x10, #0x2
00b8  d280006b  mov       x11, #0x3
00bc  f86b790b  ldr       x11, [x8, x11, lsl #3]
00c0  f82a790b  str       x11, [x8, x10, lsl #3]
00c4  d280002a  mov       x10, #0x1
00c8  d280004b  mov       x11, #0x2
00cc  f86b790b  ldr       x11, [x8, x11, lsl #3]
00d0  f82a780b  str       x11, [x0, x10, lsl #3]
00d4  d280002a  mov       x10, #0x1
00d8  f86a7807  ldr       x7, [x0, x10, lsl #3]
00dc  aa0703e0  mov       x0, x7
00e0  f94003f3  ldr       x19, [sp]
00e4  f94007fb  ldr       x27, [sp, #0x8]
00e8  f9400bfd  ldr       x29, [sp, #0x10]
00ec  f9400ffe  ldr       x30, [sp, #0x18]
00f0  910203ff  add       sp, sp, #0x80
00f4  d65f03c0  ret
00f8  14000001  b         +0xfc
00fc  14000001  b         +0x100
0100  d10283ff  sub       sp, sp, #0xa0
0104  f90003f5  str       x21, [sp]
0108  f90007fa  str       x26, [sp, #0x8]
010c  f9000bfd  str       x29, [sp, #0x10]
0110  f9000ffe  str       x30, [sp, #0x18]
0114  10000b5d  adr       x29, 0x100034dbc
0118  910183e7  add       x7, sp, #0x60
011c  d280000a  mov       x10, #0x0
0120  f82a78e2  str       x2, [x7, x10, lsl #3]
0124  d280002a  mov       x10, #0x1
0128  f82a78e3  str       x3, [x7, x10, lsl #3]
012c  d280004a  mov       x10, #0x2
0130  f82a78e1  str       x1, [x7, x10, lsl #3]
0134  d280006a  mov       x10, #0x3
0138  d280000b  mov       x11, #0x0
013c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0140  f82a78eb  str       x11, [x7, x10, lsl #3]
0144  d280008a  mov       x10, #0x4
0148  d280006b  mov       x11, #0x3
014c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0150  f82a78eb  str       x11, [x7, x10, lsl #3]
0154  d280002a  mov       x10, #0x1
0158  f86a78ea  ldr       x10, [x7, x10, lsl #3]
015c  d280008b  mov       x11, #0x4
0160  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0164  eb0b015f  cmp       x10, x11
0168  9a9f27ea  cset      x10, lo
016c  d280000b  mov       x11, #0x0
0170  eb0b015f  cmp       x10, x11
0174  9a9f17ea  cset      x10, eq
0178  b400008a  cbz       x10, +0x188
017c  d280006a  mov       x10, #0x3
0180  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0184  14000037  b         +0x260
0188  d280000a  mov       x10, #0x0
018c  d280002b  mov       x11, #0x1
0190  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0194  386b680b  ldrb      w11, [x0, x11]
0198  382a688b  strb      w11, [x4, x10]
019c  d280008a  mov       x10, #0x4
01a0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01a4  d100014d  sub       x13, x10, #0x0
01a8  d280002a  mov       x10, #0x1
01ac  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01b0  9100054e  add       x14, x10, #0x1
01b4  d280002a  mov       x10, #0x1
01b8  f86a78ef  ldr       x15, [x7, x10, lsl #3]
01bc  d280008a  mov       x10, #0x4
01c0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01c4  d280002b  mov       x11, #0x1
01c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01cc  9100056b  add       x11, x11, #0x1
01d0  cb0b0142  sub       x2, x10, x11
01d4  aa0203f5  mov       x21, x2
01d8  aa0703fa  mov       x26, x7
01dc  aa0d03e1  mov       x1, x13
01e0  aa0e03e2  mov       x2, x14
01e4  aa0f03e3  mov       x3, x15
01e8  aa1503e4  mov       x4, x21
01ec  d63f03a0  blr       x29
01f0  aa1a03e7  mov       x7, x26
01f4  aa0003e2  mov       x2, x0
01f8  d28000aa  mov       x10, #0x5
01fc  f82a78e2  str       x2, [x7, x10, lsl #3]
0200  d28000ca  mov       x10, #0x6
0204  d280008b  mov       x11, #0x4
0208  f86b78eb  ldr       x11, [x7, x11, lsl #3]
020c  d280002c  mov       x12, #0x1
0210  cb0c016b  sub       x11, x11, x12
0214  f82a78eb  str       x11, [x7, x10, lsl #3]
0218  d280006a  mov       x10, #0x3
021c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0220  d28000cb  mov       x11, #0x6
0224  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0228  eb0b015f  cmp       x10, x11
022c  9a9f27ea  cset      x10, lo
0230  d280000b  mov       x11, #0x0
0234  eb0b015f  cmp       x10, x11
0238  54000101  b.ne      +0x258
023c  d280006a  mov       x10, #0x3
0240  d28000cb  mov       x11, #0x6
0244  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0248  f82a78eb  str       x11, [x7, x10, lsl #3]
024c  d280006a  mov       x10, #0x3
0250  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0254  14000003  b         +0x260
0258  d280006a  mov       x10, #0x3
025c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0260  aa0603e0  mov       x0, x6
0264  f94003f5  ldr       x21, [sp]
0268  f94007fa  ldr       x26, [sp, #0x8]
026c  f9400bfd  ldr       x29, [sp, #0x10]
0270  f9400ffe  ldr       x30, [sp, #0x18]
0274  910283ff  add       sp, sp, #0xa0
0278  d65f03c0  ret
027c  14000001  b         +0x280
0280  14000001  b         +0x284
0284  d10183ff  sub       sp, sp, #0x60
0288  f90003fd  str       x29, [sp]
028c  f90007fe  str       x30, [sp, #0x8]
0290  100003dd  adr       x29, 0x100034e48
0294  eb03005f  cmp       x2, x3
0298  540001a2  b.hs      +0x2cc
029c  aa0403e6  mov       x6, x4
02a0  d280000a  mov       x10, #0x0
02a4  eb06015f  cmp       x10, x6
02a8  540000e2  b.hs      +0x2c4
02ac  d10004c6  sub       x6, x6, #0x1
02b0  8b06006a  add       x10, x3, x6
02b4  8b06004b  add       x11, x2, x6
02b8  386b680b  ldrb      w11, [x0, x11]
02bc  382a680b  strb      w11, [x0, x10]
02c0  17fffff8  b         +0x2a0
02c4  aa0403e5  mov       x5, x4
02c8  1400000b  b         +0x2f4
02cc  d2800007  mov       x7, #0x0
02d0  eb0400ff  cmp       x7, x4
02d4  540000e2  b.hs      +0x2f0
02d8  8b07006a  add       x10, x3, x7
02dc  8b07004b  add       x11, x2, x7
02e0  386b680b  ldrb      w11, [x0, x11]
02e4  382a680b  strb      w11, [x0, x10]
02e8  910004e7  add       x7, x7, #0x1
02ec  17fffff9  b         +0x2d0
02f0  aa0403e5  mov       x5, x4
02f4  aa0503e0  mov       x0, x5
02f8  f94003fd  ldr       x29, [sp]
02fc  f94007fe  ldr       x30, [sp, #0x8]
0300  910183ff  add       sp, sp, #0x60
0304  d65f03c0  ret
