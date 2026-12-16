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
0034  100003fd  adr       x29, 0x100033c70
0038  aa0303e7  mov       x7, x3
003c  d280002a  mov       x10, #0x1
0040  f86a7808  ldr       x8, [x0, x10, lsl #3]
0044  aa0003f3  mov       x19, x0
0048  aa0703fa  mov       x26, x7
004c  aa0803fb  mov       x27, x8
0050  aa0203e0  mov       x0, x2
0054  aa1a03e1  mov       x1, x26
0058  aa1b03e2  mov       x2, x27
005c  aa0403e3  mov       x3, x4
0060  aa0503e4  mov       x4, x5
0064  d63f03a0  blr       x29
0068  aa0003ea  mov       x10, x0
006c  aa1303e0  mov       x0, x19
0070  aa1a03e7  mov       x7, x26
0074  aa1b03e8  mov       x8, x27
0078  aa0a03e9  mov       x9, x10
007c  aa0903e8  mov       x8, x9
0080  d280002a  mov       x10, #0x1
0084  f82a7808  str       x8, [x0, x10, lsl #3]
0088  d280002a  mov       x10, #0x1
008c  f86a7806  ldr       x6, [x0, x10, lsl #3]
0090  aa0603e0  mov       x0, x6
0094  f94003f3  ldr       x19, [sp]
0098  f94007fa  ldr       x26, [sp, #0x8]
009c  f9400bfb  ldr       x27, [sp, #0x10]
00a0  f9400ffd  ldr       x29, [sp, #0x18]
00a4  f94013fe  ldr       x30, [sp, #0x20]
00a8  910183ff  add       sp, sp, #0x60
00ac  d65f03c0  ret
00b0  14000001  b         +0xb4
00b4  14000001  b         +0xb8
00b8  d10243ff  sub       sp, sp, #0x90
00bc  f90003f3  str       x19, [sp]
00c0  f90007f5  str       x21, [sp, #0x8]
00c4  f9000bf9  str       x25, [sp, #0x10]
00c8  f9000ffd  str       x29, [sp, #0x18]
00cc  f90013fe  str       x30, [sp, #0x20]
00d0  1000089d  adr       x29, 0x100033da0
00d4  910183e6  add       x6, sp, #0x60
00d8  d280000a  mov       x10, #0x0
00dc  f82a78c2  str       x2, [x6, x10, lsl #3]
00e0  d280002a  mov       x10, #0x1
00e4  f82a78c1  str       x1, [x6, x10, lsl #3]
00e8  d280004a  mov       x10, #0x2
00ec  d280000b  mov       x11, #0x0
00f0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f4  f82a78cb  str       x11, [x6, x10, lsl #3]
00f8  d280006a  mov       x10, #0x3
00fc  f82a78c4  str       x4, [x6, x10, lsl #3]
0100  d280002a  mov       x10, #0x1
0104  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0108  d280004b  mov       x11, #0x2
010c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0110  cb0b014a  sub       x10, x10, x11
0114  d280006b  mov       x11, #0x3
0118  f86b78cb  ldr       x11, [x6, x11, lsl #3]
011c  eb0b015f  cmp       x10, x11
0120  540004c3  b.lo      +0x1b8
0124  d280008a  mov       x10, #0x4
0128  d280004b  mov       x11, #0x2
012c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0130  f82a78cb  str       x11, [x6, x10, lsl #3]
0134  d280004a  mov       x10, #0x2
0138  d280004b  mov       x11, #0x2
013c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0140  d280006c  mov       x12, #0x3
0144  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0148  8b0c016b  add       x11, x11, x12
014c  f82a78cb  str       x11, [x6, x10, lsl #3]
0150  d280000d  mov       x13, #0x0
0154  d280004a  mov       x10, #0x2
0158  f86a78ca  ldr       x10, [x6, x10, lsl #3]
015c  d100014e  sub       x14, x10, #0x0
0160  d280008a  mov       x10, #0x4
0164  f86a78cf  ldr       x15, [x6, x10, lsl #3]
0168  d280006a  mov       x10, #0x3
016c  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0170  aa0003f3  mov       x19, x0
0174  aa0203f5  mov       x21, x2
0178  aa0603f9  mov       x25, x6
017c  aa0303e0  mov       x0, x3
0180  aa0403e1  mov       x1, x4
0184  aa0d03e2  mov       x2, x13
0188  aa1303e3  mov       x3, x19
018c  aa0e03e4  mov       x4, x14
0190  aa0f03e5  mov       x5, x15
0194  aa1503e6  mov       x6, x21
0198  d63f03a0  blr       x29
019c  aa1903e6  mov       x6, x25
01a0  aa0003e2  mov       x2, x0
01a4  d28000aa  mov       x10, #0x5
01a8  f82a78c2  str       x2, [x6, x10, lsl #3]
01ac  d280004a  mov       x10, #0x2
01b0  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01b4  14000003  b         +0x1c0
01b8  d280004a  mov       x10, #0x2
01bc  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01c0  aa0503e0  mov       x0, x5
01c4  f94003f3  ldr       x19, [sp]
01c8  f94007f5  ldr       x21, [sp, #0x8]
01cc  f9400bf9  ldr       x25, [sp, #0x10]
01d0  f9400ffd  ldr       x29, [sp, #0x18]
01d4  f94013fe  ldr       x30, [sp, #0x20]
01d8  910243ff  add       sp, sp, #0x90
01dc  d65f03c0  ret
01e0  14000001  b         +0x1e4
01e4  14000001  b         +0x1e8
01e8  d2800008  mov       x8, #0x0
01ec  eb06011f  cmp       x8, x6
01f0  54000222  b.hs      +0x234
01f4  8b0800aa  add       x10, x5, x8
01f8  8b08004b  add       x11, x2, x8
01fc  d280004c  mov       x12, #0x2
0200  cb0800cd  sub       x13, x6, x8
0204  eb0c01bf  cmp       x13, x12
0208  540000e3  b.lo      +0x224
020c  8b0b0c0c  add       x12, x0, x11, lsl #3
0210  a940358b  ldp       x11, x13, [x12]
0214  8b0a0c6c  add       x12, x3, x10, lsl #3
0218  a900358b  stp       x11, x13, [x12]
021c  91000908  add       x8, x8, #0x2
0220  17fffff3  b         +0x1ec
0224  f86b780b  ldr       x11, [x0, x11, lsl #3]
0228  f82a786b  str       x11, [x3, x10, lsl #3]
022c  91000508  add       x8, x8, #0x1
0230  17ffffef  b         +0x1ec
0234  aa0603e0  mov       x0, x6
0238  d65f03c0  ret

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
0034  100003fd  adr       x29, 0x100033eb0
0038  aa0303e7  mov       x7, x3
003c  d280002a  mov       x10, #0x1
0040  f86a7808  ldr       x8, [x0, x10, lsl #3]
0044  aa0003f3  mov       x19, x0
0048  aa0703fa  mov       x26, x7
004c  aa0803fb  mov       x27, x8
0050  aa0203e0  mov       x0, x2
0054  aa1a03e1  mov       x1, x26
0058  aa1b03e2  mov       x2, x27
005c  aa0403e3  mov       x3, x4
0060  aa0503e4  mov       x4, x5
0064  d63f03a0  blr       x29
0068  aa0003ea  mov       x10, x0
006c  aa1303e0  mov       x0, x19
0070  aa1a03e7  mov       x7, x26
0074  aa1b03e8  mov       x8, x27
0078  aa0a03e9  mov       x9, x10
007c  aa0903e8  mov       x8, x9
0080  d280002a  mov       x10, #0x1
0084  f82a7808  str       x8, [x0, x10, lsl #3]
0088  d280002a  mov       x10, #0x1
008c  f86a7806  ldr       x6, [x0, x10, lsl #3]
0090  aa0603e0  mov       x0, x6
0094  f94003f3  ldr       x19, [sp]
0098  f94007fa  ldr       x26, [sp, #0x8]
009c  f9400bfb  ldr       x27, [sp, #0x10]
00a0  f9400ffd  ldr       x29, [sp, #0x18]
00a4  f94013fe  ldr       x30, [sp, #0x20]
00a8  910183ff  add       sp, sp, #0x60
00ac  d65f03c0  ret
00b0  14000001  b         +0xb4
00b4  14000001  b         +0xb8
00b8  d10243ff  sub       sp, sp, #0x90
00bc  f90003f3  str       x19, [sp]
00c0  f90007f5  str       x21, [sp, #0x8]
00c4  f9000bf9  str       x25, [sp, #0x10]
00c8  f9000ffd  str       x29, [sp, #0x18]
00cc  f90013fe  str       x30, [sp, #0x20]
00d0  1000089d  adr       x29, 0x100033fe0
00d4  910183e6  add       x6, sp, #0x60
00d8  d280000a  mov       x10, #0x0
00dc  f82a78c2  str       x2, [x6, x10, lsl #3]
00e0  d280002a  mov       x10, #0x1
00e4  f82a78c1  str       x1, [x6, x10, lsl #3]
00e8  d280004a  mov       x10, #0x2
00ec  d280000b  mov       x11, #0x0
00f0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f4  f82a78cb  str       x11, [x6, x10, lsl #3]
00f8  d280006a  mov       x10, #0x3
00fc  f82a78c4  str       x4, [x6, x10, lsl #3]
0100  d280002a  mov       x10, #0x1
0104  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0108  d280004b  mov       x11, #0x2
010c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0110  cb0b014a  sub       x10, x10, x11
0114  d280006b  mov       x11, #0x3
0118  f86b78cb  ldr       x11, [x6, x11, lsl #3]
011c  eb0b015f  cmp       x10, x11
0120  540004c3  b.lo      +0x1b8
0124  d280008a  mov       x10, #0x4
0128  d280004b  mov       x11, #0x2
012c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0130  f82a78cb  str       x11, [x6, x10, lsl #3]
0134  d280004a  mov       x10, #0x2
0138  d280004b  mov       x11, #0x2
013c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0140  d280006c  mov       x12, #0x3
0144  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0148  8b0c016b  add       x11, x11, x12
014c  f82a78cb  str       x11, [x6, x10, lsl #3]
0150  d280000d  mov       x13, #0x0
0154  d280004a  mov       x10, #0x2
0158  f86a78ca  ldr       x10, [x6, x10, lsl #3]
015c  d100014e  sub       x14, x10, #0x0
0160  d280008a  mov       x10, #0x4
0164  f86a78cf  ldr       x15, [x6, x10, lsl #3]
0168  d280006a  mov       x10, #0x3
016c  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0170  aa0003f3  mov       x19, x0
0174  aa0203f5  mov       x21, x2
0178  aa0603f9  mov       x25, x6
017c  aa0303e0  mov       x0, x3
0180  aa0403e1  mov       x1, x4
0184  aa0d03e2  mov       x2, x13
0188  aa1303e3  mov       x3, x19
018c  aa0e03e4  mov       x4, x14
0190  aa0f03e5  mov       x5, x15
0194  aa1503e6  mov       x6, x21
0198  d63f03a0  blr       x29
019c  aa1903e6  mov       x6, x25
01a0  aa0003e2  mov       x2, x0
01a4  d28000aa  mov       x10, #0x5
01a8  f82a78c2  str       x2, [x6, x10, lsl #3]
01ac  d280004a  mov       x10, #0x2
01b0  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01b4  14000003  b         +0x1c0
01b8  d280004a  mov       x10, #0x2
01bc  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01c0  aa0503e0  mov       x0, x5
01c4  f94003f3  ldr       x19, [sp]
01c8  f94007f5  ldr       x21, [sp, #0x8]
01cc  f9400bf9  ldr       x25, [sp, #0x10]
01d0  f9400ffd  ldr       x29, [sp, #0x18]
01d4  f94013fe  ldr       x30, [sp, #0x20]
01d8  910243ff  add       sp, sp, #0x90
01dc  d65f03c0  ret
01e0  14000001  b         +0x1e4
01e4  14000001  b         +0x1e8
01e8  d2800008  mov       x8, #0x0
01ec  eb06011f  cmp       x8, x6
01f0  540001e2  b.hs      +0x22c
01f4  8b0800aa  add       x10, x5, x8
01f8  8b08004b  add       x11, x2, x8
01fc  d280010c  mov       x12, #0x8
0200  cb0800cd  sub       x13, x6, x8
0204  eb0c01bf  cmp       x13, x12
0208  540000a3  b.lo      +0x21c
020c  f86b680b  ldr       x11, [x0, x11]
0210  f82a686b  str       x11, [x3, x10]
0214  91002108  add       x8, x8, #0x8
0218  17fffff5  b         +0x1ec
021c  386b680b  ldrb      w11, [x0, x11]
0220  382a686b  strb      w11, [x3, x10]
0224  91000508  add       x8, x8, #0x1
0228  17fffff1  b         +0x1ec
022c  aa0603e0  mov       x0, x6
0230  d65f03c0  ret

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
0034  100003fd  adr       x29, 0x1000340f0
0038  aa0303e7  mov       x7, x3
003c  d280002a  mov       x10, #0x1
0040  f86a7808  ldr       x8, [x0, x10, lsl #3]
0044  aa0003f3  mov       x19, x0
0048  aa0703fa  mov       x26, x7
004c  aa0803fb  mov       x27, x8
0050  aa0203e0  mov       x0, x2
0054  aa1a03e1  mov       x1, x26
0058  aa1b03e2  mov       x2, x27
005c  aa0403e3  mov       x3, x4
0060  aa0503e4  mov       x4, x5
0064  d63f03a0  blr       x29
0068  aa0003ea  mov       x10, x0
006c  aa1303e0  mov       x0, x19
0070  aa1a03e7  mov       x7, x26
0074  aa1b03e8  mov       x8, x27
0078  aa0a03e9  mov       x9, x10
007c  aa0903e8  mov       x8, x9
0080  d280002a  mov       x10, #0x1
0084  f82a7808  str       x8, [x0, x10, lsl #3]
0088  d280002a  mov       x10, #0x1
008c  f86a7806  ldr       x6, [x0, x10, lsl #3]
0090  aa0603e0  mov       x0, x6
0094  f94003f3  ldr       x19, [sp]
0098  f94007fa  ldr       x26, [sp, #0x8]
009c  f9400bfb  ldr       x27, [sp, #0x10]
00a0  f9400ffd  ldr       x29, [sp, #0x18]
00a4  f94013fe  ldr       x30, [sp, #0x20]
00a8  910183ff  add       sp, sp, #0x60
00ac  d65f03c0  ret
00b0  14000001  b         +0xb4
00b4  14000001  b         +0xb8
00b8  d10243ff  sub       sp, sp, #0x90
00bc  f90003f3  str       x19, [sp]
00c0  f90007f6  str       x22, [sp, #0x8]
00c4  f9000bf7  str       x23, [sp, #0x10]
00c8  f9000ff9  str       x25, [sp, #0x18]
00cc  f90013fd  str       x29, [sp, #0x20]
00d0  f90017fe  str       x30, [sp, #0x28]
00d4  100008dd  adr       x29, 0x10003422c
00d8  910183e6  add       x6, sp, #0x60
00dc  d280000a  mov       x10, #0x0
00e0  f82a78c1  str       x1, [x6, x10, lsl #3]
00e4  d280002a  mov       x10, #0x1
00e8  f82a78c2  str       x2, [x6, x10, lsl #3]
00ec  d280004a  mov       x10, #0x2
00f0  d280002b  mov       x11, #0x1
00f4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f8  f82a78cb  str       x11, [x6, x10, lsl #3]
00fc  d280004a  mov       x10, #0x2
0100  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0104  eb03015f  cmp       x10, x3
0108  54000082  b.hs      +0x118
010c  d280002a  mov       x10, #0x1
0110  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0114  1400002d  b         +0x1c8
0118  d280002a  mov       x10, #0x1
011c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0120  d280000b  mov       x11, #0x0
0124  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0128  eb0b015f  cmp       x10, x11
012c  540004a2  b.hs      +0x1c0
0130  d280002a  mov       x10, #0x1
0134  d280002b  mov       x11, #0x1
0138  f86b78cb  ldr       x11, [x6, x11, lsl #3]
013c  9100056b  add       x11, x11, #0x1
0140  f82a78cb  str       x11, [x6, x10, lsl #3]
0144  d280002a  mov       x10, #0x1
0148  f86a78ca  ldr       x10, [x6, x10, lsl #3]
014c  d100054a  sub       x10, x10, #0x1
0150  f82a7804  str       x4, [x0, x10, lsl #3]
0154  d280004a  mov       x10, #0x2
0158  f86a78ca  ldr       x10, [x6, x10, lsl #3]
015c  9100054a  add       x10, x10, #0x1
0160  d1000147  sub       x7, x10, #0x0
0164  91000468  add       x8, x3, #0x1
0168  d280004a  mov       x10, #0x2
016c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0170  cb030149  sub       x9, x10, x3
0174  aa0003f3  mov       x19, x0
0178  aa0303f6  mov       x22, x3
017c  aa0403f7  mov       x23, x4
0180  aa0603f9  mov       x25, x6
0184  aa0703e1  mov       x1, x7
0188  aa1603e2  mov       x2, x22
018c  aa0803e3  mov       x3, x8
0190  aa0903e4  mov       x4, x9
0194  d63f03a0  blr       x29
0198  aa0003ea  mov       x10, x0
019c  aa1303e0  mov       x0, x19
01a0  aa1603e3  mov       x3, x22
01a4  aa1703e4  mov       x4, x23
01a8  aa1903e6  mov       x6, x25
01ac  aa0a03e7  mov       x7, x10
01b0  d280006a  mov       x10, #0x3
01b4  f82a78c7  str       x7, [x6, x10, lsl #3]
01b8  f8237804  str       x4, [x0, x3, lsl #3]
01bc  14000001  b         +0x1c0
01c0  d280002a  mov       x10, #0x1
01c4  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01c8  aa0503e0  mov       x0, x5
01cc  f94003f3  ldr       x19, [sp]
01d0  f94007f6  ldr       x22, [sp, #0x8]
01d4  f9400bf7  ldr       x23, [sp, #0x10]
01d8  f9400ff9  ldr       x25, [sp, #0x18]
01dc  f94013fd  ldr       x29, [sp, #0x20]
01e0  f94017fe  ldr       x30, [sp, #0x28]
01e4  910243ff  add       sp, sp, #0x90
01e8  d65f03c0  ret
01ec  14000001  b         +0x1f0
01f0  14000001  b         +0x1f4
01f4  eb03005f  cmp       x2, x3
01f8  54000162  b.hs      +0x224
01fc  aa0403e7  mov       x7, x4
0200  d280000a  mov       x10, #0x0
0204  eb07015f  cmp       x10, x7
0208  54000202  b.hs      +0x248
020c  d10004e7  sub       x7, x7, #0x1
0210  8b07006a  add       x10, x3, x7
0214  8b07004b  add       x11, x2, x7
0218  f86b780b  ldr       x11, [x0, x11, lsl #3]
021c  f82a780b  str       x11, [x0, x10, lsl #3]
0220  17fffff8  b         +0x200
0224  d2800008  mov       x8, #0x0
0228  eb04011f  cmp       x8, x4
022c  540000e2  b.hs      +0x248
0230  8b08006a  add       x10, x3, x8
0234  8b08004b  add       x11, x2, x8
0238  f86b780b  ldr       x11, [x0, x11, lsl #3]
023c  f82a780b  str       x11, [x0, x10, lsl #3]
0240  91000508  add       x8, x8, #0x1
0244  17fffff9  b         +0x228
0248  aa0403e0  mov       x0, x4
024c  d65f03c0  ret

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
0030  1000069d  adr       x29, 0x100034390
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
0124  100008dd  adr       x29, 0x1000344cc
0128  910183e6  add       x6, sp, #0x60
012c  d280000a  mov       x10, #0x0
0130  f82a78c1  str       x1, [x6, x10, lsl #3]
0134  d280002a  mov       x10, #0x1
0138  f82a78c2  str       x2, [x6, x10, lsl #3]
013c  d280004a  mov       x10, #0x2
0140  d280002b  mov       x11, #0x1
0144  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0148  f82a78cb  str       x11, [x6, x10, lsl #3]
014c  d280004a  mov       x10, #0x2
0150  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0154  eb03015f  cmp       x10, x3
0158  54000082  b.hs      +0x168
015c  d280002a  mov       x10, #0x1
0160  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0164  1400002d  b         +0x218
0168  d280002a  mov       x10, #0x1
016c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0170  d280000b  mov       x11, #0x0
0174  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0178  eb0b015f  cmp       x10, x11
017c  540004a2  b.hs      +0x210
0180  d280002a  mov       x10, #0x1
0184  d280002b  mov       x11, #0x1
0188  f86b78cb  ldr       x11, [x6, x11, lsl #3]
018c  9100056b  add       x11, x11, #0x1
0190  f82a78cb  str       x11, [x6, x10, lsl #3]
0194  d280002a  mov       x10, #0x1
0198  f86a78ca  ldr       x10, [x6, x10, lsl #3]
019c  d100054a  sub       x10, x10, #0x1
01a0  382a6804  strb      w4, [x0, x10]
01a4  d280004a  mov       x10, #0x2
01a8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01ac  9100054a  add       x10, x10, #0x1
01b0  d1000147  sub       x7, x10, #0x0
01b4  91000468  add       x8, x3, #0x1
01b8  d280004a  mov       x10, #0x2
01bc  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01c0  cb030149  sub       x9, x10, x3
01c4  aa0003f3  mov       x19, x0
01c8  aa0303f6  mov       x22, x3
01cc  aa0403f7  mov       x23, x4
01d0  aa0603f9  mov       x25, x6
01d4  aa0703e1  mov       x1, x7
01d8  aa1603e2  mov       x2, x22
01dc  aa0803e3  mov       x3, x8
01e0  aa0903e4  mov       x4, x9
01e4  d63f03a0  blr       x29
01e8  aa0003ea  mov       x10, x0
01ec  aa1303e0  mov       x0, x19
01f0  aa1603e3  mov       x3, x22
01f4  aa1703e4  mov       x4, x23
01f8  aa1903e6  mov       x6, x25
01fc  aa0a03e7  mov       x7, x10
0200  d280006a  mov       x10, #0x3
0204  f82a78c7  str       x7, [x6, x10, lsl #3]
0208  38236804  strb      w4, [x0, x3]
020c  14000001  b         +0x210
0210  d280002a  mov       x10, #0x1
0214  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0218  aa0503e0  mov       x0, x5
021c  f94003f3  ldr       x19, [sp]
0220  f94007f6  ldr       x22, [sp, #0x8]
0224  f9400bf7  ldr       x23, [sp, #0x10]
0228  f9400ff9  ldr       x25, [sp, #0x18]
022c  f94013fd  ldr       x29, [sp, #0x20]
0230  f94017fe  ldr       x30, [sp, #0x28]
0234  910243ff  add       sp, sp, #0x90
0238  d65f03c0  ret
023c  14000001  b         +0x240
0240  14000001  b         +0x244
0244  eb03005f  cmp       x2, x3
0248  54000282  b.hs      +0x298
024c  aa0403e7  mov       x7, x4
0250  d280000a  mov       x10, #0x0
0254  eb07015f  cmp       x10, x7
0258  54000422  b.hs      +0x2dc
025c  d280010c  mov       x12, #0x8
0260  eb0c00ff  cmp       x7, x12
0264  540000e3  b.lo      +0x280
0268  d10020e7  sub       x7, x7, #0x8
026c  8b07006a  add       x10, x3, x7
0270  8b07004b  add       x11, x2, x7
0274  f86b680b  ldr       x11, [x0, x11]
0278  f82a680b  str       x11, [x0, x10]
027c  17fffff5  b         +0x250
0280  d10004e7  sub       x7, x7, #0x1
0284  8b07006a  add       x10, x3, x7
0288  8b07004b  add       x11, x2, x7
028c  386b680b  ldrb      w11, [x0, x11]
0290  382a680b  strb      w11, [x0, x10]
0294  17ffffef  b         +0x250
0298  d2800008  mov       x8, #0x0
029c  eb04011f  cmp       x8, x4
02a0  540001e2  b.hs      +0x2dc
02a4  8b08006a  add       x10, x3, x8
02a8  8b08004b  add       x11, x2, x8
02ac  d280010c  mov       x12, #0x8
02b0  cb08008d  sub       x13, x4, x8
02b4  eb0c01bf  cmp       x13, x12
02b8  540000a3  b.lo      +0x2cc
02bc  f86b680b  ldr       x11, [x0, x11]
02c0  f82a680b  str       x11, [x0, x10]
02c4  91002108  add       x8, x8, #0x8
02c8  17fffff5  b         +0x29c
02cc  386b680b  ldrb      w11, [x0, x11]
02d0  382a680b  strb      w11, [x0, x10]
02d4  91000508  add       x8, x8, #0x1
02d8  17fffff1  b         +0x29c
02dc  aa0403e0  mov       x0, x4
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
0030  100003dd  adr       x29, 0x100034628
0034  aa0303e6  mov       x6, x3
0038  d280002a  mov       x10, #0x1
003c  f86a7807  ldr       x7, [x0, x10, lsl #3]
0040  aa0003f3  mov       x19, x0
0044  aa0603f9  mov       x25, x6
0048  aa0703fa  mov       x26, x7
004c  aa0203e0  mov       x0, x2
0050  aa1903e1  mov       x1, x25
0054  aa1a03e2  mov       x2, x26
0058  aa0403e3  mov       x3, x4
005c  d63f03a0  blr       x29
0060  aa0003ea  mov       x10, x0
0064  aa1303e0  mov       x0, x19
0068  aa1903e6  mov       x6, x25
006c  aa1a03e7  mov       x7, x26
0070  aa0a03e8  mov       x8, x10
0074  aa0803e7  mov       x7, x8
0078  d280002a  mov       x10, #0x1
007c  f82a7807  str       x7, [x0, x10, lsl #3]
0080  d280002a  mov       x10, #0x1
0084  f86a7805  ldr       x5, [x0, x10, lsl #3]
0088  aa0503e0  mov       x0, x5
008c  f94003f3  ldr       x19, [sp]
0090  f94007f9  ldr       x25, [sp, #0x8]
0094  f9400bfa  ldr       x26, [sp, #0x10]
0098  f9400ffd  ldr       x29, [sp, #0x18]
009c  f94013fe  ldr       x30, [sp, #0x20]
00a0  910183ff  add       sp, sp, #0x60
00a4  d65f03c0  ret
00a8  14000001  b         +0xac
00ac  14000001  b         +0xb0
00b0  d10183ff  sub       sp, sp, #0x60
00b4  f90003fd  str       x29, [sp]
00b8  f90007fe  str       x30, [sp, #0x8]
00bc  1000021d  adr       x29, 0x10003467c
00c0  aa0103e5  mov       x5, x1
00c4  aa0203e6  mov       x6, x2
00c8  eb0500df  cmp       x6, x5
00cc  540000c2  b.hs      +0xe4
00d0  910004c6  add       x6, x6, #0x1
00d4  d10004ca  sub       x10, x6, #0x1
00d8  f82a7803  str       x3, [x0, x10, lsl #3]
00dc  aa0603e4  mov       x4, x6
00e0  14000002  b         +0xe8
00e4  aa0603e4  mov       x4, x6
00e8  aa0403e0  mov       x0, x4
00ec  f94003fd  ldr       x29, [sp]
00f0  f94007fe  ldr       x30, [sp, #0x8]
00f4  910183ff  add       sp, sp, #0x60
00f8  d65f03c0  ret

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
0030  100003fd  adr       x29, 0x10003472c
0034  aa0303e6  mov       x6, x3
0038  d280002a  mov       x10, #0x1
003c  f86a7807  ldr       x7, [x0, x10, lsl #3]
0040  d3401c89  ubfx      x9, x4, #0, #8
0044  aa0003f3  mov       x19, x0
0048  aa0603f9  mov       x25, x6
004c  aa0703fa  mov       x26, x7
0050  aa0203e0  mov       x0, x2
0054  aa1903e1  mov       x1, x25
0058  aa1a03e2  mov       x2, x26
005c  aa0903e3  mov       x3, x9
0060  d63f03a0  blr       x29
0064  aa0003ea  mov       x10, x0
0068  aa1303e0  mov       x0, x19
006c  aa1903e6  mov       x6, x25
0070  aa1a03e7  mov       x7, x26
0074  aa0a03e8  mov       x8, x10
0078  aa0803e7  mov       x7, x8
007c  d280002a  mov       x10, #0x1
0080  f82a7807  str       x7, [x0, x10, lsl #3]
0084  d280002a  mov       x10, #0x1
0088  f86a7805  ldr       x5, [x0, x10, lsl #3]
008c  aa0503e0  mov       x0, x5
0090  f94003f3  ldr       x19, [sp]
0094  f94007f9  ldr       x25, [sp, #0x8]
0098  f9400bfa  ldr       x26, [sp, #0x10]
009c  f9400ffd  ldr       x29, [sp, #0x18]
00a0  f94013fe  ldr       x30, [sp, #0x20]
00a4  910183ff  add       sp, sp, #0x60
00a8  d65f03c0  ret
00ac  14000001  b         +0xb0
00b0  14000001  b         +0xb4
00b4  d10183ff  sub       sp, sp, #0x60
00b8  f90003fd  str       x29, [sp]
00bc  f90007fe  str       x30, [sp, #0x8]
00c0  1000021d  adr       x29, 0x100034780
00c4  aa0103e5  mov       x5, x1
00c8  aa0203e6  mov       x6, x2
00cc  eb0500df  cmp       x6, x5
00d0  540000c2  b.hs      +0xe8
00d4  910004c6  add       x6, x6, #0x1
00d8  d10004ca  sub       x10, x6, #0x1
00dc  382a6803  strb      w3, [x0, x10]
00e0  aa0603e4  mov       x4, x6
00e4  14000002  b         +0xec
00e8  aa0603e4  mov       x4, x6
00ec  aa0403e0  mov       x0, x4
00f0  f94003fd  ldr       x29, [sp]
00f4  f94007fe  ldr       x30, [sp, #0x8]
00f8  910183ff  add       sp, sp, #0x60
00fc  d65f03c0  ret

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
0034  1000063d  adr       x29, 0x100034878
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
0114  10000a5d  adr       x29, 0x1000349dc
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
0168  54000083  b.lo      +0x178
016c  d280006a  mov       x10, #0x3
0170  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0174  14000033  b         +0x240
0178  d280000a  mov       x10, #0x0
017c  d280002b  mov       x11, #0x1
0180  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0184  f86b780b  ldr       x11, [x0, x11, lsl #3]
0188  f82a788b  str       x11, [x4, x10, lsl #3]
018c  d280008a  mov       x10, #0x4
0190  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0194  d100014d  sub       x13, x10, #0x0
0198  d280002a  mov       x10, #0x1
019c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01a0  9100054e  add       x14, x10, #0x1
01a4  d280002a  mov       x10, #0x1
01a8  f86a78ef  ldr       x15, [x7, x10, lsl #3]
01ac  d280008a  mov       x10, #0x4
01b0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01b4  d280002b  mov       x11, #0x1
01b8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01bc  9100056b  add       x11, x11, #0x1
01c0  cb0b0142  sub       x2, x10, x11
01c4  aa0203f5  mov       x21, x2
01c8  aa0703fa  mov       x26, x7
01cc  aa0d03e1  mov       x1, x13
01d0  aa0e03e2  mov       x2, x14
01d4  aa0f03e3  mov       x3, x15
01d8  aa1503e4  mov       x4, x21
01dc  d63f03a0  blr       x29
01e0  aa1a03e7  mov       x7, x26
01e4  aa0003e2  mov       x2, x0
01e8  d28000aa  mov       x10, #0x5
01ec  f82a78e2  str       x2, [x7, x10, lsl #3]
01f0  d28000ca  mov       x10, #0x6
01f4  d280008b  mov       x11, #0x4
01f8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01fc  d100056b  sub       x11, x11, #0x1
0200  f82a78eb  str       x11, [x7, x10, lsl #3]
0204  d280006a  mov       x10, #0x3
0208  f86a78ea  ldr       x10, [x7, x10, lsl #3]
020c  d28000cb  mov       x11, #0x6
0210  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0214  eb0b015f  cmp       x10, x11
0218  54000103  b.lo      +0x238
021c  d280006a  mov       x10, #0x3
0220  d28000cb  mov       x11, #0x6
0224  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0228  f82a78eb  str       x11, [x7, x10, lsl #3]
022c  d280006a  mov       x10, #0x3
0230  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0234  14000003  b         +0x240
0238  d280006a  mov       x10, #0x3
023c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0240  aa0603e0  mov       x0, x6
0244  f94003f5  ldr       x21, [sp]
0248  f94007fa  ldr       x26, [sp, #0x8]
024c  f9400bfd  ldr       x29, [sp, #0x10]
0250  f9400ffe  ldr       x30, [sp, #0x18]
0254  910283ff  add       sp, sp, #0xa0
0258  d65f03c0  ret
025c  14000001  b         +0x260
0260  14000001  b         +0x264
0264  eb03005f  cmp       x2, x3
0268  54000162  b.hs      +0x294
026c  aa0403e7  mov       x7, x4
0270  d280000a  mov       x10, #0x0
0274  eb07015f  cmp       x10, x7
0278  54000202  b.hs      +0x2b8
027c  d10004e7  sub       x7, x7, #0x1
0280  8b07006a  add       x10, x3, x7
0284  8b07004b  add       x11, x2, x7
0288  f86b780b  ldr       x11, [x0, x11, lsl #3]
028c  f82a780b  str       x11, [x0, x10, lsl #3]
0290  17fffff8  b         +0x270
0294  d2800008  mov       x8, #0x0
0298  eb04011f  cmp       x8, x4
029c  540000e2  b.hs      +0x2b8
02a0  8b08006a  add       x10, x3, x8
02a4  8b08004b  add       x11, x2, x8
02a8  f86b780b  ldr       x11, [x0, x11, lsl #3]
02ac  f82a780b  str       x11, [x0, x10, lsl #3]
02b0  91000508  add       x8, x8, #0x1
02b4  17fffff9  b         +0x298
02b8  aa0403e0  mov       x0, x4
02bc  d65f03c0  ret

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
0034  1000063d  adr       x29, 0x100034b38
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
0114  10000a5d  adr       x29, 0x100034c9c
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
0168  54000083  b.lo      +0x178
016c  d280006a  mov       x10, #0x3
0170  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0174  14000033  b         +0x240
0178  d280000a  mov       x10, #0x0
017c  d280002b  mov       x11, #0x1
0180  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0184  386b680b  ldrb      w11, [x0, x11]
0188  382a688b  strb      w11, [x4, x10]
018c  d280008a  mov       x10, #0x4
0190  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0194  d100014d  sub       x13, x10, #0x0
0198  d280002a  mov       x10, #0x1
019c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01a0  9100054e  add       x14, x10, #0x1
01a4  d280002a  mov       x10, #0x1
01a8  f86a78ef  ldr       x15, [x7, x10, lsl #3]
01ac  d280008a  mov       x10, #0x4
01b0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01b4  d280002b  mov       x11, #0x1
01b8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01bc  9100056b  add       x11, x11, #0x1
01c0  cb0b0142  sub       x2, x10, x11
01c4  aa0203f5  mov       x21, x2
01c8  aa0703fa  mov       x26, x7
01cc  aa0d03e1  mov       x1, x13
01d0  aa0e03e2  mov       x2, x14
01d4  aa0f03e3  mov       x3, x15
01d8  aa1503e4  mov       x4, x21
01dc  d63f03a0  blr       x29
01e0  aa1a03e7  mov       x7, x26
01e4  aa0003e2  mov       x2, x0
01e8  d28000aa  mov       x10, #0x5
01ec  f82a78e2  str       x2, [x7, x10, lsl #3]
01f0  d28000ca  mov       x10, #0x6
01f4  d280008b  mov       x11, #0x4
01f8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01fc  d100056b  sub       x11, x11, #0x1
0200  f82a78eb  str       x11, [x7, x10, lsl #3]
0204  d280006a  mov       x10, #0x3
0208  f86a78ea  ldr       x10, [x7, x10, lsl #3]
020c  d28000cb  mov       x11, #0x6
0210  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0214  eb0b015f  cmp       x10, x11
0218  54000103  b.lo      +0x238
021c  d280006a  mov       x10, #0x3
0220  d28000cb  mov       x11, #0x6
0224  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0228  f82a78eb  str       x11, [x7, x10, lsl #3]
022c  d280006a  mov       x10, #0x3
0230  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0234  14000003  b         +0x240
0238  d280006a  mov       x10, #0x3
023c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0240  aa0603e0  mov       x0, x6
0244  f94003f5  ldr       x21, [sp]
0248  f94007fa  ldr       x26, [sp, #0x8]
024c  f9400bfd  ldr       x29, [sp, #0x10]
0250  f9400ffe  ldr       x30, [sp, #0x18]
0254  910283ff  add       sp, sp, #0xa0
0258  d65f03c0  ret
025c  14000001  b         +0x260
0260  14000001  b         +0x264
0264  eb03005f  cmp       x2, x3
0268  54000282  b.hs      +0x2b8
026c  aa0403e7  mov       x7, x4
0270  d280000a  mov       x10, #0x0
0274  eb07015f  cmp       x10, x7
0278  54000422  b.hs      +0x2fc
027c  d280010c  mov       x12, #0x8
0280  eb0c00ff  cmp       x7, x12
0284  540000e3  b.lo      +0x2a0
0288  d10020e7  sub       x7, x7, #0x8
028c  8b07006a  add       x10, x3, x7
0290  8b07004b  add       x11, x2, x7
0294  f86b680b  ldr       x11, [x0, x11]
0298  f82a680b  str       x11, [x0, x10]
029c  17fffff5  b         +0x270
02a0  d10004e7  sub       x7, x7, #0x1
02a4  8b07006a  add       x10, x3, x7
02a8  8b07004b  add       x11, x2, x7
02ac  386b680b  ldrb      w11, [x0, x11]
02b0  382a680b  strb      w11, [x0, x10]
02b4  17ffffef  b         +0x270
02b8  d2800008  mov       x8, #0x0
02bc  eb04011f  cmp       x8, x4
02c0  540001e2  b.hs      +0x2fc
02c4  8b08006a  add       x10, x3, x8
02c8  8b08004b  add       x11, x2, x8
02cc  d280010c  mov       x12, #0x8
02d0  cb08008d  sub       x13, x4, x8
02d4  eb0c01bf  cmp       x13, x12
02d8  540000a3  b.lo      +0x2ec
02dc  f86b680b  ldr       x11, [x0, x11]
02e0  f82a680b  str       x11, [x0, x10]
02e4  91002108  add       x8, x8, #0x8
02e8  17fffff5  b         +0x2bc
02ec  386b680b  ldrb      w11, [x0, x11]
02f0  382a680b  strb      w11, [x0, x10]
02f4  91000508  add       x8, x8, #0x1
02f8  17fffff1  b         +0x2bc
02fc  aa0403e0  mov       x0, x4
0300  d65f03c0  ret
