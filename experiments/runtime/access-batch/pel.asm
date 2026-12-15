bench_floor:
0000  d65f03c0  ret

batch_join8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000026fc
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10283ff  sub       sp, sp, #0xa0
0038  f90003f3  str       x19, [sp]
003c  f90007f5  str       x21, [sp, #0x8]
0040  f9000bf9  str       x25, [sp, #0x10]
0044  f9000ffd  str       x29, [sp, #0x18]
0048  f90013fe  str       x30, [sp, #0x20]
004c  10000c5d  adr       x29, 0x1000028a4
0050  910183e6  add       x6, sp, #0x60
0054  d280000a  mov       x10, #0x0
0058  f82a78c2  str       x2, [x6, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  d280000b  mov       x11, #0x0
0064  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0068  f82a78cb  str       x11, [x6, x10, lsl #3]
006c  d280004a  mov       x10, #0x2
0070  f82a78c1  str       x1, [x6, x10, lsl #3]
0074  d280004a  mov       x10, #0x2
0078  f86a78ca  ldr       x10, [x6, x10, lsl #3]
007c  d280002b  mov       x11, #0x1
0080  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0084  eb0b015f  cmp       x10, x11
0088  9a9f27ea  cset      x10, lo
008c  d280000b  mov       x11, #0x0
0090  eb0b015f  cmp       x10, x11
0094  9a9f17ea  cset      x10, eq
0098  d280004c  mov       x12, #0x2
009c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00a0  eb0c003f  cmp       x1, x12
00a4  9a9f27eb  cset      x11, lo
00a8  d280000c  mov       x12, #0x0
00ac  eb0c017f  cmp       x11, x12
00b0  9a9f17eb  cset      x11, eq
00b4  8b0b014a  add       x10, x10, x11
00b8  d280004b  mov       x11, #0x2
00bc  eb0b015f  cmp       x10, x11
00c0  9a9f17ea  cset      x10, eq
00c4  b400076a  cbz       x10, +0x1b0
00c8  d280006a  mov       x10, #0x3
00cc  d280002b  mov       x11, #0x1
00d0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00d4  f82a78cb  str       x11, [x6, x10, lsl #3]
00d8  d280008a  mov       x10, #0x4
00dc  f82a78c4  str       x4, [x6, x10, lsl #3]
00e0  d280004a  mov       x10, #0x2
00e4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00e8  d280006b  mov       x11, #0x3
00ec  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f0  cb0b014a  sub       x10, x10, x11
00f4  d280008b  mov       x11, #0x4
00f8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00fc  eb0b015f  cmp       x10, x11
0100  9a9f27ea  cset      x10, lo
0104  d280000b  mov       x11, #0x0
0108  eb0b015f  cmp       x10, x11
010c  540004c1  b.ne      +0x1a4
0110  d28000aa  mov       x10, #0x5
0114  d280006b  mov       x11, #0x3
0118  f86b78cb  ldr       x11, [x6, x11, lsl #3]
011c  f82a78cb  str       x11, [x6, x10, lsl #3]
0120  d280006a  mov       x10, #0x3
0124  d280006b  mov       x11, #0x3
0128  f86b78cb  ldr       x11, [x6, x11, lsl #3]
012c  d280008c  mov       x12, #0x4
0130  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0134  8b0c016b  add       x11, x11, x12
0138  f82a78cb  str       x11, [x6, x10, lsl #3]
013c  d280000e  mov       x14, #0x0
0140  d280006a  mov       x10, #0x3
0144  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0148  d100014f  sub       x15, x10, #0x0
014c  d28000aa  mov       x10, #0x5
0150  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0154  d280008a  mov       x10, #0x4
0158  f86a78c7  ldr       x7, [x6, x10, lsl #3]
015c  aa0003f3  mov       x19, x0
0160  aa0203f5  mov       x21, x2
0164  aa0603f9  mov       x25, x6
0168  aa0303e0  mov       x0, x3
016c  aa0403e1  mov       x1, x4
0170  aa0e03e2  mov       x2, x14
0174  aa1303e3  mov       x3, x19
0178  aa0f03e4  mov       x4, x15
017c  aa1503e5  mov       x5, x21
0180  aa0703e6  mov       x6, x7
0184  d63f03a0  blr       x29
0188  aa1903e6  mov       x6, x25
018c  aa0003e2  mov       x2, x0
0190  d28000ca  mov       x10, #0x6
0194  f82a78c2  str       x2, [x6, x10, lsl #3]
0198  d280006a  mov       x10, #0x3
019c  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01a0  14000003  b         +0x1ac
01a4  d280000a  mov       x10, #0x0
01a8  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01ac  14000002  b         +0x1b4
01b0  d2800005  mov       x5, #0x0
01b4  aa0503e0  mov       x0, x5
01b8  f94003f3  ldr       x19, [sp]
01bc  f94007f5  ldr       x21, [sp, #0x8]
01c0  f9400bf9  ldr       x25, [sp, #0x10]
01c4  f9400ffd  ldr       x29, [sp, #0x18]
01c8  f94013fe  ldr       x30, [sp, #0x20]
01cc  910283ff  add       sp, sp, #0xa0
01d0  d65f03c0  ret
01d4  14000001  b         +0x1d8
01d8  14000001  b         +0x1dc
01dc  d10183ff  sub       sp, sp, #0x60
01e0  f90003fd  str       x29, [sp]
01e4  f90007fe  str       x30, [sp, #0x8]
01e8  1000021d  adr       x29, 0x1000028f8
01ec  d2800008  mov       x8, #0x0
01f0  eb06011f  cmp       x8, x6
01f4  540000e2  b.hs      +0x210
01f8  8b0800aa  add       x10, x5, x8
01fc  8b08004b  add       x11, x2, x8
0200  386b680b  ldrb      w11, [x0, x11]
0204  382a686b  strb      w11, [x3, x10]
0208  91000508  add       x8, x8, #0x1
020c  17fffff9  b         +0x1f0
0210  aa0603e7  mov       x7, x6
0214  aa0703e0  mov       x0, x7
0218  f94003fd  ldr       x29, [sp]
021c  f94007fe  ldr       x30, [sp, #0x8]
0220  910183ff  add       sp, sp, #0x60
0224  d65f03c0  ret

batch_join64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000024cc
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10283ff  sub       sp, sp, #0xa0
0038  f90003f3  str       x19, [sp]
003c  f90007f5  str       x21, [sp, #0x8]
0040  f9000bf9  str       x25, [sp, #0x10]
0044  f9000ffd  str       x29, [sp, #0x18]
0048  f90013fe  str       x30, [sp, #0x20]
004c  10000c5d  adr       x29, 0x100002674
0050  910183e6  add       x6, sp, #0x60
0054  d280000a  mov       x10, #0x0
0058  f82a78c2  str       x2, [x6, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  d280000b  mov       x11, #0x0
0064  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0068  f82a78cb  str       x11, [x6, x10, lsl #3]
006c  d280004a  mov       x10, #0x2
0070  f82a78c1  str       x1, [x6, x10, lsl #3]
0074  d280004a  mov       x10, #0x2
0078  f86a78ca  ldr       x10, [x6, x10, lsl #3]
007c  d280002b  mov       x11, #0x1
0080  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0084  eb0b015f  cmp       x10, x11
0088  9a9f27ea  cset      x10, lo
008c  d280000b  mov       x11, #0x0
0090  eb0b015f  cmp       x10, x11
0094  9a9f17ea  cset      x10, eq
0098  d280004c  mov       x12, #0x2
009c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00a0  eb0c003f  cmp       x1, x12
00a4  9a9f27eb  cset      x11, lo
00a8  d280000c  mov       x12, #0x0
00ac  eb0c017f  cmp       x11, x12
00b0  9a9f17eb  cset      x11, eq
00b4  8b0b014a  add       x10, x10, x11
00b8  d280004b  mov       x11, #0x2
00bc  eb0b015f  cmp       x10, x11
00c0  9a9f17ea  cset      x10, eq
00c4  b400076a  cbz       x10, +0x1b0
00c8  d280006a  mov       x10, #0x3
00cc  d280002b  mov       x11, #0x1
00d0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00d4  f82a78cb  str       x11, [x6, x10, lsl #3]
00d8  d280008a  mov       x10, #0x4
00dc  f82a78c4  str       x4, [x6, x10, lsl #3]
00e0  d280004a  mov       x10, #0x2
00e4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00e8  d280006b  mov       x11, #0x3
00ec  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f0  cb0b014a  sub       x10, x10, x11
00f4  d280008b  mov       x11, #0x4
00f8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00fc  eb0b015f  cmp       x10, x11
0100  9a9f27ea  cset      x10, lo
0104  d280000b  mov       x11, #0x0
0108  eb0b015f  cmp       x10, x11
010c  540004c1  b.ne      +0x1a4
0110  d28000aa  mov       x10, #0x5
0114  d280006b  mov       x11, #0x3
0118  f86b78cb  ldr       x11, [x6, x11, lsl #3]
011c  f82a78cb  str       x11, [x6, x10, lsl #3]
0120  d280006a  mov       x10, #0x3
0124  d280006b  mov       x11, #0x3
0128  f86b78cb  ldr       x11, [x6, x11, lsl #3]
012c  d280008c  mov       x12, #0x4
0130  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0134  8b0c016b  add       x11, x11, x12
0138  f82a78cb  str       x11, [x6, x10, lsl #3]
013c  d280000e  mov       x14, #0x0
0140  d280006a  mov       x10, #0x3
0144  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0148  d100014f  sub       x15, x10, #0x0
014c  d28000aa  mov       x10, #0x5
0150  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0154  d280008a  mov       x10, #0x4
0158  f86a78c7  ldr       x7, [x6, x10, lsl #3]
015c  aa0003f3  mov       x19, x0
0160  aa0203f5  mov       x21, x2
0164  aa0603f9  mov       x25, x6
0168  aa0303e0  mov       x0, x3
016c  aa0403e1  mov       x1, x4
0170  aa0e03e2  mov       x2, x14
0174  aa1303e3  mov       x3, x19
0178  aa0f03e4  mov       x4, x15
017c  aa1503e5  mov       x5, x21
0180  aa0703e6  mov       x6, x7
0184  d63f03a0  blr       x29
0188  aa1903e6  mov       x6, x25
018c  aa0003e2  mov       x2, x0
0190  d28000ca  mov       x10, #0x6
0194  f82a78c2  str       x2, [x6, x10, lsl #3]
0198  d280006a  mov       x10, #0x3
019c  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01a0  14000003  b         +0x1ac
01a4  d280000a  mov       x10, #0x0
01a8  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01ac  14000002  b         +0x1b4
01b0  d2800005  mov       x5, #0x0
01b4  aa0503e0  mov       x0, x5
01b8  f94003f3  ldr       x19, [sp]
01bc  f94007f5  ldr       x21, [sp, #0x8]
01c0  f9400bf9  ldr       x25, [sp, #0x10]
01c4  f9400ffd  ldr       x29, [sp, #0x18]
01c8  f94013fe  ldr       x30, [sp, #0x20]
01cc  910283ff  add       sp, sp, #0xa0
01d0  d65f03c0  ret
01d4  14000001  b         +0x1d8
01d8  14000001  b         +0x1dc
01dc  d10183ff  sub       sp, sp, #0x60
01e0  f90003fd  str       x29, [sp]
01e4  f90007fe  str       x30, [sp, #0x8]
01e8  1000021d  adr       x29, 0x1000026c8
01ec  d2800008  mov       x8, #0x0
01f0  eb06011f  cmp       x8, x6
01f4  540000e2  b.hs      +0x210
01f8  8b0800aa  add       x10, x5, x8
01fc  8b08004b  add       x11, x2, x8
0200  f86b780b  ldr       x11, [x0, x11, lsl #3]
0204  f82a786b  str       x11, [x3, x10, lsl #3]
0208  91000508  add       x8, x8, #0x1
020c  17fffff9  b         +0x1f0
0210  aa0603e7  mov       x7, x6
0214  aa0703e0  mov       x0, x7
0218  f94003fd  ldr       x29, [sp]
021c  f94007fe  ldr       x30, [sp, #0x8]
0220  910183ff  add       sp, sp, #0x60
0224  d65f03c0  ret

batch_push_all8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100002abc
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10243ff  sub       sp, sp, #0x90
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  10000a7d  adr       x29, 0x100002c1c
0044  910183e6  add       x6, sp, #0x60
0048  d28000a7  mov       x7, #0x5
004c  cb02002a  sub       x10, x1, x2
0050  eb04015f  cmp       x10, x4
0054  54000062  b.hs      +0x60
0058  aa0203e5  mov       x5, x2
005c  14000047  b         +0x178
0060  d280000a  mov       x10, #0x0
0064  f82a78c2  str       x2, [x6, x10, lsl #3]
0068  d280002a  mov       x10, #0x1
006c  f82a78c1  str       x1, [x6, x10, lsl #3]
0070  d280002a  mov       x10, #0x1
0074  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0078  d280000b  mov       x11, #0x0
007c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0080  eb0b015f  cmp       x10, x11
0084  9a9f27ea  cset      x10, lo
0088  d280000b  mov       x11, #0x0
008c  eb0b015f  cmp       x10, x11
0090  9a9f17ea  cset      x10, eq
0094  d280002c  mov       x12, #0x1
0098  f86c78cc  ldr       x12, [x6, x12, lsl #3]
009c  eb0c003f  cmp       x1, x12
00a0  9a9f27eb  cset      x11, lo
00a4  d280000c  mov       x12, #0x0
00a8  eb0c017f  cmp       x11, x12
00ac  9a9f17eb  cset      x11, eq
00b0  8b0b014a  add       x10, x10, x11
00b4  d280004b  mov       x11, #0x2
00b8  eb0b015f  cmp       x10, x11
00bc  9a9f17ea  cset      x10, eq
00c0  b40005aa  cbz       x10, +0x174
00c4  d280004a  mov       x10, #0x2
00c8  d280000b  mov       x11, #0x0
00cc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00d0  f82a78cb  str       x11, [x6, x10, lsl #3]
00d4  d280006a  mov       x10, #0x3
00d8  d280000b  mov       x11, #0x0
00dc  f82a78cb  str       x11, [x6, x10, lsl #3]
00e0  d280006a  mov       x10, #0x3
00e4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00e8  eb04015f  cmp       x10, x4
00ec  540003e2  b.hs      +0x168
00f0  d280004a  mov       x10, #0x2
00f4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00f8  d280002b  mov       x11, #0x1
00fc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0100  eb0b015f  cmp       x10, x11
0104  54000302  b.hs      +0x164
0108  d280008a  mov       x10, #0x4
010c  d280006b  mov       x11, #0x3
0110  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0114  386b686b  ldrb      w11, [x3, x11]
0118  f82a78cb  str       x11, [x6, x10, lsl #3]
011c  d280004a  mov       x10, #0x2
0120  d280004b  mov       x11, #0x2
0124  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0128  d280002c  mov       x12, #0x1
012c  8b0c016b  add       x11, x11, x12
0130  f82a78cb  str       x11, [x6, x10, lsl #3]
0134  d280004a  mov       x10, #0x2
0138  f86a78ca  ldr       x10, [x6, x10, lsl #3]
013c  d100054a  sub       x10, x10, #0x1
0140  d280008b  mov       x11, #0x4
0144  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0148  382a680b  strb      w11, [x0, x10]
014c  d280006a  mov       x10, #0x3
0150  d280006b  mov       x11, #0x3
0154  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0158  9100056b  add       x11, x11, #0x1
015c  f82a78cb  str       x11, [x6, x10, lsl #3]
0160  14000001  b         +0x164
0164  17ffffdf  b         +0xe0
0168  d280004a  mov       x10, #0x2
016c  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0170  14000002  b         +0x178
0174  d2800005  mov       x5, #0x0
0178  aa0503e0  mov       x0, x5
017c  f94003fd  ldr       x29, [sp]
0180  f94007fe  ldr       x30, [sp, #0x8]
0184  910243ff  add       sp, sp, #0x90
0188  d65f03c0  ret

batch_push_all64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000292c
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10243ff  sub       sp, sp, #0x90
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  10000a7d  adr       x29, 0x100002a8c
0044  910183e6  add       x6, sp, #0x60
0048  d28000a7  mov       x7, #0x5
004c  cb02002a  sub       x10, x1, x2
0050  eb04015f  cmp       x10, x4
0054  54000062  b.hs      +0x60
0058  aa0203e5  mov       x5, x2
005c  14000047  b         +0x178
0060  d280000a  mov       x10, #0x0
0064  f82a78c2  str       x2, [x6, x10, lsl #3]
0068  d280002a  mov       x10, #0x1
006c  f82a78c1  str       x1, [x6, x10, lsl #3]
0070  d280002a  mov       x10, #0x1
0074  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0078  d280000b  mov       x11, #0x0
007c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0080  eb0b015f  cmp       x10, x11
0084  9a9f27ea  cset      x10, lo
0088  d280000b  mov       x11, #0x0
008c  eb0b015f  cmp       x10, x11
0090  9a9f17ea  cset      x10, eq
0094  d280002c  mov       x12, #0x1
0098  f86c78cc  ldr       x12, [x6, x12, lsl #3]
009c  eb0c003f  cmp       x1, x12
00a0  9a9f27eb  cset      x11, lo
00a4  d280000c  mov       x12, #0x0
00a8  eb0c017f  cmp       x11, x12
00ac  9a9f17eb  cset      x11, eq
00b0  8b0b014a  add       x10, x10, x11
00b4  d280004b  mov       x11, #0x2
00b8  eb0b015f  cmp       x10, x11
00bc  9a9f17ea  cset      x10, eq
00c0  b40005aa  cbz       x10, +0x174
00c4  d280004a  mov       x10, #0x2
00c8  d280000b  mov       x11, #0x0
00cc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00d0  f82a78cb  str       x11, [x6, x10, lsl #3]
00d4  d280006a  mov       x10, #0x3
00d8  d280000b  mov       x11, #0x0
00dc  f82a78cb  str       x11, [x6, x10, lsl #3]
00e0  d280006a  mov       x10, #0x3
00e4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00e8  eb04015f  cmp       x10, x4
00ec  540003e2  b.hs      +0x168
00f0  d280004a  mov       x10, #0x2
00f4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00f8  d280002b  mov       x11, #0x1
00fc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0100  eb0b015f  cmp       x10, x11
0104  54000302  b.hs      +0x164
0108  d280008a  mov       x10, #0x4
010c  d280006b  mov       x11, #0x3
0110  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0114  f86b786b  ldr       x11, [x3, x11, lsl #3]
0118  f82a78cb  str       x11, [x6, x10, lsl #3]
011c  d280004a  mov       x10, #0x2
0120  d280004b  mov       x11, #0x2
0124  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0128  d280002c  mov       x12, #0x1
012c  8b0c016b  add       x11, x11, x12
0130  f82a78cb  str       x11, [x6, x10, lsl #3]
0134  d280004a  mov       x10, #0x2
0138  f86a78ca  ldr       x10, [x6, x10, lsl #3]
013c  d100054a  sub       x10, x10, #0x1
0140  d280008b  mov       x11, #0x4
0144  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0148  f82a780b  str       x11, [x0, x10, lsl #3]
014c  d280006a  mov       x10, #0x3
0150  d280006b  mov       x11, #0x3
0154  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0158  9100056b  add       x11, x11, #0x1
015c  f82a78cb  str       x11, [x6, x10, lsl #3]
0160  14000001  b         +0x164
0164  17ffffdf  b         +0xe0
0168  d280004a  mov       x10, #0x2
016c  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0170  14000002  b         +0x178
0174  d2800005  mov       x5, #0x0
0178  aa0503e0  mov       x0, x5
017c  f94003fd  ldr       x29, [sp]
0180  f94007fe  ldr       x30, [sp, #0x8]
0184  910243ff  add       sp, sp, #0x90
0188  d65f03c0  ret

batch_gather8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001c5c
0010  d63f03a0  blr       x29
0014  aa0003e7  mov       x7, x0
0018  aa0703e0  mov       x0, x7
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10283ff  sub       sp, sp, #0xa0
0038  f90003f3  str       x19, [sp]
003c  f90007f5  str       x21, [sp, #0x8]
0040  f9000bf8  str       x24, [sp, #0x10]
0044  f9000ffb  str       x27, [sp, #0x18]
0048  f90013fd  str       x29, [sp, #0x20]
004c  f90017fe  str       x30, [sp, #0x28]
0050  1000101d  adr       x29, 0x100001e80
0054  910183e8  add       x8, sp, #0x60
0058  d280000a  mov       x10, #0x0
005c  f82a7902  str       x2, [x8, x10, lsl #3]
0060  d280002a  mov       x10, #0x1
0064  f82a7905  str       x5, [x8, x10, lsl #3]
0068  d280004a  mov       x10, #0x2
006c  f82a7906  str       x6, [x8, x10, lsl #3]
0070  d280006a  mov       x10, #0x3
0074  d280000b  mov       x11, #0x0
0078  f86b790b  ldr       x11, [x8, x11, lsl #3]
007c  f82a790b  str       x11, [x8, x10, lsl #3]
0080  d280008a  mov       x10, #0x4
0084  f82a7901  str       x1, [x8, x10, lsl #3]
0088  d280008a  mov       x10, #0x4
008c  f86a790a  ldr       x10, [x8, x10, lsl #3]
0090  d280006b  mov       x11, #0x3
0094  f86b790b  ldr       x11, [x8, x11, lsl #3]
0098  eb0b015f  cmp       x10, x11
009c  9a9f27ea  cset      x10, lo
00a0  d280000b  mov       x11, #0x0
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f17ea  cset      x10, eq
00ac  d280008c  mov       x12, #0x4
00b0  f86c790c  ldr       x12, [x8, x12, lsl #3]
00b4  eb0c003f  cmp       x1, x12
00b8  9a9f27eb  cset      x11, lo
00bc  d280000c  mov       x12, #0x0
00c0  eb0c017f  cmp       x11, x12
00c4  9a9f17eb  cset      x11, eq
00c8  8b0b014a  add       x10, x10, x11
00cc  d280004b  mov       x11, #0x2
00d0  eb0b015f  cmp       x10, x11
00d4  9a9f17ea  cset      x10, eq
00d8  b4000a8a  cbz       x10, +0x228
00dc  d28000aa  mov       x10, #0x5
00e0  d280006b  mov       x11, #0x3
00e4  f86b790b  ldr       x11, [x8, x11, lsl #3]
00e8  f82a790b  str       x11, [x8, x10, lsl #3]
00ec  d280002b  mov       x11, #0x1
00f0  f86b790b  ldr       x11, [x8, x11, lsl #3]
00f4  eb0b009f  cmp       x4, x11
00f8  9a9f27ea  cset      x10, lo
00fc  d280000b  mov       x11, #0x0
0100  eb0b015f  cmp       x10, x11
0104  9a9f17ea  cset      x10, eq
0108  d280002c  mov       x12, #0x1
010c  f86c790c  ldr       x12, [x8, x12, lsl #3]
0110  cb0c008b  sub       x11, x4, x12
0114  d280004c  mov       x12, #0x2
0118  f86c790c  ldr       x12, [x8, x12, lsl #3]
011c  eb0c017f  cmp       x11, x12
0120  9a9f27eb  cset      x11, lo
0124  d280000c  mov       x12, #0x0
0128  eb0c017f  cmp       x11, x12
012c  9a9f17eb  cset      x11, eq
0130  8b0b014a  add       x10, x10, x11
0134  d280004b  mov       x11, #0x2
0138  eb0b015f  cmp       x10, x11
013c  9a9f17ea  cset      x10, eq
0140  d280008b  mov       x11, #0x4
0144  f86b790b  ldr       x11, [x8, x11, lsl #3]
0148  d28000ac  mov       x12, #0x5
014c  f86c790c  ldr       x12, [x8, x12, lsl #3]
0150  cb0c016b  sub       x11, x11, x12
0154  d280004c  mov       x12, #0x2
0158  f86c790c  ldr       x12, [x8, x12, lsl #3]
015c  eb0c017f  cmp       x11, x12
0160  9a9f27eb  cset      x11, lo
0164  d280000c  mov       x12, #0x0
0168  eb0c017f  cmp       x11, x12
016c  9a9f17eb  cset      x11, eq
0170  8b0b014a  add       x10, x10, x11
0174  d280004b  mov       x11, #0x2
0178  eb0b015f  cmp       x10, x11
017c  54000501  b.ne      +0x21c
0180  d28000ca  mov       x10, #0x6
0184  d28000ab  mov       x11, #0x5
0188  f86b790b  ldr       x11, [x8, x11, lsl #3]
018c  f82a790b  str       x11, [x8, x10, lsl #3]
0190  d28000aa  mov       x10, #0x5
0194  d28000ab  mov       x11, #0x5
0198  f86b790b  ldr       x11, [x8, x11, lsl #3]
019c  d280004c  mov       x12, #0x2
01a0  f86c790c  ldr       x12, [x8, x12, lsl #3]
01a4  8b0c016b  add       x11, x11, x12
01a8  f82a790b  str       x11, [x8, x10, lsl #3]
01ac  d280002a  mov       x10, #0x1
01b0  f86a790e  ldr       x14, [x8, x10, lsl #3]
01b4  d28000aa  mov       x10, #0x5
01b8  f86a790a  ldr       x10, [x8, x10, lsl #3]
01bc  d100014f  sub       x15, x10, #0x0
01c0  d28000ca  mov       x10, #0x6
01c4  f86a7902  ldr       x2, [x8, x10, lsl #3]
01c8  d280004a  mov       x10, #0x2
01cc  f86a7905  ldr       x5, [x8, x10, lsl #3]
01d0  aa0003f3  mov       x19, x0
01d4  aa0203f5  mov       x21, x2
01d8  aa0503f8  mov       x24, x5
01dc  aa0803fb  mov       x27, x8
01e0  aa0303e0  mov       x0, x3
01e4  aa0403e1  mov       x1, x4
01e8  aa0e03e2  mov       x2, x14
01ec  aa1303e3  mov       x3, x19
01f0  aa0f03e4  mov       x4, x15
01f4  aa1503e5  mov       x5, x21
01f8  aa1803e6  mov       x6, x24
01fc  d63f03a0  blr       x29
0200  aa1b03e8  mov       x8, x27
0204  aa0003e2  mov       x2, x0
0208  d28000ea  mov       x10, #0x7
020c  f82a7902  str       x2, [x8, x10, lsl #3]
0210  d28000aa  mov       x10, #0x5
0214  f86a7907  ldr       x7, [x8, x10, lsl #3]
0218  14000003  b         +0x224
021c  d280000a  mov       x10, #0x0
0220  f86a7907  ldr       x7, [x8, x10, lsl #3]
0224  14000002  b         +0x22c
0228  d2800007  mov       x7, #0x0
022c  aa0703e0  mov       x0, x7
0230  f94003f3  ldr       x19, [sp]
0234  f94007f5  ldr       x21, [sp, #0x8]
0238  f9400bf8  ldr       x24, [sp, #0x10]
023c  f9400ffb  ldr       x27, [sp, #0x18]
0240  f94013fd  ldr       x29, [sp, #0x20]
0244  f94017fe  ldr       x30, [sp, #0x28]
0248  910283ff  add       sp, sp, #0xa0
024c  d65f03c0  ret
0250  14000001  b         +0x254
0254  14000001  b         +0x258
0258  d10183ff  sub       sp, sp, #0x60
025c  f90003fd  str       x29, [sp]
0260  f90007fe  str       x30, [sp, #0x8]
0264  1000021d  adr       x29, 0x100001ed4
0268  d2800008  mov       x8, #0x0
026c  eb06011f  cmp       x8, x6
0270  540000e2  b.hs      +0x28c
0274  8b0800aa  add       x10, x5, x8
0278  8b08004b  add       x11, x2, x8
027c  386b680b  ldrb      w11, [x0, x11]
0280  382a686b  strb      w11, [x3, x10]
0284  91000508  add       x8, x8, #0x1
0288  17fffff9  b         +0x26c
028c  aa0603e7  mov       x7, x6
0290  aa0703e0  mov       x0, x7
0294  f94003fd  ldr       x29, [sp]
0298  f94007fe  ldr       x30, [sp, #0x8]
029c  910183ff  add       sp, sp, #0x60
02a0  d65f03c0  ret

batch_gather64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000019ac
0010  d63f03a0  blr       x29
0014  aa0003e7  mov       x7, x0
0018  aa0703e0  mov       x0, x7
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10283ff  sub       sp, sp, #0xa0
0038  f90003f3  str       x19, [sp]
003c  f90007f5  str       x21, [sp, #0x8]
0040  f9000bf8  str       x24, [sp, #0x10]
0044  f9000ffb  str       x27, [sp, #0x18]
0048  f90013fd  str       x29, [sp, #0x20]
004c  f90017fe  str       x30, [sp, #0x28]
0050  1000101d  adr       x29, 0x100001bd0
0054  910183e8  add       x8, sp, #0x60
0058  d280000a  mov       x10, #0x0
005c  f82a7902  str       x2, [x8, x10, lsl #3]
0060  d280002a  mov       x10, #0x1
0064  f82a7905  str       x5, [x8, x10, lsl #3]
0068  d280004a  mov       x10, #0x2
006c  f82a7906  str       x6, [x8, x10, lsl #3]
0070  d280006a  mov       x10, #0x3
0074  d280000b  mov       x11, #0x0
0078  f86b790b  ldr       x11, [x8, x11, lsl #3]
007c  f82a790b  str       x11, [x8, x10, lsl #3]
0080  d280008a  mov       x10, #0x4
0084  f82a7901  str       x1, [x8, x10, lsl #3]
0088  d280008a  mov       x10, #0x4
008c  f86a790a  ldr       x10, [x8, x10, lsl #3]
0090  d280006b  mov       x11, #0x3
0094  f86b790b  ldr       x11, [x8, x11, lsl #3]
0098  eb0b015f  cmp       x10, x11
009c  9a9f27ea  cset      x10, lo
00a0  d280000b  mov       x11, #0x0
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f17ea  cset      x10, eq
00ac  d280008c  mov       x12, #0x4
00b0  f86c790c  ldr       x12, [x8, x12, lsl #3]
00b4  eb0c003f  cmp       x1, x12
00b8  9a9f27eb  cset      x11, lo
00bc  d280000c  mov       x12, #0x0
00c0  eb0c017f  cmp       x11, x12
00c4  9a9f17eb  cset      x11, eq
00c8  8b0b014a  add       x10, x10, x11
00cc  d280004b  mov       x11, #0x2
00d0  eb0b015f  cmp       x10, x11
00d4  9a9f17ea  cset      x10, eq
00d8  b4000a8a  cbz       x10, +0x228
00dc  d28000aa  mov       x10, #0x5
00e0  d280006b  mov       x11, #0x3
00e4  f86b790b  ldr       x11, [x8, x11, lsl #3]
00e8  f82a790b  str       x11, [x8, x10, lsl #3]
00ec  d280002b  mov       x11, #0x1
00f0  f86b790b  ldr       x11, [x8, x11, lsl #3]
00f4  eb0b009f  cmp       x4, x11
00f8  9a9f27ea  cset      x10, lo
00fc  d280000b  mov       x11, #0x0
0100  eb0b015f  cmp       x10, x11
0104  9a9f17ea  cset      x10, eq
0108  d280002c  mov       x12, #0x1
010c  f86c790c  ldr       x12, [x8, x12, lsl #3]
0110  cb0c008b  sub       x11, x4, x12
0114  d280004c  mov       x12, #0x2
0118  f86c790c  ldr       x12, [x8, x12, lsl #3]
011c  eb0c017f  cmp       x11, x12
0120  9a9f27eb  cset      x11, lo
0124  d280000c  mov       x12, #0x0
0128  eb0c017f  cmp       x11, x12
012c  9a9f17eb  cset      x11, eq
0130  8b0b014a  add       x10, x10, x11
0134  d280004b  mov       x11, #0x2
0138  eb0b015f  cmp       x10, x11
013c  9a9f17ea  cset      x10, eq
0140  d280008b  mov       x11, #0x4
0144  f86b790b  ldr       x11, [x8, x11, lsl #3]
0148  d28000ac  mov       x12, #0x5
014c  f86c790c  ldr       x12, [x8, x12, lsl #3]
0150  cb0c016b  sub       x11, x11, x12
0154  d280004c  mov       x12, #0x2
0158  f86c790c  ldr       x12, [x8, x12, lsl #3]
015c  eb0c017f  cmp       x11, x12
0160  9a9f27eb  cset      x11, lo
0164  d280000c  mov       x12, #0x0
0168  eb0c017f  cmp       x11, x12
016c  9a9f17eb  cset      x11, eq
0170  8b0b014a  add       x10, x10, x11
0174  d280004b  mov       x11, #0x2
0178  eb0b015f  cmp       x10, x11
017c  54000501  b.ne      +0x21c
0180  d28000ca  mov       x10, #0x6
0184  d28000ab  mov       x11, #0x5
0188  f86b790b  ldr       x11, [x8, x11, lsl #3]
018c  f82a790b  str       x11, [x8, x10, lsl #3]
0190  d28000aa  mov       x10, #0x5
0194  d28000ab  mov       x11, #0x5
0198  f86b790b  ldr       x11, [x8, x11, lsl #3]
019c  d280004c  mov       x12, #0x2
01a0  f86c790c  ldr       x12, [x8, x12, lsl #3]
01a4  8b0c016b  add       x11, x11, x12
01a8  f82a790b  str       x11, [x8, x10, lsl #3]
01ac  d280002a  mov       x10, #0x1
01b0  f86a790e  ldr       x14, [x8, x10, lsl #3]
01b4  d28000aa  mov       x10, #0x5
01b8  f86a790a  ldr       x10, [x8, x10, lsl #3]
01bc  d100014f  sub       x15, x10, #0x0
01c0  d28000ca  mov       x10, #0x6
01c4  f86a7902  ldr       x2, [x8, x10, lsl #3]
01c8  d280004a  mov       x10, #0x2
01cc  f86a7905  ldr       x5, [x8, x10, lsl #3]
01d0  aa0003f3  mov       x19, x0
01d4  aa0203f5  mov       x21, x2
01d8  aa0503f8  mov       x24, x5
01dc  aa0803fb  mov       x27, x8
01e0  aa0303e0  mov       x0, x3
01e4  aa0403e1  mov       x1, x4
01e8  aa0e03e2  mov       x2, x14
01ec  aa1303e3  mov       x3, x19
01f0  aa0f03e4  mov       x4, x15
01f4  aa1503e5  mov       x5, x21
01f8  aa1803e6  mov       x6, x24
01fc  d63f03a0  blr       x29
0200  aa1b03e8  mov       x8, x27
0204  aa0003e2  mov       x2, x0
0208  d28000ea  mov       x10, #0x7
020c  f82a7902  str       x2, [x8, x10, lsl #3]
0210  d28000aa  mov       x10, #0x5
0214  f86a7907  ldr       x7, [x8, x10, lsl #3]
0218  14000003  b         +0x224
021c  d280000a  mov       x10, #0x0
0220  f86a7907  ldr       x7, [x8, x10, lsl #3]
0224  14000002  b         +0x22c
0228  d2800007  mov       x7, #0x0
022c  aa0703e0  mov       x0, x7
0230  f94003f3  ldr       x19, [sp]
0234  f94007f5  ldr       x21, [sp, #0x8]
0238  f9400bf8  ldr       x24, [sp, #0x10]
023c  f9400ffb  ldr       x27, [sp, #0x18]
0240  f94013fd  ldr       x29, [sp, #0x20]
0244  f94017fe  ldr       x30, [sp, #0x28]
0248  910283ff  add       sp, sp, #0xa0
024c  d65f03c0  ret
0250  14000001  b         +0x254
0254  14000001  b         +0x258
0258  d10183ff  sub       sp, sp, #0x60
025c  f90003fd  str       x29, [sp]
0260  f90007fe  str       x30, [sp, #0x8]
0264  1000021d  adr       x29, 0x100001c24
0268  d2800008  mov       x8, #0x0
026c  eb06011f  cmp       x8, x6
0270  540000e2  b.hs      +0x28c
0274  8b0800aa  add       x10, x5, x8
0278  8b08004b  add       x11, x2, x8
027c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0280  f82a786b  str       x11, [x3, x10, lsl #3]
0284  91000508  add       x8, x8, #0x1
0288  17fffff9  b         +0x26c
028c  aa0603e7  mov       x7, x6
0290  aa0703e0  mov       x0, x7
0294  f94003fd  ldr       x29, [sp]
0298  f94007fe  ldr       x30, [sp, #0x8]
029c  910183ff  add       sp, sp, #0x60
02a0  d65f03c0  ret

batch_window8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000336c
0010  d63f03a0  blr       x29
0014  aa0003e7  mov       x7, x0
0018  aa0703e0  mov       x0, x7
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10243ff  sub       sp, sp, #0x90
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  10000bbd  adr       x29, 0x1000034f4
0044  910183e8  add       x8, sp, #0x60
0048  d28000a9  mov       x9, #0x5
004c  eb05009f  cmp       x4, x5
0050  54000062  b.hs      +0x5c
0054  aa0203e7  mov       x7, x2
0058  14000052  b         +0x1a0
005c  cb05008a  sub       x10, x4, x5
0060  eb06015f  cmp       x10, x6
0064  54000062  b.hs      +0x70
0068  aa0203e7  mov       x7, x2
006c  1400004d  b         +0x1a0
0070  cb02002a  sub       x10, x1, x2
0074  eb06015f  cmp       x10, x6
0078  54000062  b.hs      +0x84
007c  aa0203e7  mov       x7, x2
0080  14000048  b         +0x1a0
0084  d280000a  mov       x10, #0x0
0088  f82a7902  str       x2, [x8, x10, lsl #3]
008c  d280002a  mov       x10, #0x1
0090  f82a7901  str       x1, [x8, x10, lsl #3]
0094  d280002a  mov       x10, #0x1
0098  f86a790a  ldr       x10, [x8, x10, lsl #3]
009c  d280000b  mov       x11, #0x0
00a0  f86b790b  ldr       x11, [x8, x11, lsl #3]
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f27ea  cset      x10, lo
00ac  d280000b  mov       x11, #0x0
00b0  eb0b015f  cmp       x10, x11
00b4  9a9f17ea  cset      x10, eq
00b8  d280002c  mov       x12, #0x1
00bc  f86c790c  ldr       x12, [x8, x12, lsl #3]
00c0  eb0c003f  cmp       x1, x12
00c4  9a9f27eb  cset      x11, lo
00c8  d280000c  mov       x12, #0x0
00cc  eb0c017f  cmp       x11, x12
00d0  9a9f17eb  cset      x11, eq
00d4  8b0b014a  add       x10, x10, x11
00d8  d280004b  mov       x11, #0x2
00dc  eb0b015f  cmp       x10, x11
00e0  9a9f17ea  cset      x10, eq
00e4  b40005ca  cbz       x10, +0x19c
00e8  d280004a  mov       x10, #0x2
00ec  d280000b  mov       x11, #0x0
00f0  f86b790b  ldr       x11, [x8, x11, lsl #3]
00f4  f82a790b  str       x11, [x8, x10, lsl #3]
00f8  d280006a  mov       x10, #0x3
00fc  d280000b  mov       x11, #0x0
0100  f82a790b  str       x11, [x8, x10, lsl #3]
0104  d280006a  mov       x10, #0x3
0108  f86a790a  ldr       x10, [x8, x10, lsl #3]
010c  eb06015f  cmp       x10, x6
0110  54000402  b.hs      +0x190
0114  d280004a  mov       x10, #0x2
0118  f86a790a  ldr       x10, [x8, x10, lsl #3]
011c  d280002b  mov       x11, #0x1
0120  f86b790b  ldr       x11, [x8, x11, lsl #3]
0124  eb0b015f  cmp       x10, x11
0128  54000322  b.hs      +0x18c
012c  d280008a  mov       x10, #0x4
0130  d280006c  mov       x12, #0x3
0134  f86c790c  ldr       x12, [x8, x12, lsl #3]
0138  8b0c00ab  add       x11, x5, x12
013c  386b686b  ldrb      w11, [x3, x11]
0140  f82a790b  str       x11, [x8, x10, lsl #3]
0144  d280004a  mov       x10, #0x2
0148  d280004b  mov       x11, #0x2
014c  f86b790b  ldr       x11, [x8, x11, lsl #3]
0150  d280002c  mov       x12, #0x1
0154  8b0c016b  add       x11, x11, x12
0158  f82a790b  str       x11, [x8, x10, lsl #3]
015c  d280004a  mov       x10, #0x2
0160  f86a790a  ldr       x10, [x8, x10, lsl #3]
0164  d100054a  sub       x10, x10, #0x1
0168  d280008b  mov       x11, #0x4
016c  f86b790b  ldr       x11, [x8, x11, lsl #3]
0170  382a680b  strb      w11, [x0, x10]
0174  d280006a  mov       x10, #0x3
0178  d280006b  mov       x11, #0x3
017c  f86b790b  ldr       x11, [x8, x11, lsl #3]
0180  9100056b  add       x11, x11, #0x1
0184  f82a790b  str       x11, [x8, x10, lsl #3]
0188  14000001  b         +0x18c
018c  17ffffde  b         +0x104
0190  d280004a  mov       x10, #0x2
0194  f86a7907  ldr       x7, [x8, x10, lsl #3]
0198  14000002  b         +0x1a0
019c  d2800007  mov       x7, #0x0
01a0  aa0703e0  mov       x0, x7
01a4  f94003fd  ldr       x29, [sp]
01a8  f94007fe  ldr       x30, [sp, #0x8]
01ac  910243ff  add       sp, sp, #0x90
01b0  d65f03c0  ret

batch_window64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000031ac
0010  d63f03a0  blr       x29
0014  aa0003e7  mov       x7, x0
0018  aa0703e0  mov       x0, x7
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10243ff  sub       sp, sp, #0x90
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  10000bbd  adr       x29, 0x100003334
0044  910183e8  add       x8, sp, #0x60
0048  d28000a9  mov       x9, #0x5
004c  eb05009f  cmp       x4, x5
0050  54000062  b.hs      +0x5c
0054  aa0203e7  mov       x7, x2
0058  14000052  b         +0x1a0
005c  cb05008a  sub       x10, x4, x5
0060  eb06015f  cmp       x10, x6
0064  54000062  b.hs      +0x70
0068  aa0203e7  mov       x7, x2
006c  1400004d  b         +0x1a0
0070  cb02002a  sub       x10, x1, x2
0074  eb06015f  cmp       x10, x6
0078  54000062  b.hs      +0x84
007c  aa0203e7  mov       x7, x2
0080  14000048  b         +0x1a0
0084  d280000a  mov       x10, #0x0
0088  f82a7902  str       x2, [x8, x10, lsl #3]
008c  d280002a  mov       x10, #0x1
0090  f82a7901  str       x1, [x8, x10, lsl #3]
0094  d280002a  mov       x10, #0x1
0098  f86a790a  ldr       x10, [x8, x10, lsl #3]
009c  d280000b  mov       x11, #0x0
00a0  f86b790b  ldr       x11, [x8, x11, lsl #3]
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f27ea  cset      x10, lo
00ac  d280000b  mov       x11, #0x0
00b0  eb0b015f  cmp       x10, x11
00b4  9a9f17ea  cset      x10, eq
00b8  d280002c  mov       x12, #0x1
00bc  f86c790c  ldr       x12, [x8, x12, lsl #3]
00c0  eb0c003f  cmp       x1, x12
00c4  9a9f27eb  cset      x11, lo
00c8  d280000c  mov       x12, #0x0
00cc  eb0c017f  cmp       x11, x12
00d0  9a9f17eb  cset      x11, eq
00d4  8b0b014a  add       x10, x10, x11
00d8  d280004b  mov       x11, #0x2
00dc  eb0b015f  cmp       x10, x11
00e0  9a9f17ea  cset      x10, eq
00e4  b40005ca  cbz       x10, +0x19c
00e8  d280004a  mov       x10, #0x2
00ec  d280000b  mov       x11, #0x0
00f0  f86b790b  ldr       x11, [x8, x11, lsl #3]
00f4  f82a790b  str       x11, [x8, x10, lsl #3]
00f8  d280006a  mov       x10, #0x3
00fc  d280000b  mov       x11, #0x0
0100  f82a790b  str       x11, [x8, x10, lsl #3]
0104  d280006a  mov       x10, #0x3
0108  f86a790a  ldr       x10, [x8, x10, lsl #3]
010c  eb06015f  cmp       x10, x6
0110  54000402  b.hs      +0x190
0114  d280004a  mov       x10, #0x2
0118  f86a790a  ldr       x10, [x8, x10, lsl #3]
011c  d280002b  mov       x11, #0x1
0120  f86b790b  ldr       x11, [x8, x11, lsl #3]
0124  eb0b015f  cmp       x10, x11
0128  54000322  b.hs      +0x18c
012c  d280008a  mov       x10, #0x4
0130  d280006c  mov       x12, #0x3
0134  f86c790c  ldr       x12, [x8, x12, lsl #3]
0138  8b0c00ab  add       x11, x5, x12
013c  f86b786b  ldr       x11, [x3, x11, lsl #3]
0140  f82a790b  str       x11, [x8, x10, lsl #3]
0144  d280004a  mov       x10, #0x2
0148  d280004b  mov       x11, #0x2
014c  f86b790b  ldr       x11, [x8, x11, lsl #3]
0150  d280002c  mov       x12, #0x1
0154  8b0c016b  add       x11, x11, x12
0158  f82a790b  str       x11, [x8, x10, lsl #3]
015c  d280004a  mov       x10, #0x2
0160  f86a790a  ldr       x10, [x8, x10, lsl #3]
0164  d100054a  sub       x10, x10, #0x1
0168  d280008b  mov       x11, #0x4
016c  f86b790b  ldr       x11, [x8, x11, lsl #3]
0170  f82a780b  str       x11, [x0, x10, lsl #3]
0174  d280006a  mov       x10, #0x3
0178  d280006b  mov       x11, #0x3
017c  f86b790b  ldr       x11, [x8, x11, lsl #3]
0180  9100056b  add       x11, x11, #0x1
0184  f82a790b  str       x11, [x8, x10, lsl #3]
0188  14000001  b         +0x18c
018c  17ffffde  b         +0x104
0190  d280004a  mov       x10, #0x2
0194  f86a7907  ldr       x7, [x8, x10, lsl #3]
0198  14000002  b         +0x1a0
019c  d2800007  mov       x7, #0x0
01a0  aa0703e0  mov       x0, x7
01a4  f94003fd  ldr       x29, [sp]
01a8  f94007fe  ldr       x30, [sp, #0x8]
01ac  910243ff  add       sp, sp, #0x90
01b0  d65f03c0  ret

batch_grow_batch8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000021ec
0010  d63f03a0  blr       x29
0014  aa0003e6  mov       x6, x0
0018  aa0603e0  mov       x0, x6
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d102c3ff  sub       sp, sp, #0xb0
0038  f90003f3  str       x19, [sp]
003c  f90007f5  str       x21, [sp, #0x8]
0040  f9000bf8  str       x24, [sp, #0x10]
0044  f9000ffa  str       x26, [sp, #0x18]
0048  f90013fd  str       x29, [sp, #0x20]
004c  f90017fe  str       x30, [sp, #0x28]
0050  100011fd  adr       x29, 0x10000244c
0054  910183e7  add       x7, sp, #0x60
0058  d280000a  mov       x10, #0x0
005c  f82a78e2  str       x2, [x7, x10, lsl #3]
0060  d280002a  mov       x10, #0x1
0064  f82a78e5  str       x5, [x7, x10, lsl #3]
0068  d280000b  mov       x11, #0x0
006c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0070  cb0b002a  sub       x10, x1, x11
0074  eb04015f  cmp       x10, x4
0078  54000082  b.hs      +0x88
007c  d280000a  mov       x10, #0x0
0080  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0084  14000079  b         +0x268
0088  d280004a  mov       x10, #0x2
008c  d280000b  mov       x11, #0x0
0090  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0094  f82a78eb  str       x11, [x7, x10, lsl #3]
0098  d280006a  mov       x10, #0x3
009c  d280002b  mov       x11, #0x1
00a0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00a4  f82a78eb  str       x11, [x7, x10, lsl #3]
00a8  d280006a  mov       x10, #0x3
00ac  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00b0  d280004b  mov       x11, #0x2
00b4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00b8  eb0b015f  cmp       x10, x11
00bc  9a9f27ea  cset      x10, lo
00c0  d280000b  mov       x11, #0x0
00c4  eb0b015f  cmp       x10, x11
00c8  9a9f17ea  cset      x10, eq
00cc  d280006c  mov       x12, #0x3
00d0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00d4  eb0c003f  cmp       x1, x12
00d8  9a9f27eb  cset      x11, lo
00dc  d280000c  mov       x12, #0x0
00e0  eb0c017f  cmp       x11, x12
00e4  9a9f17eb  cset      x11, eq
00e8  8b0b014a  add       x10, x10, x11
00ec  d280004b  mov       x11, #0x2
00f0  eb0b015f  cmp       x10, x11
00f4  9a9f17ea  cset      x10, eq
00f8  b4000b6a  cbz       x10, +0x264
00fc  d280008a  mov       x10, #0x4
0100  d280004b  mov       x11, #0x2
0104  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0108  f82a78eb  str       x11, [x7, x10, lsl #3]
010c  d28000aa  mov       x10, #0x5
0110  d280006b  mov       x11, #0x3
0114  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0118  f82a78eb  str       x11, [x7, x10, lsl #3]
011c  d28000ca  mov       x10, #0x6
0120  d280000b  mov       x11, #0x0
0124  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0128  aa0403ec  mov       x12, x4
012c  8b04016b  add       x11, x11, x4
0130  f82a78eb  str       x11, [x7, x10, lsl #3]
0134  d28000cb  mov       x11, #0x6
0138  f86b78eb  ldr       x11, [x7, x11, lsl #3]
013c  eb0b003f  cmp       x1, x11
0140  9a9f27ea  cset      x10, lo
0144  d280000b  mov       x11, #0x0
0148  eb0b015f  cmp       x10, x11
014c  54000861  b.ne      +0x258
0150  d28000aa  mov       x10, #0x5
0154  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0158  d28000cb  mov       x11, #0x6
015c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0160  eb0b015f  cmp       x10, x11
0164  9a9f27ea  cset      x10, lo
0168  b40000aa  cbz       x10, +0x17c
016c  d28000aa  mov       x10, #0x5
0170  d28000cb  mov       x11, #0x6
0174  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0178  f82a78eb  str       x11, [x7, x10, lsl #3]
017c  d28000ea  mov       x10, #0x7
0180  f82a78e4  str       x4, [x7, x10, lsl #3]
0184  d28000aa  mov       x10, #0x5
0188  f86a78ea  ldr       x10, [x7, x10, lsl #3]
018c  d280008b  mov       x11, #0x4
0190  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0194  cb0b014a  sub       x10, x10, x11
0198  d28000eb  mov       x11, #0x7
019c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01a0  eb0b015f  cmp       x10, x11
01a4  9a9f27ea  cset      x10, lo
01a8  d280000b  mov       x11, #0x0
01ac  eb0b015f  cmp       x10, x11
01b0  540004e1  b.ne      +0x24c
01b4  d280010a  mov       x10, #0x8
01b8  d280008b  mov       x11, #0x4
01bc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01c0  f82a78eb  str       x11, [x7, x10, lsl #3]
01c4  d280008a  mov       x10, #0x4
01c8  d280008b  mov       x11, #0x4
01cc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01d0  d28000ec  mov       x12, #0x7
01d4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
01d8  8b0c016b  add       x11, x11, x12
01dc  f82a78eb  str       x11, [x7, x10, lsl #3]
01e0  d280000e  mov       x14, #0x0
01e4  d280008a  mov       x10, #0x4
01e8  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01ec  d100014f  sub       x15, x10, #0x0
01f0  d280010a  mov       x10, #0x8
01f4  f86a78e2  ldr       x2, [x7, x10, lsl #3]
01f8  d28000ea  mov       x10, #0x7
01fc  f86a78e5  ldr       x5, [x7, x10, lsl #3]
0200  aa0003f3  mov       x19, x0
0204  aa0203f5  mov       x21, x2
0208  aa0503f8  mov       x24, x5
020c  aa0703fa  mov       x26, x7
0210  aa0303e0  mov       x0, x3
0214  aa0403e1  mov       x1, x4
0218  aa0e03e2  mov       x2, x14
021c  aa1303e3  mov       x3, x19
0220  aa0f03e4  mov       x4, x15
0224  aa1503e5  mov       x5, x21
0228  aa1803e6  mov       x6, x24
022c  d63f03a0  blr       x29
0230  aa1a03e7  mov       x7, x26
0234  aa0003e2  mov       x2, x0
0238  d280012a  mov       x10, #0x9
023c  f82a78e2  str       x2, [x7, x10, lsl #3]
0240  d280008a  mov       x10, #0x4
0244  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0248  14000003  b         +0x254
024c  d280000a  mov       x10, #0x0
0250  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0254  14000003  b         +0x260
0258  d280000a  mov       x10, #0x0
025c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0260  14000002  b         +0x268
0264  d2800006  mov       x6, #0x0
0268  aa0603e0  mov       x0, x6
026c  f94003f3  ldr       x19, [sp]
0270  f94007f5  ldr       x21, [sp, #0x8]
0274  f9400bf8  ldr       x24, [sp, #0x10]
0278  f9400ffa  ldr       x26, [sp, #0x18]
027c  f94013fd  ldr       x29, [sp, #0x20]
0280  f94017fe  ldr       x30, [sp, #0x28]
0284  9102c3ff  add       sp, sp, #0xb0
0288  d65f03c0  ret
028c  14000001  b         +0x290
0290  14000001  b         +0x294
0294  d10183ff  sub       sp, sp, #0x60
0298  f90003fd  str       x29, [sp]
029c  f90007fe  str       x30, [sp, #0x8]
02a0  1000021d  adr       x29, 0x1000024a0
02a4  d2800008  mov       x8, #0x0
02a8  eb06011f  cmp       x8, x6
02ac  540000e2  b.hs      +0x2c8
02b0  8b0800aa  add       x10, x5, x8
02b4  8b08004b  add       x11, x2, x8
02b8  386b680b  ldrb      w11, [x0, x11]
02bc  382a686b  strb      w11, [x3, x10]
02c0  91000508  add       x8, x8, #0x1
02c4  17fffff9  b         +0x2a8
02c8  aa0603e7  mov       x7, x6
02cc  aa0703e0  mov       x0, x7
02d0  f94003fd  ldr       x29, [sp]
02d4  f94007fe  ldr       x30, [sp, #0x8]
02d8  910183ff  add       sp, sp, #0x60
02dc  d65f03c0  ret

batch_grow_batch64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001f0c
0010  d63f03a0  blr       x29
0014  aa0003e6  mov       x6, x0
0018  aa0603e0  mov       x0, x6
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d102c3ff  sub       sp, sp, #0xb0
0038  f90003f3  str       x19, [sp]
003c  f90007f5  str       x21, [sp, #0x8]
0040  f9000bf8  str       x24, [sp, #0x10]
0044  f9000ffa  str       x26, [sp, #0x18]
0048  f90013fd  str       x29, [sp, #0x20]
004c  f90017fe  str       x30, [sp, #0x28]
0050  100011fd  adr       x29, 0x10000216c
0054  910183e7  add       x7, sp, #0x60
0058  d280000a  mov       x10, #0x0
005c  f82a78e2  str       x2, [x7, x10, lsl #3]
0060  d280002a  mov       x10, #0x1
0064  f82a78e5  str       x5, [x7, x10, lsl #3]
0068  d280000b  mov       x11, #0x0
006c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0070  cb0b002a  sub       x10, x1, x11
0074  eb04015f  cmp       x10, x4
0078  54000082  b.hs      +0x88
007c  d280000a  mov       x10, #0x0
0080  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0084  14000079  b         +0x268
0088  d280004a  mov       x10, #0x2
008c  d280000b  mov       x11, #0x0
0090  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0094  f82a78eb  str       x11, [x7, x10, lsl #3]
0098  d280006a  mov       x10, #0x3
009c  d280002b  mov       x11, #0x1
00a0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00a4  f82a78eb  str       x11, [x7, x10, lsl #3]
00a8  d280006a  mov       x10, #0x3
00ac  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00b0  d280004b  mov       x11, #0x2
00b4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00b8  eb0b015f  cmp       x10, x11
00bc  9a9f27ea  cset      x10, lo
00c0  d280000b  mov       x11, #0x0
00c4  eb0b015f  cmp       x10, x11
00c8  9a9f17ea  cset      x10, eq
00cc  d280006c  mov       x12, #0x3
00d0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00d4  eb0c003f  cmp       x1, x12
00d8  9a9f27eb  cset      x11, lo
00dc  d280000c  mov       x12, #0x0
00e0  eb0c017f  cmp       x11, x12
00e4  9a9f17eb  cset      x11, eq
00e8  8b0b014a  add       x10, x10, x11
00ec  d280004b  mov       x11, #0x2
00f0  eb0b015f  cmp       x10, x11
00f4  9a9f17ea  cset      x10, eq
00f8  b4000b6a  cbz       x10, +0x264
00fc  d280008a  mov       x10, #0x4
0100  d280004b  mov       x11, #0x2
0104  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0108  f82a78eb  str       x11, [x7, x10, lsl #3]
010c  d28000aa  mov       x10, #0x5
0110  d280006b  mov       x11, #0x3
0114  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0118  f82a78eb  str       x11, [x7, x10, lsl #3]
011c  d28000ca  mov       x10, #0x6
0120  d280000b  mov       x11, #0x0
0124  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0128  aa0403ec  mov       x12, x4
012c  8b04016b  add       x11, x11, x4
0130  f82a78eb  str       x11, [x7, x10, lsl #3]
0134  d28000cb  mov       x11, #0x6
0138  f86b78eb  ldr       x11, [x7, x11, lsl #3]
013c  eb0b003f  cmp       x1, x11
0140  9a9f27ea  cset      x10, lo
0144  d280000b  mov       x11, #0x0
0148  eb0b015f  cmp       x10, x11
014c  54000861  b.ne      +0x258
0150  d28000aa  mov       x10, #0x5
0154  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0158  d28000cb  mov       x11, #0x6
015c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0160  eb0b015f  cmp       x10, x11
0164  9a9f27ea  cset      x10, lo
0168  b40000aa  cbz       x10, +0x17c
016c  d28000aa  mov       x10, #0x5
0170  d28000cb  mov       x11, #0x6
0174  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0178  f82a78eb  str       x11, [x7, x10, lsl #3]
017c  d28000ea  mov       x10, #0x7
0180  f82a78e4  str       x4, [x7, x10, lsl #3]
0184  d28000aa  mov       x10, #0x5
0188  f86a78ea  ldr       x10, [x7, x10, lsl #3]
018c  d280008b  mov       x11, #0x4
0190  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0194  cb0b014a  sub       x10, x10, x11
0198  d28000eb  mov       x11, #0x7
019c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01a0  eb0b015f  cmp       x10, x11
01a4  9a9f27ea  cset      x10, lo
01a8  d280000b  mov       x11, #0x0
01ac  eb0b015f  cmp       x10, x11
01b0  540004e1  b.ne      +0x24c
01b4  d280010a  mov       x10, #0x8
01b8  d280008b  mov       x11, #0x4
01bc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01c0  f82a78eb  str       x11, [x7, x10, lsl #3]
01c4  d280008a  mov       x10, #0x4
01c8  d280008b  mov       x11, #0x4
01cc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01d0  d28000ec  mov       x12, #0x7
01d4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
01d8  8b0c016b  add       x11, x11, x12
01dc  f82a78eb  str       x11, [x7, x10, lsl #3]
01e0  d280000e  mov       x14, #0x0
01e4  d280008a  mov       x10, #0x4
01e8  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01ec  d100014f  sub       x15, x10, #0x0
01f0  d280010a  mov       x10, #0x8
01f4  f86a78e2  ldr       x2, [x7, x10, lsl #3]
01f8  d28000ea  mov       x10, #0x7
01fc  f86a78e5  ldr       x5, [x7, x10, lsl #3]
0200  aa0003f3  mov       x19, x0
0204  aa0203f5  mov       x21, x2
0208  aa0503f8  mov       x24, x5
020c  aa0703fa  mov       x26, x7
0210  aa0303e0  mov       x0, x3
0214  aa0403e1  mov       x1, x4
0218  aa0e03e2  mov       x2, x14
021c  aa1303e3  mov       x3, x19
0220  aa0f03e4  mov       x4, x15
0224  aa1503e5  mov       x5, x21
0228  aa1803e6  mov       x6, x24
022c  d63f03a0  blr       x29
0230  aa1a03e7  mov       x7, x26
0234  aa0003e2  mov       x2, x0
0238  d280012a  mov       x10, #0x9
023c  f82a78e2  str       x2, [x7, x10, lsl #3]
0240  d280008a  mov       x10, #0x4
0244  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0248  14000003  b         +0x254
024c  d280000a  mov       x10, #0x0
0250  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0254  14000003  b         +0x260
0258  d280000a  mov       x10, #0x0
025c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0260  14000002  b         +0x268
0264  d2800006  mov       x6, #0x0
0268  aa0603e0  mov       x0, x6
026c  f94003f3  ldr       x19, [sp]
0270  f94007f5  ldr       x21, [sp, #0x8]
0274  f9400bf8  ldr       x24, [sp, #0x10]
0278  f9400ffa  ldr       x26, [sp, #0x18]
027c  f94013fd  ldr       x29, [sp, #0x20]
0280  f94017fe  ldr       x30, [sp, #0x28]
0284  9102c3ff  add       sp, sp, #0xb0
0288  d65f03c0  ret
028c  14000001  b         +0x290
0290  14000001  b         +0x294
0294  d10183ff  sub       sp, sp, #0x60
0298  f90003fd  str       x29, [sp]
029c  f90007fe  str       x30, [sp, #0x8]
02a0  1000021d  adr       x29, 0x1000021c0
02a4  d2800008  mov       x8, #0x0
02a8  eb06011f  cmp       x8, x6
02ac  540000e2  b.hs      +0x2c8
02b0  8b0800aa  add       x10, x5, x8
02b4  8b08004b  add       x11, x2, x8
02b8  f86b780b  ldr       x11, [x0, x11, lsl #3]
02bc  f82a786b  str       x11, [x3, x10, lsl #3]
02c0  91000508  add       x8, x8, #0x1
02c4  17fffff9  b         +0x2a8
02c8  aa0603e7  mov       x7, x6
02cc  aa0703e0  mov       x0, x7
02d0  f94003fd  ldr       x29, [sp]
02d4  f94007fe  ldr       x30, [sp, #0x8]
02d8  910183ff  add       sp, sp, #0x60
02dc  d65f03c0  ret

batch_replace_tail8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100002efc
0010  d63f03a0  blr       x29
0014  aa0003e6  mov       x6, x0
0018  aa0603e0  mov       x0, x6
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d102c3ff  sub       sp, sp, #0xb0
0038  f90003f3  str       x19, [sp]
003c  f90007f5  str       x21, [sp, #0x8]
0040  f9000bf8  str       x24, [sp, #0x10]
0044  f9000ffa  str       x26, [sp, #0x18]
0048  f90013fd  str       x29, [sp, #0x20]
004c  f90017fe  str       x30, [sp, #0x28]
0050  1000105d  adr       x29, 0x100003128
0054  910183e7  add       x7, sp, #0x60
0058  d280000a  mov       x10, #0x0
005c  f82a78e2  str       x2, [x7, x10, lsl #3]
0060  d280002a  mov       x10, #0x1
0064  f82a78e5  str       x5, [x7, x10, lsl #3]
0068  d280002b  mov       x11, #0x1
006c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0070  cb0b002a  sub       x10, x1, x11
0074  eb04015f  cmp       x10, x4
0078  54000082  b.hs      +0x88
007c  d280000a  mov       x10, #0x0
0080  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0084  1400006c  b         +0x234
0088  d280004a  mov       x10, #0x2
008c  d280000b  mov       x11, #0x0
0090  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0094  f82a78eb  str       x11, [x7, x10, lsl #3]
0098  d280006a  mov       x10, #0x3
009c  f82a78e1  str       x1, [x7, x10, lsl #3]
00a0  d280006a  mov       x10, #0x3
00a4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00a8  d280004b  mov       x11, #0x2
00ac  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00b0  eb0b015f  cmp       x10, x11
00b4  9a9f27ea  cset      x10, lo
00b8  d280000b  mov       x11, #0x0
00bc  eb0b015f  cmp       x10, x11
00c0  9a9f17ea  cset      x10, eq
00c4  d280006c  mov       x12, #0x3
00c8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00cc  eb0c003f  cmp       x1, x12
00d0  9a9f27eb  cset      x11, lo
00d4  d280000c  mov       x12, #0x0
00d8  eb0c017f  cmp       x11, x12
00dc  9a9f17eb  cset      x11, eq
00e0  8b0b014a  add       x10, x10, x11
00e4  d280004b  mov       x11, #0x2
00e8  eb0b015f  cmp       x10, x11
00ec  9a9f17ea  cset      x10, eq
00f0  b4000a0a  cbz       x10, +0x230
00f4  d280008a  mov       x10, #0x4
00f8  d280004b  mov       x11, #0x2
00fc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0100  f82a78eb  str       x11, [x7, x10, lsl #3]
0104  d28000aa  mov       x10, #0x5
0108  d280002b  mov       x11, #0x1
010c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0110  f82a78eb  str       x11, [x7, x10, lsl #3]
0114  d280008a  mov       x10, #0x4
0118  f86a78ea  ldr       x10, [x7, x10, lsl #3]
011c  d28000ab  mov       x11, #0x5
0120  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0124  eb0b015f  cmp       x10, x11
0128  9a9f27ea  cset      x10, lo
012c  d280000b  mov       x11, #0x0
0130  eb0b015f  cmp       x10, x11
0134  54000781  b.ne      +0x224
0138  d280008a  mov       x10, #0x4
013c  d28000ab  mov       x11, #0x5
0140  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0144  f82a78eb  str       x11, [x7, x10, lsl #3]
0148  d28000ca  mov       x10, #0x6
014c  f82a78e4  str       x4, [x7, x10, lsl #3]
0150  d280006a  mov       x10, #0x3
0154  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0158  d280008b  mov       x11, #0x4
015c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0160  cb0b014a  sub       x10, x10, x11
0164  d28000cb  mov       x11, #0x6
0168  f86b78eb  ldr       x11, [x7, x11, lsl #3]
016c  eb0b015f  cmp       x10, x11
0170  9a9f27ea  cset      x10, lo
0174  d280000b  mov       x11, #0x0
0178  eb0b015f  cmp       x10, x11
017c  540004e1  b.ne      +0x218
0180  d28000ea  mov       x10, #0x7
0184  d280008b  mov       x11, #0x4
0188  f86b78eb  ldr       x11, [x7, x11, lsl #3]
018c  f82a78eb  str       x11, [x7, x10, lsl #3]
0190  d280008a  mov       x10, #0x4
0194  d280008b  mov       x11, #0x4
0198  f86b78eb  ldr       x11, [x7, x11, lsl #3]
019c  d28000cc  mov       x12, #0x6
01a0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
01a4  8b0c016b  add       x11, x11, x12
01a8  f82a78eb  str       x11, [x7, x10, lsl #3]
01ac  d280000e  mov       x14, #0x0
01b0  d280008a  mov       x10, #0x4
01b4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01b8  d100014f  sub       x15, x10, #0x0
01bc  d28000ea  mov       x10, #0x7
01c0  f86a78e2  ldr       x2, [x7, x10, lsl #3]
01c4  d28000ca  mov       x10, #0x6
01c8  f86a78e5  ldr       x5, [x7, x10, lsl #3]
01cc  aa0003f3  mov       x19, x0
01d0  aa0203f5  mov       x21, x2
01d4  aa0503f8  mov       x24, x5
01d8  aa0703fa  mov       x26, x7
01dc  aa0303e0  mov       x0, x3
01e0  aa0403e1  mov       x1, x4
01e4  aa0e03e2  mov       x2, x14
01e8  aa1303e3  mov       x3, x19
01ec  aa0f03e4  mov       x4, x15
01f0  aa1503e5  mov       x5, x21
01f4  aa1803e6  mov       x6, x24
01f8  d63f03a0  blr       x29
01fc  aa1a03e7  mov       x7, x26
0200  aa0003e2  mov       x2, x0
0204  d280010a  mov       x10, #0x8
0208  f82a78e2  str       x2, [x7, x10, lsl #3]
020c  d280008a  mov       x10, #0x4
0210  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0214  14000003  b         +0x220
0218  d280000a  mov       x10, #0x0
021c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0220  14000003  b         +0x22c
0224  d280000a  mov       x10, #0x0
0228  f86a78e6  ldr       x6, [x7, x10, lsl #3]
022c  14000002  b         +0x234
0230  d2800006  mov       x6, #0x0
0234  aa0603e0  mov       x0, x6
0238  f94003f3  ldr       x19, [sp]
023c  f94007f5  ldr       x21, [sp, #0x8]
0240  f9400bf8  ldr       x24, [sp, #0x10]
0244  f9400ffa  ldr       x26, [sp, #0x18]
0248  f94013fd  ldr       x29, [sp, #0x20]
024c  f94017fe  ldr       x30, [sp, #0x28]
0250  9102c3ff  add       sp, sp, #0xb0
0254  d65f03c0  ret
0258  14000001  b         +0x25c
025c  14000001  b         +0x260
0260  d10183ff  sub       sp, sp, #0x60
0264  f90003fd  str       x29, [sp]
0268  f90007fe  str       x30, [sp, #0x8]
026c  1000021d  adr       x29, 0x10000317c
0270  d2800008  mov       x8, #0x0
0274  eb06011f  cmp       x8, x6
0278  540000e2  b.hs      +0x294
027c  8b0800aa  add       x10, x5, x8
0280  8b08004b  add       x11, x2, x8
0284  386b680b  ldrb      w11, [x0, x11]
0288  382a686b  strb      w11, [x3, x10]
028c  91000508  add       x8, x8, #0x1
0290  17fffff9  b         +0x274
0294  aa0603e7  mov       x7, x6
0298  aa0703e0  mov       x0, x7
029c  f94003fd  ldr       x29, [sp]
02a0  f94007fe  ldr       x30, [sp, #0x8]
02a4  910183ff  add       sp, sp, #0x60
02a8  d65f03c0  ret

batch_replace_tail64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100002c4c
0010  d63f03a0  blr       x29
0014  aa0003e6  mov       x6, x0
0018  aa0603e0  mov       x0, x6
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d102c3ff  sub       sp, sp, #0xb0
0038  f90003f3  str       x19, [sp]
003c  f90007f5  str       x21, [sp, #0x8]
0040  f9000bf8  str       x24, [sp, #0x10]
0044  f9000ffa  str       x26, [sp, #0x18]
0048  f90013fd  str       x29, [sp, #0x20]
004c  f90017fe  str       x30, [sp, #0x28]
0050  1000105d  adr       x29, 0x100002e78
0054  910183e7  add       x7, sp, #0x60
0058  d280000a  mov       x10, #0x0
005c  f82a78e2  str       x2, [x7, x10, lsl #3]
0060  d280002a  mov       x10, #0x1
0064  f82a78e5  str       x5, [x7, x10, lsl #3]
0068  d280002b  mov       x11, #0x1
006c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0070  cb0b002a  sub       x10, x1, x11
0074  eb04015f  cmp       x10, x4
0078  54000082  b.hs      +0x88
007c  d280000a  mov       x10, #0x0
0080  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0084  1400006c  b         +0x234
0088  d280004a  mov       x10, #0x2
008c  d280000b  mov       x11, #0x0
0090  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0094  f82a78eb  str       x11, [x7, x10, lsl #3]
0098  d280006a  mov       x10, #0x3
009c  f82a78e1  str       x1, [x7, x10, lsl #3]
00a0  d280006a  mov       x10, #0x3
00a4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00a8  d280004b  mov       x11, #0x2
00ac  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00b0  eb0b015f  cmp       x10, x11
00b4  9a9f27ea  cset      x10, lo
00b8  d280000b  mov       x11, #0x0
00bc  eb0b015f  cmp       x10, x11
00c0  9a9f17ea  cset      x10, eq
00c4  d280006c  mov       x12, #0x3
00c8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00cc  eb0c003f  cmp       x1, x12
00d0  9a9f27eb  cset      x11, lo
00d4  d280000c  mov       x12, #0x0
00d8  eb0c017f  cmp       x11, x12
00dc  9a9f17eb  cset      x11, eq
00e0  8b0b014a  add       x10, x10, x11
00e4  d280004b  mov       x11, #0x2
00e8  eb0b015f  cmp       x10, x11
00ec  9a9f17ea  cset      x10, eq
00f0  b4000a0a  cbz       x10, +0x230
00f4  d280008a  mov       x10, #0x4
00f8  d280004b  mov       x11, #0x2
00fc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0100  f82a78eb  str       x11, [x7, x10, lsl #3]
0104  d28000aa  mov       x10, #0x5
0108  d280002b  mov       x11, #0x1
010c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0110  f82a78eb  str       x11, [x7, x10, lsl #3]
0114  d280008a  mov       x10, #0x4
0118  f86a78ea  ldr       x10, [x7, x10, lsl #3]
011c  d28000ab  mov       x11, #0x5
0120  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0124  eb0b015f  cmp       x10, x11
0128  9a9f27ea  cset      x10, lo
012c  d280000b  mov       x11, #0x0
0130  eb0b015f  cmp       x10, x11
0134  54000781  b.ne      +0x224
0138  d280008a  mov       x10, #0x4
013c  d28000ab  mov       x11, #0x5
0140  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0144  f82a78eb  str       x11, [x7, x10, lsl #3]
0148  d28000ca  mov       x10, #0x6
014c  f82a78e4  str       x4, [x7, x10, lsl #3]
0150  d280006a  mov       x10, #0x3
0154  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0158  d280008b  mov       x11, #0x4
015c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0160  cb0b014a  sub       x10, x10, x11
0164  d28000cb  mov       x11, #0x6
0168  f86b78eb  ldr       x11, [x7, x11, lsl #3]
016c  eb0b015f  cmp       x10, x11
0170  9a9f27ea  cset      x10, lo
0174  d280000b  mov       x11, #0x0
0178  eb0b015f  cmp       x10, x11
017c  540004e1  b.ne      +0x218
0180  d28000ea  mov       x10, #0x7
0184  d280008b  mov       x11, #0x4
0188  f86b78eb  ldr       x11, [x7, x11, lsl #3]
018c  f82a78eb  str       x11, [x7, x10, lsl #3]
0190  d280008a  mov       x10, #0x4
0194  d280008b  mov       x11, #0x4
0198  f86b78eb  ldr       x11, [x7, x11, lsl #3]
019c  d28000cc  mov       x12, #0x6
01a0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
01a4  8b0c016b  add       x11, x11, x12
01a8  f82a78eb  str       x11, [x7, x10, lsl #3]
01ac  d280000e  mov       x14, #0x0
01b0  d280008a  mov       x10, #0x4
01b4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01b8  d100014f  sub       x15, x10, #0x0
01bc  d28000ea  mov       x10, #0x7
01c0  f86a78e2  ldr       x2, [x7, x10, lsl #3]
01c4  d28000ca  mov       x10, #0x6
01c8  f86a78e5  ldr       x5, [x7, x10, lsl #3]
01cc  aa0003f3  mov       x19, x0
01d0  aa0203f5  mov       x21, x2
01d4  aa0503f8  mov       x24, x5
01d8  aa0703fa  mov       x26, x7
01dc  aa0303e0  mov       x0, x3
01e0  aa0403e1  mov       x1, x4
01e4  aa0e03e2  mov       x2, x14
01e8  aa1303e3  mov       x3, x19
01ec  aa0f03e4  mov       x4, x15
01f0  aa1503e5  mov       x5, x21
01f4  aa1803e6  mov       x6, x24
01f8  d63f03a0  blr       x29
01fc  aa1a03e7  mov       x7, x26
0200  aa0003e2  mov       x2, x0
0204  d280010a  mov       x10, #0x8
0208  f82a78e2  str       x2, [x7, x10, lsl #3]
020c  d280008a  mov       x10, #0x4
0210  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0214  14000003  b         +0x220
0218  d280000a  mov       x10, #0x0
021c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0220  14000003  b         +0x22c
0224  d280000a  mov       x10, #0x0
0228  f86a78e6  ldr       x6, [x7, x10, lsl #3]
022c  14000002  b         +0x234
0230  d2800006  mov       x6, #0x0
0234  aa0603e0  mov       x0, x6
0238  f94003f3  ldr       x19, [sp]
023c  f94007f5  ldr       x21, [sp, #0x8]
0240  f9400bf8  ldr       x24, [sp, #0x10]
0244  f9400ffa  ldr       x26, [sp, #0x18]
0248  f94013fd  ldr       x29, [sp, #0x20]
024c  f94017fe  ldr       x30, [sp, #0x28]
0250  9102c3ff  add       sp, sp, #0xb0
0254  d65f03c0  ret
0258  14000001  b         +0x25c
025c  14000001  b         +0x260
0260  d10183ff  sub       sp, sp, #0x60
0264  f90003fd  str       x29, [sp]
0268  f90007fe  str       x30, [sp, #0x8]
026c  1000021d  adr       x29, 0x100002ecc
0270  d2800008  mov       x8, #0x0
0274  eb06011f  cmp       x8, x6
0278  540000e2  b.hs      +0x294
027c  8b0800aa  add       x10, x5, x8
0280  8b08004b  add       x11, x2, x8
0284  f86b780b  ldr       x11, [x0, x11, lsl #3]
0288  f82a786b  str       x11, [x3, x10, lsl #3]
028c  91000508  add       x8, x8, #0x1
0290  17fffff9  b         +0x274
0294  aa0603e7  mov       x7, x6
0298  aa0703e0  mov       x0, x7
029c  f94003fd  ldr       x29, [sp]
02a0  f94007fe  ldr       x30, [sp, #0x8]
02a4  910183ff  add       sp, sp, #0x60
02a8  d65f03c0  ret
