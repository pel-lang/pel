bench_floor:
0000  d65f03c0  ret

rows_push16:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000018ec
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
004c  10000c7d  adr       x29, 0x100001a98
0050  910183e6  add       x6, sp, #0x60
0054  d280000a  mov       x10, #0x0
0058  f82a78c2  str       x2, [x6, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  d280000b  mov       x11, #0x0
0064  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0068  d37ff96b  lsl       x11, x11, #1
006c  f82a78cb  str       x11, [x6, x10, lsl #3]
0070  d280004a  mov       x10, #0x2
0074  d280002b  mov       x11, #0x1
0078  f86b78cb  ldr       x11, [x6, x11, lsl #3]
007c  f82a78cb  str       x11, [x6, x10, lsl #3]
0080  d280006a  mov       x10, #0x3
0084  f82a78c1  str       x1, [x6, x10, lsl #3]
0088  d280006a  mov       x10, #0x3
008c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0090  d280004b  mov       x11, #0x2
0094  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0098  eb0b015f  cmp       x10, x11
009c  9a9f27ea  cset      x10, lo
00a0  d280000b  mov       x11, #0x0
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f17ea  cset      x10, eq
00ac  d280006c  mov       x12, #0x3
00b0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00b4  eb0c003f  cmp       x1, x12
00b8  9a9f27eb  cset      x11, lo
00bc  d280000c  mov       x12, #0x0
00c0  eb0c017f  cmp       x11, x12
00c4  9a9f17eb  cset      x11, eq
00c8  8b0b014a  add       x10, x10, x11
00cc  d280004b  mov       x11, #0x2
00d0  eb0b015f  cmp       x10, x11
00d4  540006e1  b.ne      +0x1b0
00d8  d280008a  mov       x10, #0x4
00dc  d280004b  mov       x11, #0x2
00e0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00e4  f82a78cb  str       x11, [x6, x10, lsl #3]
00e8  d28000aa  mov       x10, #0x5
00ec  f82a78c4  str       x4, [x6, x10, lsl #3]
00f0  d280006a  mov       x10, #0x3
00f4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00f8  d280008b  mov       x11, #0x4
00fc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0100  cb0b014a  sub       x10, x10, x11
0104  d28000ab  mov       x11, #0x5
0108  f86b78cb  ldr       x11, [x6, x11, lsl #3]
010c  eb0b015f  cmp       x10, x11
0110  540004a3  b.lo      +0x1a4
0114  d28000ca  mov       x10, #0x6
0118  d280008b  mov       x11, #0x4
011c  f86b78cc  ldr       x12, [x6, x11, lsl #3]
0120  f82a78cc  str       x12, [x6, x10, lsl #3]
0124  f86b78ca  ldr       x10, [x6, x11, lsl #3]
0128  d28000ac  mov       x12, #0x5
012c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0130  8b0c014a  add       x10, x10, x12
0134  f82b78ca  str       x10, [x6, x11, lsl #3]
0138  d280000d  mov       x13, #0x0
013c  d280008a  mov       x10, #0x4
0140  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0144  d100014e  sub       x14, x10, #0x0
0148  d28000ca  mov       x10, #0x6
014c  f86a78cf  ldr       x15, [x6, x10, lsl #3]
0150  d28000aa  mov       x10, #0x5
0154  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0158  aa0003f3  mov       x19, x0
015c  aa0203f5  mov       x21, x2
0160  aa0603f9  mov       x25, x6
0164  aa0303e0  mov       x0, x3
0168  aa0403e1  mov       x1, x4
016c  aa0d03e2  mov       x2, x13
0170  aa1303e3  mov       x3, x19
0174  aa0e03e4  mov       x4, x14
0178  aa0f03e5  mov       x5, x15
017c  aa1503e6  mov       x6, x21
0180  d63f03a0  blr       x29
0184  aa1903e6  mov       x6, x25
0188  aa0003e2  mov       x2, x0
018c  d28000ea  mov       x10, #0x7
0190  f82a78c2  str       x2, [x6, x10, lsl #3]
0194  d280000a  mov       x10, #0x0
0198  f86a78ca  ldr       x10, [x6, x10, lsl #3]
019c  91000545  add       x5, x10, #0x1
01a0  14000003  b         +0x1ac
01a4  d280000a  mov       x10, #0x0
01a8  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01ac  14000003  b         +0x1b8
01b0  d280000a  mov       x10, #0x0
01b4  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01b8  aa0503e0  mov       x0, x5
01bc  f94003f3  ldr       x19, [sp]
01c0  f94007f5  ldr       x21, [sp, #0x8]
01c4  f9400bf9  ldr       x25, [sp, #0x10]
01c8  f9400ffd  ldr       x29, [sp, #0x18]
01cc  f94013fe  ldr       x30, [sp, #0x20]
01d0  910283ff  add       sp, sp, #0xa0
01d4  d65f03c0  ret
01d8  14000001  b         +0x1dc
01dc  14000001  b         +0x1e0
01e0  d2800008  mov       x8, #0x0
01e4  eb06011f  cmp       x8, x6
01e8  540001e2  b.hs      +0x224
01ec  8b0800aa  add       x10, x5, x8
01f0  8b08004b  add       x11, x2, x8
01f4  d280010c  mov       x12, #0x8
01f8  cb0800cd  sub       x13, x6, x8
01fc  eb0c01bf  cmp       x13, x12
0200  540000a3  b.lo      +0x214
0204  f86b680b  ldr       x11, [x0, x11]
0208  f82a686b  str       x11, [x3, x10]
020c  91002108  add       x8, x8, #0x8
0210  17fffff5  b         +0x1e4
0214  386b680b  ldrb      w11, [x0, x11]
0218  382a686b  strb      w11, [x3, x10]
021c  91000508  add       x8, x8, #0x1
0220  17fffff1  b         +0x1e4
0224  aa0603e0  mov       x0, x6
0228  d65f03c0  ret

rows_get16:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000174c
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
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  100001dd  adr       x29, 0x100001798
0044  d37ff846  lsl       x6, x2, #1
0048  d2800007  mov       x7, #0x0
004c  d2800048  mov       x8, #0x2
0050  aa0603e2  mov       x2, x6
0054  aa0703e5  mov       x5, x7
0058  aa0803e6  mov       x6, x8
005c  d63f03a0  blr       x29
0060  aa0003e5  mov       x5, x0
0064  aa0503e0  mov       x0, x5
0068  f94003fd  ldr       x29, [sp]
006c  f94007fe  ldr       x30, [sp, #0x8]
0070  910183ff  add       sp, sp, #0x60
0074  d65f03c0  ret
0078  14000001  b         +0x7c
007c  14000001  b         +0x80
0080  d2800008  mov       x8, #0x0
0084  eb06011f  cmp       x8, x6
0088  540001e2  b.hs      +0xc4
008c  8b0800aa  add       x10, x5, x8
0090  8b08004b  add       x11, x2, x8
0094  d280010c  mov       x12, #0x8
0098  cb0800cd  sub       x13, x6, x8
009c  eb0c01bf  cmp       x13, x12
00a0  540000a3  b.lo      +0xb4
00a4  f86b680b  ldr       x11, [x0, x11]
00a8  f82a686b  str       x11, [x3, x10]
00ac  91002108  add       x8, x8, #0x8
00b0  17fffff5  b         +0x84
00b4  386b680b  ldrb      w11, [x0, x11]
00b8  382a686b  strb      w11, [x3, x10]
00bc  91000508  add       x8, x8, #0x1
00c0  17fffff1  b         +0x84
00c4  aa0603e0  mov       x0, x6
00c8  d65f03c0  ret

rows_set16:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001d4c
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
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  100002dd  adr       x29, 0x100001dc0
004c  d37ff846  lsl       x6, x2, #1
0050  d2800007  mov       x7, #0x0
0054  d2800048  mov       x8, #0x2
0058  aa0003f3  mov       x19, x0
005c  aa0103f4  mov       x20, x1
0060  aa0303e0  mov       x0, x3
0064  aa0403e1  mov       x1, x4
0068  aa0703e2  mov       x2, x7
006c  aa1303e3  mov       x3, x19
0070  aa1403e4  mov       x4, x20
0074  aa0603e5  mov       x5, x6
0078  aa0803e6  mov       x6, x8
007c  d63f03a0  blr       x29
0080  aa0003e5  mov       x5, x0
0084  aa0503e0  mov       x0, x5
0088  f94003f3  ldr       x19, [sp]
008c  f94007f4  ldr       x20, [sp, #0x8]
0090  f9400bfd  ldr       x29, [sp, #0x10]
0094  f9400ffe  ldr       x30, [sp, #0x18]
0098  910183ff  add       sp, sp, #0x60
009c  d65f03c0  ret
00a0  14000001  b         +0xa4
00a4  14000001  b         +0xa8
00a8  d2800008  mov       x8, #0x0
00ac  eb06011f  cmp       x8, x6
00b0  540001e2  b.hs      +0xec
00b4  8b0800aa  add       x10, x5, x8
00b8  8b08004b  add       x11, x2, x8
00bc  d280010c  mov       x12, #0x8
00c0  cb0800cd  sub       x13, x6, x8
00c4  eb0c01bf  cmp       x13, x12
00c8  540000a3  b.lo      +0xdc
00cc  f86b680b  ldr       x11, [x0, x11]
00d0  f82a686b  str       x11, [x3, x10]
00d4  91002108  add       x8, x8, #0x8
00d8  17fffff5  b         +0xac
00dc  386b680b  ldrb      w11, [x0, x11]
00e0  382a686b  strb      w11, [x3, x10]
00e4  91000508  add       x8, x8, #0x1
00e8  17fffff1  b         +0xac
00ec  aa0603e0  mov       x0, x6
00f0  d65f03c0  ret

rows_push32:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001b1c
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
004c  10000c7d  adr       x29, 0x100001cc8
0050  910183e6  add       x6, sp, #0x60
0054  d280000a  mov       x10, #0x0
0058  f82a78c2  str       x2, [x6, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  d280000b  mov       x11, #0x0
0064  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0068  d37ef56b  lsl       x11, x11, #2
006c  f82a78cb  str       x11, [x6, x10, lsl #3]
0070  d280004a  mov       x10, #0x2
0074  d280002b  mov       x11, #0x1
0078  f86b78cb  ldr       x11, [x6, x11, lsl #3]
007c  f82a78cb  str       x11, [x6, x10, lsl #3]
0080  d280006a  mov       x10, #0x3
0084  f82a78c1  str       x1, [x6, x10, lsl #3]
0088  d280006a  mov       x10, #0x3
008c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0090  d280004b  mov       x11, #0x2
0094  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0098  eb0b015f  cmp       x10, x11
009c  9a9f27ea  cset      x10, lo
00a0  d280000b  mov       x11, #0x0
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f17ea  cset      x10, eq
00ac  d280006c  mov       x12, #0x3
00b0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00b4  eb0c003f  cmp       x1, x12
00b8  9a9f27eb  cset      x11, lo
00bc  d280000c  mov       x12, #0x0
00c0  eb0c017f  cmp       x11, x12
00c4  9a9f17eb  cset      x11, eq
00c8  8b0b014a  add       x10, x10, x11
00cc  d280004b  mov       x11, #0x2
00d0  eb0b015f  cmp       x10, x11
00d4  540006e1  b.ne      +0x1b0
00d8  d280008a  mov       x10, #0x4
00dc  d280004b  mov       x11, #0x2
00e0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00e4  f82a78cb  str       x11, [x6, x10, lsl #3]
00e8  d28000aa  mov       x10, #0x5
00ec  f82a78c4  str       x4, [x6, x10, lsl #3]
00f0  d280006a  mov       x10, #0x3
00f4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00f8  d280008b  mov       x11, #0x4
00fc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0100  cb0b014a  sub       x10, x10, x11
0104  d28000ab  mov       x11, #0x5
0108  f86b78cb  ldr       x11, [x6, x11, lsl #3]
010c  eb0b015f  cmp       x10, x11
0110  540004a3  b.lo      +0x1a4
0114  d28000ca  mov       x10, #0x6
0118  d280008b  mov       x11, #0x4
011c  f86b78cc  ldr       x12, [x6, x11, lsl #3]
0120  f82a78cc  str       x12, [x6, x10, lsl #3]
0124  f86b78ca  ldr       x10, [x6, x11, lsl #3]
0128  d28000ac  mov       x12, #0x5
012c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0130  8b0c014a  add       x10, x10, x12
0134  f82b78ca  str       x10, [x6, x11, lsl #3]
0138  d280000d  mov       x13, #0x0
013c  d280008a  mov       x10, #0x4
0140  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0144  d100014e  sub       x14, x10, #0x0
0148  d28000ca  mov       x10, #0x6
014c  f86a78cf  ldr       x15, [x6, x10, lsl #3]
0150  d28000aa  mov       x10, #0x5
0154  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0158  aa0003f3  mov       x19, x0
015c  aa0203f5  mov       x21, x2
0160  aa0603f9  mov       x25, x6
0164  aa0303e0  mov       x0, x3
0168  aa0403e1  mov       x1, x4
016c  aa0d03e2  mov       x2, x13
0170  aa1303e3  mov       x3, x19
0174  aa0e03e4  mov       x4, x14
0178  aa0f03e5  mov       x5, x15
017c  aa1503e6  mov       x6, x21
0180  d63f03a0  blr       x29
0184  aa1903e6  mov       x6, x25
0188  aa0003e2  mov       x2, x0
018c  d28000ea  mov       x10, #0x7
0190  f82a78c2  str       x2, [x6, x10, lsl #3]
0194  d280000a  mov       x10, #0x0
0198  f86a78ca  ldr       x10, [x6, x10, lsl #3]
019c  91000545  add       x5, x10, #0x1
01a0  14000003  b         +0x1ac
01a4  d280000a  mov       x10, #0x0
01a8  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01ac  14000003  b         +0x1b8
01b0  d280000a  mov       x10, #0x0
01b4  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01b8  aa0503e0  mov       x0, x5
01bc  f94003f3  ldr       x19, [sp]
01c0  f94007f5  ldr       x21, [sp, #0x8]
01c4  f9400bf9  ldr       x25, [sp, #0x10]
01c8  f9400ffd  ldr       x29, [sp, #0x18]
01cc  f94013fe  ldr       x30, [sp, #0x20]
01d0  910283ff  add       sp, sp, #0xa0
01d4  d65f03c0  ret
01d8  14000001  b         +0x1dc
01dc  14000001  b         +0x1e0
01e0  d2800008  mov       x8, #0x0
01e4  eb06011f  cmp       x8, x6
01e8  540001e2  b.hs      +0x224
01ec  8b0800aa  add       x10, x5, x8
01f0  8b08004b  add       x11, x2, x8
01f4  d280010c  mov       x12, #0x8
01f8  cb0800cd  sub       x13, x6, x8
01fc  eb0c01bf  cmp       x13, x12
0200  540000a3  b.lo      +0x214
0204  f86b680b  ldr       x11, [x0, x11]
0208  f82a686b  str       x11, [x3, x10]
020c  91002108  add       x8, x8, #0x8
0210  17fffff5  b         +0x1e4
0214  386b680b  ldrb      w11, [x0, x11]
0218  382a686b  strb      w11, [x3, x10]
021c  91000508  add       x8, x8, #0x1
0220  17fffff1  b         +0x1e4
0224  aa0603e0  mov       x0, x6
0228  d65f03c0  ret

rows_get32:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000181c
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
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  100001dd  adr       x29, 0x100001868
0044  d37ef446  lsl       x6, x2, #2
0048  d2800007  mov       x7, #0x0
004c  d2800088  mov       x8, #0x4
0050  aa0603e2  mov       x2, x6
0054  aa0703e5  mov       x5, x7
0058  aa0803e6  mov       x6, x8
005c  d63f03a0  blr       x29
0060  aa0003e5  mov       x5, x0
0064  aa0503e0  mov       x0, x5
0068  f94003fd  ldr       x29, [sp]
006c  f94007fe  ldr       x30, [sp, #0x8]
0070  910183ff  add       sp, sp, #0x60
0074  d65f03c0  ret
0078  14000001  b         +0x7c
007c  14000001  b         +0x80
0080  d2800008  mov       x8, #0x0
0084  eb06011f  cmp       x8, x6
0088  540001e2  b.hs      +0xc4
008c  8b0800aa  add       x10, x5, x8
0090  8b08004b  add       x11, x2, x8
0094  d280010c  mov       x12, #0x8
0098  cb0800cd  sub       x13, x6, x8
009c  eb0c01bf  cmp       x13, x12
00a0  540000a3  b.lo      +0xb4
00a4  f86b680b  ldr       x11, [x0, x11]
00a8  f82a686b  str       x11, [x3, x10]
00ac  91002108  add       x8, x8, #0x8
00b0  17fffff5  b         +0x84
00b4  386b680b  ldrb      w11, [x0, x11]
00b8  382a686b  strb      w11, [x3, x10]
00bc  91000508  add       x8, x8, #0x1
00c0  17fffff1  b         +0x84
00c4  aa0603e0  mov       x0, x6
00c8  d65f03c0  ret

rows_set32:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001e4c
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
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  100002dd  adr       x29, 0x100001ec0
004c  d37ef446  lsl       x6, x2, #2
0050  d2800007  mov       x7, #0x0
0054  d2800088  mov       x8, #0x4
0058  aa0003f3  mov       x19, x0
005c  aa0103f4  mov       x20, x1
0060  aa0303e0  mov       x0, x3
0064  aa0403e1  mov       x1, x4
0068  aa0703e2  mov       x2, x7
006c  aa1303e3  mov       x3, x19
0070  aa1403e4  mov       x4, x20
0074  aa0603e5  mov       x5, x6
0078  aa0803e6  mov       x6, x8
007c  d63f03a0  blr       x29
0080  aa0003e5  mov       x5, x0
0084  aa0503e0  mov       x0, x5
0088  f94003f3  ldr       x19, [sp]
008c  f94007f4  ldr       x20, [sp, #0x8]
0090  f9400bfd  ldr       x29, [sp, #0x10]
0094  f9400ffe  ldr       x30, [sp, #0x18]
0098  910183ff  add       sp, sp, #0x60
009c  d65f03c0  ret
00a0  14000001  b         +0xa4
00a4  14000001  b         +0xa8
00a8  d2800008  mov       x8, #0x0
00ac  eb06011f  cmp       x8, x6
00b0  540001e2  b.hs      +0xec
00b4  8b0800aa  add       x10, x5, x8
00b8  8b08004b  add       x11, x2, x8
00bc  d280010c  mov       x12, #0x8
00c0  cb0800cd  sub       x13, x6, x8
00c4  eb0c01bf  cmp       x13, x12
00c8  540000a3  b.lo      +0xdc
00cc  f86b680b  ldr       x11, [x0, x11]
00d0  f82a686b  str       x11, [x3, x10]
00d4  91002108  add       x8, x8, #0x8
00d8  17fffff5  b         +0xac
00dc  386b680b  ldrb      w11, [x0, x11]
00e0  382a686b  strb      w11, [x3, x10]
00e4  91000508  add       x8, x8, #0x1
00e8  17fffff1  b         +0xac
00ec  aa0603e0  mov       x0, x6
00f0  d65f03c0  ret
