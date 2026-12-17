bench_floor:
0000  d65f03c0  ret

rows_push16:
0000  d10283ff  sub       sp, sp, #0xa0
0004  f90003f3  str       x19, [sp]
0008  f90007f5  str       x21, [sp, #0x8]
000c  f9000bf9  str       x25, [sp, #0x10]
0010  f9000ffd  str       x29, [sp, #0x18]
0014  f90013fe  str       x30, [sp, #0x20]
0018  10000c7d  adr       x29, 0x100001a04
001c  910183e6  add       x6, sp, #0x60
0020  d280000a  mov       x10, #0x0
0024  f82a78c2  str       x2, [x6, x10, lsl #3]
0028  d280002a  mov       x10, #0x1
002c  d280000b  mov       x11, #0x0
0030  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0034  d37ff96b  lsl       x11, x11, #1
0038  f82a78cb  str       x11, [x6, x10, lsl #3]
003c  d280004a  mov       x10, #0x2
0040  d280002b  mov       x11, #0x1
0044  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0048  f82a78cb  str       x11, [x6, x10, lsl #3]
004c  d280006a  mov       x10, #0x3
0050  f82a78c1  str       x1, [x6, x10, lsl #3]
0054  d280006a  mov       x10, #0x3
0058  f86a78ca  ldr       x10, [x6, x10, lsl #3]
005c  d280004b  mov       x11, #0x2
0060  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0064  eb0b015f  cmp       x10, x11
0068  9a9f27ea  cset      x10, lo
006c  d280000b  mov       x11, #0x0
0070  eb0b015f  cmp       x10, x11
0074  9a9f17ea  cset      x10, eq
0078  d280006c  mov       x12, #0x3
007c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0080  eb0c003f  cmp       x1, x12
0084  9a9f27eb  cset      x11, lo
0088  d280000c  mov       x12, #0x0
008c  eb0c017f  cmp       x11, x12
0090  9a9f17eb  cset      x11, eq
0094  8b0b014a  add       x10, x10, x11
0098  d280004b  mov       x11, #0x2
009c  eb0b015f  cmp       x10, x11
00a0  540006e1  b.ne      +0x17c
00a4  d280008a  mov       x10, #0x4
00a8  d280004b  mov       x11, #0x2
00ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00b0  f82a78cb  str       x11, [x6, x10, lsl #3]
00b4  d28000aa  mov       x10, #0x5
00b8  f82a78c4  str       x4, [x6, x10, lsl #3]
00bc  d280006a  mov       x10, #0x3
00c0  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00c4  d280008b  mov       x11, #0x4
00c8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00cc  cb0b014a  sub       x10, x10, x11
00d0  d28000ab  mov       x11, #0x5
00d4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00d8  eb0b015f  cmp       x10, x11
00dc  540004a3  b.lo      +0x170
00e0  d28000ca  mov       x10, #0x6
00e4  d280008b  mov       x11, #0x4
00e8  f86b78cc  ldr       x12, [x6, x11, lsl #3]
00ec  f82a78cc  str       x12, [x6, x10, lsl #3]
00f0  f86b78ca  ldr       x10, [x6, x11, lsl #3]
00f4  d28000ac  mov       x12, #0x5
00f8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00fc  8b0c014a  add       x10, x10, x12
0100  f82b78ca  str       x10, [x6, x11, lsl #3]
0104  d280000d  mov       x13, #0x0
0108  d280008a  mov       x10, #0x4
010c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0110  d100014e  sub       x14, x10, #0x0
0114  d28000ca  mov       x10, #0x6
0118  f86a78cf  ldr       x15, [x6, x10, lsl #3]
011c  d28000aa  mov       x10, #0x5
0120  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0124  aa0003f3  mov       x19, x0
0128  aa0203f5  mov       x21, x2
012c  aa0603f9  mov       x25, x6
0130  aa0303e0  mov       x0, x3
0134  aa0403e1  mov       x1, x4
0138  aa0d03e2  mov       x2, x13
013c  aa1303e3  mov       x3, x19
0140  aa0e03e4  mov       x4, x14
0144  aa0f03e5  mov       x5, x15
0148  aa1503e6  mov       x6, x21
014c  d63f03a0  blr       x29
0150  aa1903e6  mov       x6, x25
0154  aa0003e2  mov       x2, x0
0158  d28000ea  mov       x10, #0x7
015c  f82a78c2  str       x2, [x6, x10, lsl #3]
0160  d280000a  mov       x10, #0x0
0164  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0168  91000545  add       x5, x10, #0x1
016c  14000003  b         +0x178
0170  d280000a  mov       x10, #0x0
0174  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0178  14000003  b         +0x184
017c  d280000a  mov       x10, #0x0
0180  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0184  aa0503e0  mov       x0, x5
0188  f94003f3  ldr       x19, [sp]
018c  f94007f5  ldr       x21, [sp, #0x8]
0190  f9400bf9  ldr       x25, [sp, #0x10]
0194  f9400ffd  ldr       x29, [sp, #0x18]
0198  f94013fe  ldr       x30, [sp, #0x20]
019c  910283ff  add       sp, sp, #0xa0
01a0  d65f03c0  ret
01a4  14000001  b         +0x1a8
01a8  14000001  b         +0x1ac
01ac  d2800008  mov       x8, #0x0
01b0  eb06011f  cmp       x8, x6
01b4  540001e2  b.hs      +0x1f0
01b8  8b0800aa  add       x10, x5, x8
01bc  8b08004b  add       x11, x2, x8
01c0  d280010c  mov       x12, #0x8
01c4  cb0800cd  sub       x13, x6, x8
01c8  eb0c01bf  cmp       x13, x12
01cc  540000a3  b.lo      +0x1e0
01d0  f86b680b  ldr       x11, [x0, x11]
01d4  f82a686b  str       x11, [x3, x10]
01d8  91002108  add       x8, x8, #0x8
01dc  17fffff5  b         +0x1b0
01e0  386b680b  ldrb      w11, [x0, x11]
01e4  382a686b  strb      w11, [x3, x10]
01e8  91000508  add       x8, x8, #0x1
01ec  17fffff1  b         +0x1b0
01f0  aa0603e0  mov       x0, x6
01f4  d65f03c0  ret

rows_get16:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001dd  adr       x29, 0x100001764
0010  d37ff846  lsl       x6, x2, #1
0014  d2800007  mov       x7, #0x0
0018  d2800048  mov       x8, #0x2
001c  aa0603e2  mov       x2, x6
0020  aa0703e5  mov       x5, x7
0024  aa0803e6  mov       x6, x8
0028  d63f03a0  blr       x29
002c  aa0003e5  mov       x5, x0
0030  aa0503e0  mov       x0, x5
0034  f94003fd  ldr       x29, [sp]
0038  f94007fe  ldr       x30, [sp, #0x8]
003c  910183ff  add       sp, sp, #0x60
0040  d65f03c0  ret
0044  14000001  b         +0x48
0048  14000001  b         +0x4c
004c  d2800008  mov       x8, #0x0
0050  eb06011f  cmp       x8, x6
0054  540001e2  b.hs      +0x90
0058  8b0800aa  add       x10, x5, x8
005c  8b08004b  add       x11, x2, x8
0060  d280010c  mov       x12, #0x8
0064  cb0800cd  sub       x13, x6, x8
0068  eb0c01bf  cmp       x13, x12
006c  540000a3  b.lo      +0x80
0070  f86b680b  ldr       x11, [x0, x11]
0074  f82a686b  str       x11, [x3, x10]
0078  91002108  add       x8, x8, #0x8
007c  17fffff5  b         +0x50
0080  386b680b  ldrb      w11, [x0, x11]
0084  382a686b  strb      w11, [x3, x10]
0088  91000508  add       x8, x8, #0x1
008c  17fffff1  b         +0x50
0090  aa0603e0  mov       x0, x6
0094  d65f03c0  ret

rows_set16:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007f4  str       x20, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  100002dd  adr       x29, 0x100001ccc
0018  d37ff846  lsl       x6, x2, #1
001c  d2800007  mov       x7, #0x0
0020  d2800048  mov       x8, #0x2
0024  aa0003f3  mov       x19, x0
0028  aa0103f4  mov       x20, x1
002c  aa0303e0  mov       x0, x3
0030  aa0403e1  mov       x1, x4
0034  aa0703e2  mov       x2, x7
0038  aa1303e3  mov       x3, x19
003c  aa1403e4  mov       x4, x20
0040  aa0603e5  mov       x5, x6
0044  aa0803e6  mov       x6, x8
0048  d63f03a0  blr       x29
004c  aa0003e5  mov       x5, x0
0050  aa0503e0  mov       x0, x5
0054  f94003f3  ldr       x19, [sp]
0058  f94007f4  ldr       x20, [sp, #0x8]
005c  f9400bfd  ldr       x29, [sp, #0x10]
0060  f9400ffe  ldr       x30, [sp, #0x18]
0064  910183ff  add       sp, sp, #0x60
0068  d65f03c0  ret
006c  14000001  b         +0x70
0070  14000001  b         +0x74
0074  d2800008  mov       x8, #0x0
0078  eb06011f  cmp       x8, x6
007c  540001e2  b.hs      +0xb8
0080  8b0800aa  add       x10, x5, x8
0084  8b08004b  add       x11, x2, x8
0088  d280010c  mov       x12, #0x8
008c  cb0800cd  sub       x13, x6, x8
0090  eb0c01bf  cmp       x13, x12
0094  540000a3  b.lo      +0xa8
0098  f86b680b  ldr       x11, [x0, x11]
009c  f82a686b  str       x11, [x3, x10]
00a0  91002108  add       x8, x8, #0x8
00a4  17fffff5  b         +0x78
00a8  386b680b  ldrb      w11, [x0, x11]
00ac  382a686b  strb      w11, [x3, x10]
00b0  91000508  add       x8, x8, #0x1
00b4  17fffff1  b         +0x78
00b8  aa0603e0  mov       x0, x6
00bc  d65f03c0  ret

rows_push32:
0000  d10283ff  sub       sp, sp, #0xa0
0004  f90003f3  str       x19, [sp]
0008  f90007f5  str       x21, [sp, #0x8]
000c  f9000bf9  str       x25, [sp, #0x10]
0010  f9000ffd  str       x29, [sp, #0x18]
0014  f90013fe  str       x30, [sp, #0x20]
0018  10000c7d  adr       x29, 0x100001c04
001c  910183e6  add       x6, sp, #0x60
0020  d280000a  mov       x10, #0x0
0024  f82a78c2  str       x2, [x6, x10, lsl #3]
0028  d280002a  mov       x10, #0x1
002c  d280000b  mov       x11, #0x0
0030  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0034  d37ef56b  lsl       x11, x11, #2
0038  f82a78cb  str       x11, [x6, x10, lsl #3]
003c  d280004a  mov       x10, #0x2
0040  d280002b  mov       x11, #0x1
0044  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0048  f82a78cb  str       x11, [x6, x10, lsl #3]
004c  d280006a  mov       x10, #0x3
0050  f82a78c1  str       x1, [x6, x10, lsl #3]
0054  d280006a  mov       x10, #0x3
0058  f86a78ca  ldr       x10, [x6, x10, lsl #3]
005c  d280004b  mov       x11, #0x2
0060  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0064  eb0b015f  cmp       x10, x11
0068  9a9f27ea  cset      x10, lo
006c  d280000b  mov       x11, #0x0
0070  eb0b015f  cmp       x10, x11
0074  9a9f17ea  cset      x10, eq
0078  d280006c  mov       x12, #0x3
007c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0080  eb0c003f  cmp       x1, x12
0084  9a9f27eb  cset      x11, lo
0088  d280000c  mov       x12, #0x0
008c  eb0c017f  cmp       x11, x12
0090  9a9f17eb  cset      x11, eq
0094  8b0b014a  add       x10, x10, x11
0098  d280004b  mov       x11, #0x2
009c  eb0b015f  cmp       x10, x11
00a0  540006e1  b.ne      +0x17c
00a4  d280008a  mov       x10, #0x4
00a8  d280004b  mov       x11, #0x2
00ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00b0  f82a78cb  str       x11, [x6, x10, lsl #3]
00b4  d28000aa  mov       x10, #0x5
00b8  f82a78c4  str       x4, [x6, x10, lsl #3]
00bc  d280006a  mov       x10, #0x3
00c0  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00c4  d280008b  mov       x11, #0x4
00c8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00cc  cb0b014a  sub       x10, x10, x11
00d0  d28000ab  mov       x11, #0x5
00d4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00d8  eb0b015f  cmp       x10, x11
00dc  540004a3  b.lo      +0x170
00e0  d28000ca  mov       x10, #0x6
00e4  d280008b  mov       x11, #0x4
00e8  f86b78cc  ldr       x12, [x6, x11, lsl #3]
00ec  f82a78cc  str       x12, [x6, x10, lsl #3]
00f0  f86b78ca  ldr       x10, [x6, x11, lsl #3]
00f4  d28000ac  mov       x12, #0x5
00f8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00fc  8b0c014a  add       x10, x10, x12
0100  f82b78ca  str       x10, [x6, x11, lsl #3]
0104  d280000d  mov       x13, #0x0
0108  d280008a  mov       x10, #0x4
010c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0110  d100014e  sub       x14, x10, #0x0
0114  d28000ca  mov       x10, #0x6
0118  f86a78cf  ldr       x15, [x6, x10, lsl #3]
011c  d28000aa  mov       x10, #0x5
0120  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0124  aa0003f3  mov       x19, x0
0128  aa0203f5  mov       x21, x2
012c  aa0603f9  mov       x25, x6
0130  aa0303e0  mov       x0, x3
0134  aa0403e1  mov       x1, x4
0138  aa0d03e2  mov       x2, x13
013c  aa1303e3  mov       x3, x19
0140  aa0e03e4  mov       x4, x14
0144  aa0f03e5  mov       x5, x15
0148  aa1503e6  mov       x6, x21
014c  d63f03a0  blr       x29
0150  aa1903e6  mov       x6, x25
0154  aa0003e2  mov       x2, x0
0158  d28000ea  mov       x10, #0x7
015c  f82a78c2  str       x2, [x6, x10, lsl #3]
0160  d280000a  mov       x10, #0x0
0164  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0168  91000545  add       x5, x10, #0x1
016c  14000003  b         +0x178
0170  d280000a  mov       x10, #0x0
0174  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0178  14000003  b         +0x184
017c  d280000a  mov       x10, #0x0
0180  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0184  aa0503e0  mov       x0, x5
0188  f94003f3  ldr       x19, [sp]
018c  f94007f5  ldr       x21, [sp, #0x8]
0190  f9400bf9  ldr       x25, [sp, #0x10]
0194  f9400ffd  ldr       x29, [sp, #0x18]
0198  f94013fe  ldr       x30, [sp, #0x20]
019c  910283ff  add       sp, sp, #0xa0
01a0  d65f03c0  ret
01a4  14000001  b         +0x1a8
01a8  14000001  b         +0x1ac
01ac  d2800008  mov       x8, #0x0
01b0  eb06011f  cmp       x8, x6
01b4  540001e2  b.hs      +0x1f0
01b8  8b0800aa  add       x10, x5, x8
01bc  8b08004b  add       x11, x2, x8
01c0  d280010c  mov       x12, #0x8
01c4  cb0800cd  sub       x13, x6, x8
01c8  eb0c01bf  cmp       x13, x12
01cc  540000a3  b.lo      +0x1e0
01d0  f86b680b  ldr       x11, [x0, x11]
01d4  f82a686b  str       x11, [x3, x10]
01d8  91002108  add       x8, x8, #0x8
01dc  17fffff5  b         +0x1b0
01e0  386b680b  ldrb      w11, [x0, x11]
01e4  382a686b  strb      w11, [x3, x10]
01e8  91000508  add       x8, x8, #0x1
01ec  17fffff1  b         +0x1b0
01f0  aa0603e0  mov       x0, x6
01f4  d65f03c0  ret

rows_get32:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001dd  adr       x29, 0x100001804
0010  d37ef446  lsl       x6, x2, #2
0014  d2800007  mov       x7, #0x0
0018  d2800088  mov       x8, #0x4
001c  aa0603e2  mov       x2, x6
0020  aa0703e5  mov       x5, x7
0024  aa0803e6  mov       x6, x8
0028  d63f03a0  blr       x29
002c  aa0003e5  mov       x5, x0
0030  aa0503e0  mov       x0, x5
0034  f94003fd  ldr       x29, [sp]
0038  f94007fe  ldr       x30, [sp, #0x8]
003c  910183ff  add       sp, sp, #0x60
0040  d65f03c0  ret
0044  14000001  b         +0x48
0048  14000001  b         +0x4c
004c  d2800008  mov       x8, #0x0
0050  eb06011f  cmp       x8, x6
0054  540001e2  b.hs      +0x90
0058  8b0800aa  add       x10, x5, x8
005c  8b08004b  add       x11, x2, x8
0060  d280010c  mov       x12, #0x8
0064  cb0800cd  sub       x13, x6, x8
0068  eb0c01bf  cmp       x13, x12
006c  540000a3  b.lo      +0x80
0070  f86b680b  ldr       x11, [x0, x11]
0074  f82a686b  str       x11, [x3, x10]
0078  91002108  add       x8, x8, #0x8
007c  17fffff5  b         +0x50
0080  386b680b  ldrb      w11, [x0, x11]
0084  382a686b  strb      w11, [x3, x10]
0088  91000508  add       x8, x8, #0x1
008c  17fffff1  b         +0x50
0090  aa0603e0  mov       x0, x6
0094  d65f03c0  ret

rows_set32:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007f4  str       x20, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  100002dd  adr       x29, 0x100001d8c
0018  d37ef446  lsl       x6, x2, #2
001c  d2800007  mov       x7, #0x0
0020  d2800088  mov       x8, #0x4
0024  aa0003f3  mov       x19, x0
0028  aa0103f4  mov       x20, x1
002c  aa0303e0  mov       x0, x3
0030  aa0403e1  mov       x1, x4
0034  aa0703e2  mov       x2, x7
0038  aa1303e3  mov       x3, x19
003c  aa1403e4  mov       x4, x20
0040  aa0603e5  mov       x5, x6
0044  aa0803e6  mov       x6, x8
0048  d63f03a0  blr       x29
004c  aa0003e5  mov       x5, x0
0050  aa0503e0  mov       x0, x5
0054  f94003f3  ldr       x19, [sp]
0058  f94007f4  ldr       x20, [sp, #0x8]
005c  f9400bfd  ldr       x29, [sp, #0x10]
0060  f9400ffe  ldr       x30, [sp, #0x18]
0064  910183ff  add       sp, sp, #0x60
0068  d65f03c0  ret
006c  14000001  b         +0x70
0070  14000001  b         +0x74
0074  d2800008  mov       x8, #0x0
0078  eb06011f  cmp       x8, x6
007c  540001e2  b.hs      +0xb8
0080  8b0800aa  add       x10, x5, x8
0084  8b08004b  add       x11, x2, x8
0088  d280010c  mov       x12, #0x8
008c  cb0800cd  sub       x13, x6, x8
0090  eb0c01bf  cmp       x13, x12
0094  540000a3  b.lo      +0xa8
0098  f86b680b  ldr       x11, [x0, x11]
009c  f82a686b  str       x11, [x3, x10]
00a0  91002108  add       x8, x8, #0x8
00a4  17fffff5  b         +0x78
00a8  386b680b  ldrb      w11, [x0, x11]
00ac  382a686b  strb      w11, [x3, x10]
00b0  91000508  add       x8, x8, #0x1
00b4  17fffff1  b         +0x78
00b8  aa0603e0  mov       x0, x6
00bc  d65f03c0  ret
