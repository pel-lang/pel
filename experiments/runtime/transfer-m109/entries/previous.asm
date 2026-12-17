bench_floor:
0000  d65f03c0  ret

entries_pushitem:
0000  d10283ff  sub       sp, sp, #0xa0
0004  f90003f3  str       x19, [sp]
0008  f90007f5  str       x21, [sp, #0x8]
000c  f9000bf9  str       x25, [sp, #0x10]
0010  f9000ffd  str       x29, [sp, #0x18]
0014  f90013fe  str       x30, [sp, #0x20]
0018  10000c7d  adr       x29, 0x100001b34
001c  910183e6  add       x6, sp, #0x60
0020  d280000a  mov       x10, #0x0
0024  f82a78c2  str       x2, [x6, x10, lsl #3]
0028  d280002a  mov       x10, #0x1
002c  d280000b  mov       x11, #0x0
0030  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0034  d37ced6b  lsl       x11, x11, #4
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

entries_getitem:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001dd  adr       x29, 0x100001814
0010  d37cec46  lsl       x6, x2, #4
0014  d2800007  mov       x7, #0x0
0018  d2800208  mov       x8, #0x10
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

entries_setitem:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007f4  str       x20, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  100002dd  adr       x29, 0x100001dfc
0018  d37cec46  lsl       x6, x2, #4
001c  d2800007  mov       x7, #0x0
0020  d2800208  mov       x8, #0x10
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

entries_pushwire:
0000  d10283ff  sub       sp, sp, #0xa0
0004  f90003f3  str       x19, [sp]
0008  f90007f5  str       x21, [sp, #0x8]
000c  f9000bf9  str       x25, [sp, #0x10]
0010  f9000ffd  str       x29, [sp, #0x18]
0014  f90013fe  str       x30, [sp, #0x20]
0018  10000c9d  adr       x29, 0x100001d38
001c  910183e6  add       x6, sp, #0x60
0020  d280000a  mov       x10, #0x0
0024  f82a78c2  str       x2, [x6, x10, lsl #3]
0028  d280002a  mov       x10, #0x1
002c  d280000b  mov       x11, #0x0
0030  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0034  d28000ac  mov       x12, #0x5
0038  9b0c7d6b  mul       x11, x11, x12
003c  f82a78cb  str       x11, [x6, x10, lsl #3]
0040  d280004a  mov       x10, #0x2
0044  d280002b  mov       x11, #0x1
0048  f86b78cb  ldr       x11, [x6, x11, lsl #3]
004c  f82a78cb  str       x11, [x6, x10, lsl #3]
0050  d280006a  mov       x10, #0x3
0054  f82a78c1  str       x1, [x6, x10, lsl #3]
0058  d280006a  mov       x10, #0x3
005c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0060  d280004b  mov       x11, #0x2
0064  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0068  eb0b015f  cmp       x10, x11
006c  9a9f27ea  cset      x10, lo
0070  d280000b  mov       x11, #0x0
0074  eb0b015f  cmp       x10, x11
0078  9a9f17ea  cset      x10, eq
007c  d280006c  mov       x12, #0x3
0080  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0084  eb0c003f  cmp       x1, x12
0088  9a9f27eb  cset      x11, lo
008c  d280000c  mov       x12, #0x0
0090  eb0c017f  cmp       x11, x12
0094  9a9f17eb  cset      x11, eq
0098  8b0b014a  add       x10, x10, x11
009c  d280004b  mov       x11, #0x2
00a0  eb0b015f  cmp       x10, x11
00a4  540006e1  b.ne      +0x180
00a8  d280008a  mov       x10, #0x4
00ac  d280004b  mov       x11, #0x2
00b0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00b4  f82a78cb  str       x11, [x6, x10, lsl #3]
00b8  d28000aa  mov       x10, #0x5
00bc  f82a78c4  str       x4, [x6, x10, lsl #3]
00c0  d280006a  mov       x10, #0x3
00c4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00c8  d280008b  mov       x11, #0x4
00cc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00d0  cb0b014a  sub       x10, x10, x11
00d4  d28000ab  mov       x11, #0x5
00d8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00dc  eb0b015f  cmp       x10, x11
00e0  540004a3  b.lo      +0x174
00e4  d28000ca  mov       x10, #0x6
00e8  d280008b  mov       x11, #0x4
00ec  f86b78cc  ldr       x12, [x6, x11, lsl #3]
00f0  f82a78cc  str       x12, [x6, x10, lsl #3]
00f4  f86b78ca  ldr       x10, [x6, x11, lsl #3]
00f8  d28000ac  mov       x12, #0x5
00fc  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0100  8b0c014a  add       x10, x10, x12
0104  f82b78ca  str       x10, [x6, x11, lsl #3]
0108  d280000d  mov       x13, #0x0
010c  d280008a  mov       x10, #0x4
0110  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0114  d100014e  sub       x14, x10, #0x0
0118  d28000ca  mov       x10, #0x6
011c  f86a78cf  ldr       x15, [x6, x10, lsl #3]
0120  d28000aa  mov       x10, #0x5
0124  f86a78c2  ldr       x2, [x6, x10, lsl #3]
0128  aa0003f3  mov       x19, x0
012c  aa0203f5  mov       x21, x2
0130  aa0603f9  mov       x25, x6
0134  aa0303e0  mov       x0, x3
0138  aa0403e1  mov       x1, x4
013c  aa0d03e2  mov       x2, x13
0140  aa1303e3  mov       x3, x19
0144  aa0e03e4  mov       x4, x14
0148  aa0f03e5  mov       x5, x15
014c  aa1503e6  mov       x6, x21
0150  d63f03a0  blr       x29
0154  aa1903e6  mov       x6, x25
0158  aa0003e2  mov       x2, x0
015c  d28000ea  mov       x10, #0x7
0160  f82a78c2  str       x2, [x6, x10, lsl #3]
0164  d280000a  mov       x10, #0x0
0168  f86a78ca  ldr       x10, [x6, x10, lsl #3]
016c  91000545  add       x5, x10, #0x1
0170  14000003  b         +0x17c
0174  d280000a  mov       x10, #0x0
0178  f86a78c5  ldr       x5, [x6, x10, lsl #3]
017c  14000003  b         +0x188
0180  d280000a  mov       x10, #0x0
0184  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0188  aa0503e0  mov       x0, x5
018c  f94003f3  ldr       x19, [sp]
0190  f94007f5  ldr       x21, [sp, #0x8]
0194  f9400bf9  ldr       x25, [sp, #0x10]
0198  f9400ffd  ldr       x29, [sp, #0x18]
019c  f94013fe  ldr       x30, [sp, #0x20]
01a0  910283ff  add       sp, sp, #0xa0
01a4  d65f03c0  ret
01a8  14000001  b         +0x1ac
01ac  14000001  b         +0x1b0
01b0  d2800008  mov       x8, #0x0
01b4  eb06011f  cmp       x8, x6
01b8  540001e2  b.hs      +0x1f4
01bc  8b0800aa  add       x10, x5, x8
01c0  8b08004b  add       x11, x2, x8
01c4  d280010c  mov       x12, #0x8
01c8  cb0800cd  sub       x13, x6, x8
01cc  eb0c01bf  cmp       x13, x12
01d0  540000a3  b.lo      +0x1e4
01d4  f86b680b  ldr       x11, [x0, x11]
01d8  f82a686b  str       x11, [x3, x10]
01dc  91002108  add       x8, x8, #0x8
01e0  17fffff5  b         +0x1b4
01e4  386b680b  ldrb      w11, [x0, x11]
01e8  382a686b  strb      w11, [x3, x10]
01ec  91000508  add       x8, x8, #0x1
01f0  17fffff1  b         +0x1b4
01f4  aa0603e0  mov       x0, x6
01f8  d65f03c0  ret

entries_getwire:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001fd  adr       x29, 0x1000018b8
0010  d28000ab  mov       x11, #0x5
0014  9b0b7c46  mul       x6, x2, x11
0018  d2800007  mov       x7, #0x0
001c  d28000a8  mov       x8, #0x5
0020  aa0603e2  mov       x2, x6
0024  aa0703e5  mov       x5, x7
0028  aa0803e6  mov       x6, x8
002c  d63f03a0  blr       x29
0030  aa0003e5  mov       x5, x0
0034  aa0503e0  mov       x0, x5
0038  f94003fd  ldr       x29, [sp]
003c  f94007fe  ldr       x30, [sp, #0x8]
0040  910183ff  add       sp, sp, #0x60
0044  d65f03c0  ret
0048  14000001  b         +0x4c
004c  14000001  b         +0x50
0050  d2800008  mov       x8, #0x0
0054  eb06011f  cmp       x8, x6
0058  540001e2  b.hs      +0x94
005c  8b0800aa  add       x10, x5, x8
0060  8b08004b  add       x11, x2, x8
0064  d280010c  mov       x12, #0x8
0068  cb0800cd  sub       x13, x6, x8
006c  eb0c01bf  cmp       x13, x12
0070  540000a3  b.lo      +0x84
0074  f86b680b  ldr       x11, [x0, x11]
0078  f82a686b  str       x11, [x3, x10]
007c  91002108  add       x8, x8, #0x8
0080  17fffff5  b         +0x54
0084  386b680b  ldrb      w11, [x0, x11]
0088  382a686b  strb      w11, [x3, x10]
008c  91000508  add       x8, x8, #0x1
0090  17fffff1  b         +0x54
0094  aa0603e0  mov       x0, x6
0098  d65f03c0  ret

entries_setwire:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007f4  str       x20, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  100002fd  adr       x29, 0x100001ec0
0018  d28000ab  mov       x11, #0x5
001c  9b0b7c46  mul       x6, x2, x11
0020  d2800007  mov       x7, #0x0
0024  d28000a8  mov       x8, #0x5
0028  aa0003f3  mov       x19, x0
002c  aa0103f4  mov       x20, x1
0030  aa0303e0  mov       x0, x3
0034  aa0403e1  mov       x1, x4
0038  aa0703e2  mov       x2, x7
003c  aa1303e3  mov       x3, x19
0040  aa1403e4  mov       x4, x20
0044  aa0603e5  mov       x5, x6
0048  aa0803e6  mov       x6, x8
004c  d63f03a0  blr       x29
0050  aa0003e5  mov       x5, x0
0054  aa0503e0  mov       x0, x5
0058  f94003f3  ldr       x19, [sp]
005c  f94007f4  ldr       x20, [sp, #0x8]
0060  f9400bfd  ldr       x29, [sp, #0x10]
0064  f9400ffe  ldr       x30, [sp, #0x18]
0068  910183ff  add       sp, sp, #0x60
006c  d65f03c0  ret
0070  14000001  b         +0x74
0074  14000001  b         +0x78
0078  d2800008  mov       x8, #0x0
007c  eb06011f  cmp       x8, x6
0080  540001e2  b.hs      +0xbc
0084  8b0800aa  add       x10, x5, x8
0088  8b08004b  add       x11, x2, x8
008c  d280010c  mov       x12, #0x8
0090  cb0800cd  sub       x13, x6, x8
0094  eb0c01bf  cmp       x13, x12
0098  540000a3  b.lo      +0xac
009c  f86b680b  ldr       x11, [x0, x11]
00a0  f82a686b  str       x11, [x3, x10]
00a4  91002108  add       x8, x8, #0x8
00a8  17fffff5  b         +0x7c
00ac  386b680b  ldrb      w11, [x0, x11]
00b0  382a686b  strb      w11, [x3, x10]
00b4  91000508  add       x8, x8, #0x1
00b8  17fffff1  b         +0x7c
00bc  aa0603e0  mov       x0, x6
00c0  d65f03c0  ret

entries_keyitem:
0000  9100104a  add       x10, x2, #0x4
0004  91000d4b  add       x11, x10, #0x3
0008  386b680b  ldrb      w11, [x0, x11]
000c  d378dd6b  lsl       x11, x11, #8
0010  9100094c  add       x12, x10, #0x2
0014  386c680c  ldrb      w12, [x0, x12]
0018  8b0c016b  add       x11, x11, x12
001c  d378dd6b  lsl       x11, x11, #8
0020  9100054c  add       x12, x10, #0x1
0024  386c680c  ldrb      w12, [x0, x12]
0028  8b0c016b  add       x11, x11, x12
002c  d378dd6b  lsl       x11, x11, #8
0030  386a680a  ldrb      w10, [x0, x10]
0034  8b0a0160  add       x0, x11, x10
0038  d65f03c0  ret

entries_keywire:
0000  9100044a  add       x10, x2, #0x1
0004  386a680b  ldrb      w11, [x0, x10]
0008  d378dd6b  lsl       x11, x11, #8
000c  9100054c  add       x12, x10, #0x1
0010  386c680c  ldrb      w12, [x0, x12]
0014  8b0c016b  add       x11, x11, x12
0018  d378dd6b  lsl       x11, x11, #8
001c  9100094c  add       x12, x10, #0x2
0020  386c680c  ldrb      w12, [x0, x12]
0024  8b0c016b  add       x11, x11, x12
0028  d378dd6b  lsl       x11, x11, #8
002c  91000d4a  add       x10, x10, #0x3
0030  386a680a  ldrb      w10, [x0, x10]
0034  8b0a0160  add       x0, x11, x10
0038  d65f03c0  ret
