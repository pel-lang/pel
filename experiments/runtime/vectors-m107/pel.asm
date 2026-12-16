bench_floor:
0000  d65f03c0  ret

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
0030  100003fd  adr       x29, 0x10000221c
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
00c0  1000021d  adr       x29, 0x100002270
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

vectors_pop64:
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
0034  100003fd  adr       x29, 0x1000020f0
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
00b8  d10183ff  sub       sp, sp, #0x60
00bc  f90003fd  str       x29, [sp]
00c0  f90007fe  str       x30, [sp, #0x8]
00c4  1000031d  adr       x29, 0x100002164
00c8  aa0103e6  mov       x6, x1
00cc  aa0203e7  mov       x7, x2
00d0  d280000b  mov       x11, #0x0
00d4  eb0b00ff  cmp       x7, x11
00d8  54000061  b.ne      +0xe4
00dc  aa0703e5  mov       x5, x7
00e0  1400000c  b         +0x110
00e4  d10004e8  sub       x8, x7, #0x1
00e8  d280000a  mov       x10, #0x0
00ec  f868780b  ldr       x11, [x0, x8, lsl #3]
00f0  f82a786b  str       x11, [x3, x10, lsl #3]
00f4  aa0803e9  mov       x9, x8
00f8  eb0900ff  cmp       x7, x9
00fc  54000083  b.lo      +0x10c
0100  aa0903e7  mov       x7, x9
0104  aa0703e5  mov       x5, x7
0108  14000002  b         +0x110
010c  aa0703e5  mov       x5, x7
0110  aa0503e0  mov       x0, x5
0114  f94003fd  ldr       x29, [sp]
0118  f94007fe  ldr       x30, [sp, #0x8]
011c  910183ff  add       sp, sp, #0x60
0120  d65f03c0  ret

vectors_set8:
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
0030  1000069d  adr       x29, 0x100002ca0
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
0108  d10183ff  sub       sp, sp, #0x60
010c  f90003fd  str       x29, [sp]
0110  f90007fe  str       x30, [sp, #0x8]
0114  100001bd  adr       x29, 0x100002ce8
0118  aa0103e6  mov       x6, x1
011c  aa0203e7  mov       x7, x2
0120  eb07007f  cmp       x3, x7
0124  54000062  b.hs      +0x130
0128  38236804  strb      w4, [x0, x3]
012c  14000001  b         +0x130
0130  aa0703e5  mov       x5, x7
0134  aa0503e0  mov       x0, x5
0138  f94003fd  ldr       x29, [sp]
013c  f94007fe  ldr       x30, [sp, #0x8]
0140  910183ff  add       sp, sp, #0x60
0144  d65f03c0  ret

vectors_get64:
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
0034  1000063d  adr       x29, 0x100001fe8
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
0100  d10183ff  sub       sp, sp, #0x60
0104  f90003fd  str       x29, [sp]
0108  f90007fe  str       x30, [sp, #0x8]
010c  100001fd  adr       x29, 0x100002038
0110  aa0103e7  mov       x7, x1
0114  aa0203e8  mov       x8, x2
0118  eb08007f  cmp       x3, x8
011c  540000a2  b.hs      +0x130
0120  d280000a  mov       x10, #0x0
0124  f863780b  ldr       x11, [x0, x3, lsl #3]
0128  f82a788b  str       x11, [x4, x10, lsl #3]
012c  14000001  b         +0x130
0130  aa0803e6  mov       x6, x8
0134  aa0603e0  mov       x0, x6
0138  f94003fd  ldr       x29, [sp]
013c  f94007fe  ldr       x30, [sp, #0x8]
0140  910183ff  add       sp, sp, #0x60
0144  d65f03c0  ret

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
0034  100003fd  adr       x29, 0x100001d60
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
00d0  1000089d  adr       x29, 0x100001e90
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
0034  100003fd  adr       x29, 0x100001b20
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
00d0  1000089d  adr       x29, 0x100001c50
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

vectors_reserve8:
0000  aa0403e7  mov       x7, x4
0004  aa0303e6  mov       x6, x3
0008  aa0203e5  mov       x5, x2
000c  aa0103e4  mov       x4, x1
0010  d2800061  mov       x1, #0x3
0014  d2800002  mov       x2, #0x0
0018  f8627802  ldr       x2, [x0, x2, lsl #3]
001c  d2800043  mov       x3, #0x2
0020  f8637803  ldr       x3, [x0, x3, lsl #3]
0024  d10183ff  sub       sp, sp, #0x60
0028  f90003fd  str       x29, [sp]
002c  f90007fe  str       x30, [sp, #0x8]
0030  1000011d  adr       x29, 0x100002760
0034  d63f03a0  blr       x29
0038  aa0003e8  mov       x8, x0
003c  aa0803e0  mov       x0, x8
0040  f94003fd  ldr       x29, [sp]
0044  f94007fe  ldr       x30, [sp, #0x8]
0048  910183ff  add       sp, sp, #0x60
004c  d65f03c0  ret
0050  14000001  b         +0x54
0054  14000001  b         +0x58
0058  d10383ff  sub       sp, sp, #0xe0
005c  f90003f3  str       x19, [sp]
0060  f90007fc  str       x28, [sp, #0x8]
0064  f9000bfd  str       x29, [sp, #0x10]
0068  f9000ffe  str       x30, [sp, #0x18]
006c  10001e3d  adr       x29, 0x100002b40
0070  910183e9  add       x9, sp, #0x60
0074  d280000a  mov       x10, #0x0
0078  f82a7924  str       x4, [x9, x10, lsl #3]
007c  d280002a  mov       x10, #0x1
0080  f82a7925  str       x5, [x9, x10, lsl #3]
0084  d280004a  mov       x10, #0x2
0088  f82a7926  str       x6, [x9, x10, lsl #3]
008c  d280006a  mov       x10, #0x3
0090  f82a7927  str       x7, [x9, x10, lsl #3]
0094  d280008a  mov       x10, #0x4
0098  d280000b  mov       x11, #0x0
009c  f86b792b  ldr       x11, [x9, x11, lsl #3]
00a0  f82a792b  str       x11, [x9, x10, lsl #3]
00a4  d28000aa  mov       x10, #0x5
00a8  d280002b  mov       x11, #0x1
00ac  f86b792b  ldr       x11, [x9, x11, lsl #3]
00b0  f82a792b  str       x11, [x9, x10, lsl #3]
00b4  d28000ca  mov       x10, #0x6
00b8  d280004b  mov       x11, #0x2
00bc  f86b792b  ldr       x11, [x9, x11, lsl #3]
00c0  f82a792b  str       x11, [x9, x10, lsl #3]
00c4  d28000ca  mov       x10, #0x6
00c8  f86a792a  ldr       x10, [x9, x10, lsl #3]
00cc  d28000ab  mov       x11, #0x5
00d0  f86b792b  ldr       x11, [x9, x11, lsl #3]
00d4  eb0b015f  cmp       x10, x11
00d8  9a9f27ea  cset      x10, lo
00dc  d280000b  mov       x11, #0x0
00e0  eb0b015f  cmp       x10, x11
00e4  9a9f17ea  cset      x10, eq
00e8  d280002b  mov       x11, #0x1
00ec  f86b780b  ldr       x11, [x0, x11, lsl #3]
00f0  d280008c  mov       x12, #0x4
00f4  f86c792c  ldr       x12, [x9, x12, lsl #3]
00f8  eb0c017f  cmp       x11, x12
00fc  9a9f27eb  cset      x11, lo
0100  d280000c  mov       x12, #0x0
0104  eb0c017f  cmp       x11, x12
0108  9a9f17eb  cset      x11, eq
010c  d280002c  mov       x12, #0x1
0110  f86c780c  ldr       x12, [x0, x12, lsl #3]
0114  d280008d  mov       x13, #0x4
0118  f86d792d  ldr       x13, [x9, x13, lsl #3]
011c  cb0d018c  sub       x12, x12, x13
0120  d28000cd  mov       x13, #0x6
0124  f86d792d  ldr       x13, [x9, x13, lsl #3]
0128  eb0d019f  cmp       x12, x13
012c  9a9f27ec  cset      x12, lo
0130  d280000d  mov       x13, #0x0
0134  eb0d019f  cmp       x12, x13
0138  9a9f17ec  cset      x12, eq
013c  8b0c016b  add       x11, x11, x12
0140  d280004c  mov       x12, #0x2
0144  eb0c017f  cmp       x11, x12
0148  9a9f17eb  cset      x11, eq
014c  8b0b014a  add       x10, x10, x11
0150  d280004b  mov       x11, #0x2
0154  eb0b015f  cmp       x10, x11
0158  540015c1  b.ne      +0x410
015c  d28000ea  mov       x10, #0x7
0160  d280008b  mov       x11, #0x4
0164  f86b792b  ldr       x11, [x9, x11, lsl #3]
0168  d28000cc  mov       x12, #0x6
016c  f86c792c  ldr       x12, [x9, x12, lsl #3]
0170  8b0c016b  add       x11, x11, x12
0174  f82a792b  str       x11, [x9, x10, lsl #3]
0178  d280010a  mov       x10, #0x8
017c  d28000ab  mov       x11, #0x5
0180  f86b792b  ldr       x11, [x9, x11, lsl #3]
0184  f82a792b  str       x11, [x9, x10, lsl #3]
0188  d280012a  mov       x10, #0x9
018c  d280008b  mov       x11, #0x4
0190  f86b792b  ldr       x11, [x9, x11, lsl #3]
0194  f82a792b  str       x11, [x9, x10, lsl #3]
0198  d280014a  mov       x10, #0xa
019c  d28000eb  mov       x11, #0x7
01a0  f86b792b  ldr       x11, [x9, x11, lsl #3]
01a4  f82a792b  str       x11, [x9, x10, lsl #3]
01a8  d280016a  mov       x10, #0xb
01ac  d280006b  mov       x11, #0x3
01b0  f86b792b  ldr       x11, [x9, x11, lsl #3]
01b4  f82a792b  str       x11, [x9, x10, lsl #3]
01b8  d280018a  mov       x10, #0xc
01bc  d280002b  mov       x11, #0x1
01c0  f86b780b  ldr       x11, [x0, x11, lsl #3]
01c4  f82a792b  str       x11, [x9, x10, lsl #3]
01c8  d280014a  mov       x10, #0xa
01cc  f86a792a  ldr       x10, [x9, x10, lsl #3]
01d0  d280002b  mov       x11, #0x1
01d4  f86b780b  ldr       x11, [x0, x11, lsl #3]
01d8  eb0b015f  cmp       x10, x11
01dc  540000a1  b.ne      +0x1f0
01e0  d280018a  mov       x10, #0xc
01e4  d280012b  mov       x11, #0x9
01e8  f86b792b  ldr       x11, [x9, x11, lsl #3]
01ec  f82a792b  str       x11, [x9, x10, lsl #3]
01f0  d28001aa  mov       x10, #0xd
01f4  d280018b  mov       x11, #0xc
01f8  f86b792b  ldr       x11, [x9, x11, lsl #3]
01fc  f82a792b  str       x11, [x9, x10, lsl #3]
0200  d280014a  mov       x10, #0xa
0204  f86a792a  ldr       x10, [x9, x10, lsl #3]
0208  d280012b  mov       x11, #0x9
020c  f86b792b  ldr       x11, [x9, x11, lsl #3]
0210  cb0b014a  sub       x10, x10, x11
0214  d280016b  mov       x11, #0xb
0218  f86b792b  ldr       x11, [x9, x11, lsl #3]
021c  eb0b015f  cmp       x10, x11
0220  9a9f27ea  cset      x10, lo
0224  d280000b  mov       x11, #0x0
0228  eb0b015f  cmp       x10, x11
022c  9a9f17ea  cset      x10, eq
0230  d280000b  mov       x11, #0x0
0234  eb0b015f  cmp       x10, x11
0238  9a9f17ea  cset      x10, eq
023c  d280004b  mov       x11, #0x2
0240  f86b780b  ldr       x11, [x0, x11, lsl #3]
0244  d28001ac  mov       x12, #0xd
0248  f86c792c  ldr       x12, [x9, x12, lsl #3]
024c  cb0c016b  sub       x11, x11, x12
0250  d280016c  mov       x12, #0xb
0254  f86c792c  ldr       x12, [x9, x12, lsl #3]
0258  eb0c017f  cmp       x11, x12
025c  9a9f27eb  cset      x11, lo
0260  d280000c  mov       x12, #0x0
0264  eb0c017f  cmp       x11, x12
0268  9a9f17eb  cset      x11, eq
026c  d280000c  mov       x12, #0x0
0270  eb0c017f  cmp       x11, x12
0274  9a9f17eb  cset      x11, eq
0278  8b0b014a  add       x10, x10, x11
027c  d280004b  mov       x11, #0x2
0280  eb0b015f  cmp       x10, x11
0284  9a9f17ea  cset      x10, eq
0288  d280000b  mov       x11, #0x0
028c  eb0b015f  cmp       x10, x11
0290  54000ba1  b.ne      +0x404
0294  d280014a  mov       x10, #0xa
0298  f86a792a  ldr       x10, [x9, x10, lsl #3]
029c  d280012b  mov       x11, #0x9
02a0  f86b792b  ldr       x11, [x9, x11, lsl #3]
02a4  cb0b014a  sub       x10, x10, x11
02a8  d280016b  mov       x11, #0xb
02ac  f86b792b  ldr       x11, [x9, x11, lsl #3]
02b0  eb0b015f  cmp       x10, x11
02b4  540009c2  b.hs      +0x3ec
02b8  d28001ca  mov       x10, #0xe
02bc  d28001ab  mov       x11, #0xd
02c0  f86b792b  ldr       x11, [x9, x11, lsl #3]
02c4  d280016c  mov       x12, #0xb
02c8  f86c792c  ldr       x12, [x9, x12, lsl #3]
02cc  8b0c016b  add       x11, x11, x12
02d0  f82a792b  str       x11, [x9, x10, lsl #3]
02d4  d28001aa  mov       x10, #0xd
02d8  f86a792a  ldr       x10, [x9, x10, lsl #3]
02dc  d280012b  mov       x11, #0x9
02e0  f86b792b  ldr       x11, [x9, x11, lsl #3]
02e4  eb0b015f  cmp       x10, x11
02e8  9a9f17ea  cset      x10, eq
02ec  d280000b  mov       x11, #0x0
02f0  eb0b015f  cmp       x10, x11
02f4  9a9f17ea  cset      x10, eq
02f8  d280000b  mov       x11, #0x0
02fc  d280010c  mov       x12, #0x8
0300  f86c792c  ldr       x12, [x9, x12, lsl #3]
0304  eb0c017f  cmp       x11, x12
0308  9a9f27eb  cset      x11, lo
030c  8b0b014a  add       x10, x10, x11
0310  d280004b  mov       x11, #0x2
0314  eb0b015f  cmp       x10, x11
0318  54000521  b.ne      +0x3bc
031c  d280012b  mov       x11, #0x9
0320  f86b792b  ldr       x11, [x9, x11, lsl #3]
0324  8b0b004d  add       x13, x2, x11
0328  d280012a  mov       x10, #0x9
032c  f86a792a  ldr       x10, [x9, x10, lsl #3]
0330  d280010b  mov       x11, #0x8
0334  f86b792b  ldr       x11, [x9, x11, lsl #3]
0338  8b0b014a  add       x10, x10, x11
033c  d280012b  mov       x11, #0x9
0340  f86b792b  ldr       x11, [x9, x11, lsl #3]
0344  cb0b014e  sub       x14, x10, x11
0348  d280000f  mov       x15, #0x0
034c  d28001ab  mov       x11, #0xd
0350  f86b792b  ldr       x11, [x9, x11, lsl #3]
0354  8b0b0044  add       x4, x2, x11
0358  d28001aa  mov       x10, #0xd
035c  f86a792a  ldr       x10, [x9, x10, lsl #3]
0360  d280010b  mov       x11, #0x8
0364  f86b792b  ldr       x11, [x9, x11, lsl #3]
0368  8b0b014a  add       x10, x10, x11
036c  d28001ab  mov       x11, #0xd
0370  f86b792b  ldr       x11, [x9, x11, lsl #3]
0374  cb0b0145  sub       x5, x10, x11
0378  d280010a  mov       x10, #0x8
037c  f86a7926  ldr       x6, [x9, x10, lsl #3]
0380  aa0003f3  mov       x19, x0
0384  aa0903fc  mov       x28, x9
0388  aa0d03e0  mov       x0, x13
038c  aa0e03e1  mov       x1, x14
0390  aa0f03e2  mov       x2, x15
0394  aa0403e3  mov       x3, x4
0398  aa0503e4  mov       x4, x5
039c  aa0f03e5  mov       x5, x15
03a0  d63f03a0  blr       x29
03a4  aa0003ea  mov       x10, x0
03a8  aa1303e0  mov       x0, x19
03ac  aa1c03e9  mov       x9, x28
03b0  aa0a03e4  mov       x4, x10
03b4  d28001ea  mov       x10, #0xf
03b8  f82a7924  str       x4, [x9, x10, lsl #3]
03bc  d280012a  mov       x10, #0x9
03c0  d28001ab  mov       x11, #0xd
03c4  f86b792b  ldr       x11, [x9, x11, lsl #3]
03c8  f82a792b  str       x11, [x9, x10, lsl #3]
03cc  d280014a  mov       x10, #0xa
03d0  d28001cb  mov       x11, #0xe
03d4  f86b792b  ldr       x11, [x9, x11, lsl #3]
03d8  f82a792b  str       x11, [x9, x10, lsl #3]
03dc  d280002a  mov       x10, #0x1
03e0  d28001cb  mov       x11, #0xe
03e4  f86b792b  ldr       x11, [x9, x11, lsl #3]
03e8  f82a780b  str       x11, [x0, x10, lsl #3]
03ec  d280014a  mov       x10, #0xa
03f0  f86a792a  ldr       x10, [x9, x10, lsl #3]
03f4  d280012b  mov       x11, #0x9
03f8  f86b792b  ldr       x11, [x9, x11, lsl #3]
03fc  cb0b0148  sub       x8, x10, x11
0400  14000003  b         +0x40c
0404  d280004a  mov       x10, #0x2
0408  f86a7928  ldr       x8, [x9, x10, lsl #3]
040c  14000002  b         +0x414
0410  d2800008  mov       x8, #0x0
0414  aa0803e0  mov       x0, x8
0418  f94003f3  ldr       x19, [sp]
041c  f94007fc  ldr       x28, [sp, #0x8]
0420  f9400bfd  ldr       x29, [sp, #0x10]
0424  f9400ffe  ldr       x30, [sp, #0x18]
0428  910383ff  add       sp, sp, #0xe0
042c  d65f03c0  ret
0430  14000001  b         +0x434
0434  14000001  b         +0x438
0438  d2800008  mov       x8, #0x0
043c  eb06011f  cmp       x8, x6
0440  540001e2  b.hs      +0x47c
0444  8b0800aa  add       x10, x5, x8
0448  8b08004b  add       x11, x2, x8
044c  d280010c  mov       x12, #0x8
0450  cb0800cd  sub       x13, x6, x8
0454  eb0c01bf  cmp       x13, x12
0458  540000a3  b.lo      +0x46c
045c  f86b680b  ldr       x11, [x0, x11]
0460  f82a686b  str       x11, [x3, x10]
0464  91002108  add       x8, x8, #0x8
0468  17fffff5  b         +0x43c
046c  386b680b  ldrb      w11, [x0, x11]
0470  382a686b  strb      w11, [x3, x10]
0474  91000508  add       x8, x8, #0x1
0478  17fffff1  b         +0x43c
047c  aa0603e0  mov       x0, x6
0480  d65f03c0  ret

vectors_reserve64:
0000  aa0403e7  mov       x7, x4
0004  aa0303e6  mov       x6, x3
0008  aa0203e5  mov       x5, x2
000c  aa0103e4  mov       x4, x1
0010  d2800061  mov       x1, #0x3
0014  d2800002  mov       x2, #0x0
0018  f8627802  ldr       x2, [x0, x2, lsl #3]
001c  d2800043  mov       x3, #0x2
0020  f8637803  ldr       x3, [x0, x3, lsl #3]
0024  d10183ff  sub       sp, sp, #0x60
0028  f90003fd  str       x29, [sp]
002c  f90007fe  str       x30, [sp, #0x8]
0030  1000011d  adr       x29, 0x1000022c0
0034  d63f03a0  blr       x29
0038  aa0003e8  mov       x8, x0
003c  aa0803e0  mov       x0, x8
0040  f94003fd  ldr       x29, [sp]
0044  f94007fe  ldr       x30, [sp, #0x8]
0048  910183ff  add       sp, sp, #0x60
004c  d65f03c0  ret
0050  14000001  b         +0x54
0054  14000001  b         +0x58
0058  d10383ff  sub       sp, sp, #0xe0
005c  f90003f3  str       x19, [sp]
0060  f90007fc  str       x28, [sp, #0x8]
0064  f9000bfd  str       x29, [sp, #0x10]
0068  f9000ffe  str       x30, [sp, #0x18]
006c  10001e7d  adr       x29, 0x1000026a8
0070  910183e9  add       x9, sp, #0x60
0074  d280000a  mov       x10, #0x0
0078  f82a7924  str       x4, [x9, x10, lsl #3]
007c  d280002a  mov       x10, #0x1
0080  f82a7925  str       x5, [x9, x10, lsl #3]
0084  d280004a  mov       x10, #0x2
0088  f82a7926  str       x6, [x9, x10, lsl #3]
008c  d280006a  mov       x10, #0x3
0090  f82a7927  str       x7, [x9, x10, lsl #3]
0094  d280008a  mov       x10, #0x4
0098  d280000b  mov       x11, #0x0
009c  f86b792b  ldr       x11, [x9, x11, lsl #3]
00a0  f82a792b  str       x11, [x9, x10, lsl #3]
00a4  d28000aa  mov       x10, #0x5
00a8  d280002b  mov       x11, #0x1
00ac  f86b792b  ldr       x11, [x9, x11, lsl #3]
00b0  f82a792b  str       x11, [x9, x10, lsl #3]
00b4  d28000ca  mov       x10, #0x6
00b8  d280004b  mov       x11, #0x2
00bc  f86b792b  ldr       x11, [x9, x11, lsl #3]
00c0  f82a792b  str       x11, [x9, x10, lsl #3]
00c4  d28000ca  mov       x10, #0x6
00c8  f86a792a  ldr       x10, [x9, x10, lsl #3]
00cc  d28000ab  mov       x11, #0x5
00d0  f86b792b  ldr       x11, [x9, x11, lsl #3]
00d4  eb0b015f  cmp       x10, x11
00d8  9a9f27ea  cset      x10, lo
00dc  d280000b  mov       x11, #0x0
00e0  eb0b015f  cmp       x10, x11
00e4  9a9f17ea  cset      x10, eq
00e8  d280002b  mov       x11, #0x1
00ec  f86b780b  ldr       x11, [x0, x11, lsl #3]
00f0  d280008c  mov       x12, #0x4
00f4  f86c792c  ldr       x12, [x9, x12, lsl #3]
00f8  eb0c017f  cmp       x11, x12
00fc  9a9f27eb  cset      x11, lo
0100  d280000c  mov       x12, #0x0
0104  eb0c017f  cmp       x11, x12
0108  9a9f17eb  cset      x11, eq
010c  d280002c  mov       x12, #0x1
0110  f86c780c  ldr       x12, [x0, x12, lsl #3]
0114  d280008d  mov       x13, #0x4
0118  f86d792d  ldr       x13, [x9, x13, lsl #3]
011c  cb0d018c  sub       x12, x12, x13
0120  d28000cd  mov       x13, #0x6
0124  f86d792d  ldr       x13, [x9, x13, lsl #3]
0128  eb0d019f  cmp       x12, x13
012c  9a9f27ec  cset      x12, lo
0130  d280000d  mov       x13, #0x0
0134  eb0d019f  cmp       x12, x13
0138  9a9f17ec  cset      x12, eq
013c  8b0c016b  add       x11, x11, x12
0140  d280004c  mov       x12, #0x2
0144  eb0c017f  cmp       x11, x12
0148  9a9f17eb  cset      x11, eq
014c  8b0b014a  add       x10, x10, x11
0150  d280004b  mov       x11, #0x2
0154  eb0b015f  cmp       x10, x11
0158  54001601  b.ne      +0x418
015c  d28000ea  mov       x10, #0x7
0160  d280008b  mov       x11, #0x4
0164  f86b792b  ldr       x11, [x9, x11, lsl #3]
0168  d28000cc  mov       x12, #0x6
016c  f86c792c  ldr       x12, [x9, x12, lsl #3]
0170  8b0c016b  add       x11, x11, x12
0174  f82a792b  str       x11, [x9, x10, lsl #3]
0178  d280010a  mov       x10, #0x8
017c  d28000ab  mov       x11, #0x5
0180  f86b792b  ldr       x11, [x9, x11, lsl #3]
0184  f82a792b  str       x11, [x9, x10, lsl #3]
0188  d280012a  mov       x10, #0x9
018c  d280008b  mov       x11, #0x4
0190  f86b792b  ldr       x11, [x9, x11, lsl #3]
0194  f82a792b  str       x11, [x9, x10, lsl #3]
0198  d280014a  mov       x10, #0xa
019c  d28000eb  mov       x11, #0x7
01a0  f86b792b  ldr       x11, [x9, x11, lsl #3]
01a4  f82a792b  str       x11, [x9, x10, lsl #3]
01a8  d280016a  mov       x10, #0xb
01ac  d280006b  mov       x11, #0x3
01b0  f86b792b  ldr       x11, [x9, x11, lsl #3]
01b4  f82a792b  str       x11, [x9, x10, lsl #3]
01b8  d280018a  mov       x10, #0xc
01bc  d280002b  mov       x11, #0x1
01c0  f86b780b  ldr       x11, [x0, x11, lsl #3]
01c4  f82a792b  str       x11, [x9, x10, lsl #3]
01c8  d280014a  mov       x10, #0xa
01cc  f86a792a  ldr       x10, [x9, x10, lsl #3]
01d0  d280002b  mov       x11, #0x1
01d4  f86b780b  ldr       x11, [x0, x11, lsl #3]
01d8  eb0b015f  cmp       x10, x11
01dc  540000a1  b.ne      +0x1f0
01e0  d280018a  mov       x10, #0xc
01e4  d280012b  mov       x11, #0x9
01e8  f86b792b  ldr       x11, [x9, x11, lsl #3]
01ec  f82a792b  str       x11, [x9, x10, lsl #3]
01f0  d28001aa  mov       x10, #0xd
01f4  d280018b  mov       x11, #0xc
01f8  f86b792b  ldr       x11, [x9, x11, lsl #3]
01fc  f82a792b  str       x11, [x9, x10, lsl #3]
0200  d280014a  mov       x10, #0xa
0204  f86a792a  ldr       x10, [x9, x10, lsl #3]
0208  d280012b  mov       x11, #0x9
020c  f86b792b  ldr       x11, [x9, x11, lsl #3]
0210  cb0b014a  sub       x10, x10, x11
0214  d280016b  mov       x11, #0xb
0218  f86b792b  ldr       x11, [x9, x11, lsl #3]
021c  eb0b015f  cmp       x10, x11
0220  9a9f27ea  cset      x10, lo
0224  d280000b  mov       x11, #0x0
0228  eb0b015f  cmp       x10, x11
022c  9a9f17ea  cset      x10, eq
0230  d280000b  mov       x11, #0x0
0234  eb0b015f  cmp       x10, x11
0238  9a9f17ea  cset      x10, eq
023c  d280004b  mov       x11, #0x2
0240  f86b780b  ldr       x11, [x0, x11, lsl #3]
0244  d28001ac  mov       x12, #0xd
0248  f86c792c  ldr       x12, [x9, x12, lsl #3]
024c  cb0c016b  sub       x11, x11, x12
0250  d280016c  mov       x12, #0xb
0254  f86c792c  ldr       x12, [x9, x12, lsl #3]
0258  eb0c017f  cmp       x11, x12
025c  9a9f27eb  cset      x11, lo
0260  d280000c  mov       x12, #0x0
0264  eb0c017f  cmp       x11, x12
0268  9a9f17eb  cset      x11, eq
026c  d280000c  mov       x12, #0x0
0270  eb0c017f  cmp       x11, x12
0274  9a9f17eb  cset      x11, eq
0278  8b0b014a  add       x10, x10, x11
027c  d280004b  mov       x11, #0x2
0280  eb0b015f  cmp       x10, x11
0284  9a9f17ea  cset      x10, eq
0288  d280000b  mov       x11, #0x0
028c  eb0b015f  cmp       x10, x11
0290  54000be1  b.ne      +0x40c
0294  d280014a  mov       x10, #0xa
0298  f86a792a  ldr       x10, [x9, x10, lsl #3]
029c  d280012b  mov       x11, #0x9
02a0  f86b792b  ldr       x11, [x9, x11, lsl #3]
02a4  cb0b014a  sub       x10, x10, x11
02a8  d280016b  mov       x11, #0xb
02ac  f86b792b  ldr       x11, [x9, x11, lsl #3]
02b0  eb0b015f  cmp       x10, x11
02b4  54000a02  b.hs      +0x3f4
02b8  d28001ca  mov       x10, #0xe
02bc  d28001ab  mov       x11, #0xd
02c0  f86b792b  ldr       x11, [x9, x11, lsl #3]
02c4  d280016c  mov       x12, #0xb
02c8  f86c792c  ldr       x12, [x9, x12, lsl #3]
02cc  8b0c016b  add       x11, x11, x12
02d0  f82a792b  str       x11, [x9, x10, lsl #3]
02d4  d28001aa  mov       x10, #0xd
02d8  f86a792a  ldr       x10, [x9, x10, lsl #3]
02dc  d280012b  mov       x11, #0x9
02e0  f86b792b  ldr       x11, [x9, x11, lsl #3]
02e4  eb0b015f  cmp       x10, x11
02e8  9a9f17ea  cset      x10, eq
02ec  d280000b  mov       x11, #0x0
02f0  eb0b015f  cmp       x10, x11
02f4  9a9f17ea  cset      x10, eq
02f8  d280000b  mov       x11, #0x0
02fc  d280010c  mov       x12, #0x8
0300  f86c792c  ldr       x12, [x9, x12, lsl #3]
0304  eb0c017f  cmp       x11, x12
0308  9a9f27eb  cset      x11, lo
030c  8b0b014a  add       x10, x10, x11
0310  d280004b  mov       x11, #0x2
0314  eb0b015f  cmp       x10, x11
0318  54000561  b.ne      +0x3c4
031c  d280012c  mov       x12, #0x9
0320  f86c792c  ldr       x12, [x9, x12, lsl #3]
0324  d37df18b  lsl       x11, x12, #3
0328  8b0b004d  add       x13, x2, x11
032c  d280012a  mov       x10, #0x9
0330  f86a792a  ldr       x10, [x9, x10, lsl #3]
0334  d280010b  mov       x11, #0x8
0338  f86b792b  ldr       x11, [x9, x11, lsl #3]
033c  8b0b014a  add       x10, x10, x11
0340  d280012b  mov       x11, #0x9
0344  f86b792b  ldr       x11, [x9, x11, lsl #3]
0348  cb0b014e  sub       x14, x10, x11
034c  d280000f  mov       x15, #0x0
0350  d28001ac  mov       x12, #0xd
0354  f86c792c  ldr       x12, [x9, x12, lsl #3]
0358  d37df18b  lsl       x11, x12, #3
035c  8b0b0044  add       x4, x2, x11
0360  d28001aa  mov       x10, #0xd
0364  f86a792a  ldr       x10, [x9, x10, lsl #3]
0368  d280010b  mov       x11, #0x8
036c  f86b792b  ldr       x11, [x9, x11, lsl #3]
0370  8b0b014a  add       x10, x10, x11
0374  d28001ab  mov       x11, #0xd
0378  f86b792b  ldr       x11, [x9, x11, lsl #3]
037c  cb0b0145  sub       x5, x10, x11
0380  d280010a  mov       x10, #0x8
0384  f86a7926  ldr       x6, [x9, x10, lsl #3]
0388  aa0003f3  mov       x19, x0
038c  aa0903fc  mov       x28, x9
0390  aa0d03e0  mov       x0, x13
0394  aa0e03e1  mov       x1, x14
0398  aa0f03e2  mov       x2, x15
039c  aa0403e3  mov       x3, x4
03a0  aa0503e4  mov       x4, x5
03a4  aa0f03e5  mov       x5, x15
03a8  d63f03a0  blr       x29
03ac  aa0003ea  mov       x10, x0
03b0  aa1303e0  mov       x0, x19
03b4  aa1c03e9  mov       x9, x28
03b8  aa0a03e4  mov       x4, x10
03bc  d28001ea  mov       x10, #0xf
03c0  f82a7924  str       x4, [x9, x10, lsl #3]
03c4  d280012a  mov       x10, #0x9
03c8  d28001ab  mov       x11, #0xd
03cc  f86b792b  ldr       x11, [x9, x11, lsl #3]
03d0  f82a792b  str       x11, [x9, x10, lsl #3]
03d4  d280014a  mov       x10, #0xa
03d8  d28001cb  mov       x11, #0xe
03dc  f86b792b  ldr       x11, [x9, x11, lsl #3]
03e0  f82a792b  str       x11, [x9, x10, lsl #3]
03e4  d280002a  mov       x10, #0x1
03e8  d28001cb  mov       x11, #0xe
03ec  f86b792b  ldr       x11, [x9, x11, lsl #3]
03f0  f82a780b  str       x11, [x0, x10, lsl #3]
03f4  d280014a  mov       x10, #0xa
03f8  f86a792a  ldr       x10, [x9, x10, lsl #3]
03fc  d280012b  mov       x11, #0x9
0400  f86b792b  ldr       x11, [x9, x11, lsl #3]
0404  cb0b0148  sub       x8, x10, x11
0408  14000003  b         +0x414
040c  d280004a  mov       x10, #0x2
0410  f86a7928  ldr       x8, [x9, x10, lsl #3]
0414  14000002  b         +0x41c
0418  d2800008  mov       x8, #0x0
041c  aa0803e0  mov       x0, x8
0420  f94003f3  ldr       x19, [sp]
0424  f94007fc  ldr       x28, [sp, #0x8]
0428  f9400bfd  ldr       x29, [sp, #0x10]
042c  f9400ffe  ldr       x30, [sp, #0x18]
0430  910383ff  add       sp, sp, #0xe0
0434  d65f03c0  ret
0438  14000001  b         +0x43c
043c  14000001  b         +0x440
0440  d2800008  mov       x8, #0x0
0444  eb06011f  cmp       x8, x6
0448  54000222  b.hs      +0x48c
044c  8b0800aa  add       x10, x5, x8
0450  8b08004b  add       x11, x2, x8
0454  d280004c  mov       x12, #0x2
0458  cb0800cd  sub       x13, x6, x8
045c  eb0c01bf  cmp       x13, x12
0460  540000e3  b.lo      +0x47c
0464  8b0b0c0c  add       x12, x0, x11, lsl #3
0468  a940358b  ldp       x11, x13, [x12]
046c  8b0a0c6c  add       x12, x3, x10, lsl #3
0470  a900358b  stp       x11, x13, [x12]
0474  91000908  add       x8, x8, #0x2
0478  17fffff3  b         +0x444
047c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0480  f82a786b  str       x11, [x3, x10, lsl #3]
0484  91000508  add       x8, x8, #0x1
0488  17ffffef  b         +0x444
048c  aa0603e0  mov       x0, x6
0490  d65f03c0  ret
