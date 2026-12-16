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
0030  1000043d  adr       x29, 0x100002274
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
00c8  1000029d  adr       x29, 0x1000022d8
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
0034  1000043d  adr       x29, 0x100002128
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
00c0  d10183ff  sub       sp, sp, #0x60
00c4  f90003fd  str       x29, [sp]
00c8  f90007fe  str       x30, [sp, #0x8]
00cc  100003fd  adr       x29, 0x1000021b8
00d0  aa0103e6  mov       x6, x1
00d4  aa0203ea  mov       x10, x2
00d8  aa0203e7  mov       x7, x2
00dc  d280000b  mov       x11, #0x0
00e0  eb0b00ff  cmp       x7, x11
00e4  54000061  b.ne      +0xf0
00e8  aa0703e5  mov       x5, x7
00ec  14000012  b         +0x134
00f0  d280002b  mov       x11, #0x1
00f4  cb0b00ea  sub       x10, x7, x11
00f8  aa0a03e8  mov       x8, x10
00fc  d280000a  mov       x10, #0x0
0100  f868780b  ldr       x11, [x0, x8, lsl #3]
0104  f82a786b  str       x11, [x3, x10, lsl #3]
0108  aa0803e9  mov       x9, x8
010c  eb0900ff  cmp       x7, x9
0110  9a9f27ea  cset      x10, lo
0114  d280000b  mov       x11, #0x0
0118  eb0b015f  cmp       x10, x11
011c  540000a1  b.ne      +0x130
0120  aa0903ea  mov       x10, x9
0124  aa0903e7  mov       x7, x9
0128  aa0703e5  mov       x5, x7
012c  14000002  b         +0x134
0130  aa0703e5  mov       x5, x7
0134  aa0503e0  mov       x0, x5
0138  f94003fd  ldr       x29, [sp]
013c  f94007fe  ldr       x30, [sp, #0x8]
0140  910183ff  add       sp, sp, #0x60
0144  d65f03c0  ret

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
0030  1000069d  adr       x29, 0x100002d00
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
0114  1000021d  adr       x29, 0x100002d54
0118  aa0103e6  mov       x6, x1
011c  aa0203ea  mov       x10, x2
0120  aa0203e7  mov       x7, x2
0124  aa0703eb  mov       x11, x7
0128  eb07007f  cmp       x3, x7
012c  9a9f27ea  cset      x10, lo
0130  b400006a  cbz       x10, +0x13c
0134  38236804  strb      w4, [x0, x3]
0138  14000001  b         +0x13c
013c  aa0703e5  mov       x5, x7
0140  aa0503e0  mov       x0, x5
0144  f94003fd  ldr       x29, [sp]
0148  f94007fe  ldr       x30, [sp, #0x8]
014c  910183ff  add       sp, sp, #0x60
0150  d65f03c0  ret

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
0034  1000063d  adr       x29, 0x100002008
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
010c  1000025d  adr       x29, 0x100002064
0110  aa0103e7  mov       x7, x1
0114  aa0203ea  mov       x10, x2
0118  aa0203e8  mov       x8, x2
011c  aa0803eb  mov       x11, x8
0120  eb08007f  cmp       x3, x8
0124  9a9f27ea  cset      x10, lo
0128  b40000aa  cbz       x10, +0x13c
012c  d280000a  mov       x10, #0x0
0130  f863780b  ldr       x11, [x0, x3, lsl #3]
0134  f82a788b  str       x11, [x4, x10, lsl #3]
0138  14000001  b         +0x13c
013c  aa0803e6  mov       x6, x8
0140  aa0603e0  mov       x0, x6
0144  f94003fd  ldr       x29, [sp]
0148  f94007fe  ldr       x30, [sp, #0x8]
014c  910183ff  add       sp, sp, #0x60
0150  d65f03c0  ret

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
0034  1000043d  adr       x29, 0x100001d78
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
00d8  100008fd  adr       x29, 0x100001eb4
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
0208  1000021d  adr       x29, 0x100001f08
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
0034  1000043d  adr       x29, 0x100001b28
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
00d8  100008fd  adr       x29, 0x100001c64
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
0208  1000021d  adr       x29, 0x100001cb8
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
0030  1000011d  adr       x29, 0x1000027c0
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
006c  10001e5d  adr       x29, 0x100002ba4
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
0158  540015e1  b.ne      +0x414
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
0290  54000bc1  b.ne      +0x408
0294  d280014a  mov       x10, #0xa
0298  f86a792a  ldr       x10, [x9, x10, lsl #3]
029c  d280012b  mov       x11, #0x9
02a0  f86b792b  ldr       x11, [x9, x11, lsl #3]
02a4  cb0b014a  sub       x10, x10, x11
02a8  d280016b  mov       x11, #0xb
02ac  f86b792b  ldr       x11, [x9, x11, lsl #3]
02b0  eb0b015f  cmp       x10, x11
02b4  540009e2  b.hs      +0x3f0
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
0318  9a9f17ea  cset      x10, eq
031c  b400052a  cbz       x10, +0x3c0
0320  d280012b  mov       x11, #0x9
0324  f86b792b  ldr       x11, [x9, x11, lsl #3]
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
0350  d28001ab  mov       x11, #0xd
0354  f86b792b  ldr       x11, [x9, x11, lsl #3]
0358  8b0b0044  add       x4, x2, x11
035c  d28001aa  mov       x10, #0xd
0360  f86a792a  ldr       x10, [x9, x10, lsl #3]
0364  d280010b  mov       x11, #0x8
0368  f86b792b  ldr       x11, [x9, x11, lsl #3]
036c  8b0b014a  add       x10, x10, x11
0370  d28001ab  mov       x11, #0xd
0374  f86b792b  ldr       x11, [x9, x11, lsl #3]
0378  cb0b0145  sub       x5, x10, x11
037c  d280010a  mov       x10, #0x8
0380  f86a7926  ldr       x6, [x9, x10, lsl #3]
0384  aa0003f3  mov       x19, x0
0388  aa0903fc  mov       x28, x9
038c  aa0d03e0  mov       x0, x13
0390  aa0e03e1  mov       x1, x14
0394  aa0f03e2  mov       x2, x15
0398  aa0403e3  mov       x3, x4
039c  aa0503e4  mov       x4, x5
03a0  aa0f03e5  mov       x5, x15
03a4  d63f03a0  blr       x29
03a8  aa0003ea  mov       x10, x0
03ac  aa1303e0  mov       x0, x19
03b0  aa1c03e9  mov       x9, x28
03b4  aa0a03e4  mov       x4, x10
03b8  d28001ea  mov       x10, #0xf
03bc  f82a7924  str       x4, [x9, x10, lsl #3]
03c0  d280012a  mov       x10, #0x9
03c4  d28001ab  mov       x11, #0xd
03c8  f86b792b  ldr       x11, [x9, x11, lsl #3]
03cc  f82a792b  str       x11, [x9, x10, lsl #3]
03d0  d280014a  mov       x10, #0xa
03d4  d28001cb  mov       x11, #0xe
03d8  f86b792b  ldr       x11, [x9, x11, lsl #3]
03dc  f82a792b  str       x11, [x9, x10, lsl #3]
03e0  d280002a  mov       x10, #0x1
03e4  d28001cb  mov       x11, #0xe
03e8  f86b792b  ldr       x11, [x9, x11, lsl #3]
03ec  f82a780b  str       x11, [x0, x10, lsl #3]
03f0  d280014a  mov       x10, #0xa
03f4  f86a792a  ldr       x10, [x9, x10, lsl #3]
03f8  d280012b  mov       x11, #0x9
03fc  f86b792b  ldr       x11, [x9, x11, lsl #3]
0400  cb0b0148  sub       x8, x10, x11
0404  14000003  b         +0x410
0408  d280004a  mov       x10, #0x2
040c  f86a7928  ldr       x8, [x9, x10, lsl #3]
0410  14000002  b         +0x418
0414  d2800008  mov       x8, #0x0
0418  aa0803e0  mov       x0, x8
041c  f94003f3  ldr       x19, [sp]
0420  f94007fc  ldr       x28, [sp, #0x8]
0424  f9400bfd  ldr       x29, [sp, #0x10]
0428  f9400ffe  ldr       x30, [sp, #0x18]
042c  910383ff  add       sp, sp, #0xe0
0430  d65f03c0  ret
0434  14000001  b         +0x438
0438  14000001  b         +0x43c
043c  d10183ff  sub       sp, sp, #0x60
0440  f90003fd  str       x29, [sp]
0444  f90007fe  str       x30, [sp, #0x8]
0448  1000021d  adr       x29, 0x100002bf8
044c  d2800008  mov       x8, #0x0
0450  eb06011f  cmp       x8, x6
0454  540000e2  b.hs      +0x470
0458  8b0800aa  add       x10, x5, x8
045c  8b08004b  add       x11, x2, x8
0460  386b680b  ldrb      w11, [x0, x11]
0464  382a686b  strb      w11, [x3, x10]
0468  91000508  add       x8, x8, #0x1
046c  17fffff9  b         +0x450
0470  aa0603e7  mov       x7, x6
0474  aa0703e0  mov       x0, x7
0478  f94003fd  ldr       x29, [sp]
047c  f94007fe  ldr       x30, [sp, #0x8]
0480  910183ff  add       sp, sp, #0x60
0484  d65f03c0  ret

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
0030  1000011d  adr       x29, 0x100002330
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
006c  10001e9d  adr       x29, 0x10000271c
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
0158  54001621  b.ne      +0x41c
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
0290  54000c01  b.ne      +0x410
0294  d280014a  mov       x10, #0xa
0298  f86a792a  ldr       x10, [x9, x10, lsl #3]
029c  d280012b  mov       x11, #0x9
02a0  f86b792b  ldr       x11, [x9, x11, lsl #3]
02a4  cb0b014a  sub       x10, x10, x11
02a8  d280016b  mov       x11, #0xb
02ac  f86b792b  ldr       x11, [x9, x11, lsl #3]
02b0  eb0b015f  cmp       x10, x11
02b4  54000a22  b.hs      +0x3f8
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
0318  9a9f17ea  cset      x10, eq
031c  b400056a  cbz       x10, +0x3c8
0320  d280012c  mov       x12, #0x9
0324  f86c792c  ldr       x12, [x9, x12, lsl #3]
0328  d37df18b  lsl       x11, x12, #3
032c  8b0b004d  add       x13, x2, x11
0330  d280012a  mov       x10, #0x9
0334  f86a792a  ldr       x10, [x9, x10, lsl #3]
0338  d280010b  mov       x11, #0x8
033c  f86b792b  ldr       x11, [x9, x11, lsl #3]
0340  8b0b014a  add       x10, x10, x11
0344  d280012b  mov       x11, #0x9
0348  f86b792b  ldr       x11, [x9, x11, lsl #3]
034c  cb0b014e  sub       x14, x10, x11
0350  d280000f  mov       x15, #0x0
0354  d28001ac  mov       x12, #0xd
0358  f86c792c  ldr       x12, [x9, x12, lsl #3]
035c  d37df18b  lsl       x11, x12, #3
0360  8b0b0044  add       x4, x2, x11
0364  d28001aa  mov       x10, #0xd
0368  f86a792a  ldr       x10, [x9, x10, lsl #3]
036c  d280010b  mov       x11, #0x8
0370  f86b792b  ldr       x11, [x9, x11, lsl #3]
0374  8b0b014a  add       x10, x10, x11
0378  d28001ab  mov       x11, #0xd
037c  f86b792b  ldr       x11, [x9, x11, lsl #3]
0380  cb0b0145  sub       x5, x10, x11
0384  d280010a  mov       x10, #0x8
0388  f86a7926  ldr       x6, [x9, x10, lsl #3]
038c  aa0003f3  mov       x19, x0
0390  aa0903fc  mov       x28, x9
0394  aa0d03e0  mov       x0, x13
0398  aa0e03e1  mov       x1, x14
039c  aa0f03e2  mov       x2, x15
03a0  aa0403e3  mov       x3, x4
03a4  aa0503e4  mov       x4, x5
03a8  aa0f03e5  mov       x5, x15
03ac  d63f03a0  blr       x29
03b0  aa0003ea  mov       x10, x0
03b4  aa1303e0  mov       x0, x19
03b8  aa1c03e9  mov       x9, x28
03bc  aa0a03e4  mov       x4, x10
03c0  d28001ea  mov       x10, #0xf
03c4  f82a7924  str       x4, [x9, x10, lsl #3]
03c8  d280012a  mov       x10, #0x9
03cc  d28001ab  mov       x11, #0xd
03d0  f86b792b  ldr       x11, [x9, x11, lsl #3]
03d4  f82a792b  str       x11, [x9, x10, lsl #3]
03d8  d280014a  mov       x10, #0xa
03dc  d28001cb  mov       x11, #0xe
03e0  f86b792b  ldr       x11, [x9, x11, lsl #3]
03e4  f82a792b  str       x11, [x9, x10, lsl #3]
03e8  d280002a  mov       x10, #0x1
03ec  d28001cb  mov       x11, #0xe
03f0  f86b792b  ldr       x11, [x9, x11, lsl #3]
03f4  f82a780b  str       x11, [x0, x10, lsl #3]
03f8  d280014a  mov       x10, #0xa
03fc  f86a792a  ldr       x10, [x9, x10, lsl #3]
0400  d280012b  mov       x11, #0x9
0404  f86b792b  ldr       x11, [x9, x11, lsl #3]
0408  cb0b0148  sub       x8, x10, x11
040c  14000003  b         +0x418
0410  d280004a  mov       x10, #0x2
0414  f86a7928  ldr       x8, [x9, x10, lsl #3]
0418  14000002  b         +0x420
041c  d2800008  mov       x8, #0x0
0420  aa0803e0  mov       x0, x8
0424  f94003f3  ldr       x19, [sp]
0428  f94007fc  ldr       x28, [sp, #0x8]
042c  f9400bfd  ldr       x29, [sp, #0x10]
0430  f9400ffe  ldr       x30, [sp, #0x18]
0434  910383ff  add       sp, sp, #0xe0
0438  d65f03c0  ret
043c  14000001  b         +0x440
0440  14000001  b         +0x444
0444  d10183ff  sub       sp, sp, #0x60
0448  f90003fd  str       x29, [sp]
044c  f90007fe  str       x30, [sp, #0x8]
0450  1000021d  adr       x29, 0x100002770
0454  d2800008  mov       x8, #0x0
0458  eb06011f  cmp       x8, x6
045c  540000e2  b.hs      +0x478
0460  8b0800aa  add       x10, x5, x8
0464  8b08004b  add       x11, x2, x8
0468  f86b780b  ldr       x11, [x0, x11, lsl #3]
046c  f82a786b  str       x11, [x3, x10, lsl #3]
0470  91000508  add       x8, x8, #0x1
0474  17fffff9  b         +0x458
0478  aa0603e7  mov       x7, x6
047c  aa0703e0  mov       x0, x7
0480  f94003fd  ldr       x29, [sp]
0484  f94007fe  ldr       x30, [sp, #0x8]
0488  910183ff  add       sp, sp, #0x60
048c  d65f03c0  ret
