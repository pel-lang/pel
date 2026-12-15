bench_floor:
0000  d65f03c0  ret

reserve_append8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001bdc
0010  d63f03a0  blr       x29
0014  aa0003e6  mov       x6, x0
0018  aa0603e0  mov       x0, x6
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10283ff  sub       sp, sp, #0xa0
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  10000f3d  adr       x29, 0x100001dd4
0044  910183e7  add       x7, sp, #0x60
0048  d28000e8  mov       x8, #0x7
004c  d280000a  mov       x10, #0x0
0050  f82a78e2  str       x2, [x7, x10, lsl #3]
0054  d280002a  mov       x10, #0x1
0058  f82a78e3  str       x3, [x7, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0064  d280000b  mov       x11, #0x0
0068  f86b78eb  ldr       x11, [x7, x11, lsl #3]
006c  eb0b015f  cmp       x10, x11
0070  9a9f27ea  cset      x10, lo
0074  d280000b  mov       x11, #0x0
0078  eb0b015f  cmp       x10, x11
007c  9a9f17ea  cset      x10, eq
0080  d280002c  mov       x12, #0x1
0084  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0088  eb0c003f  cmp       x1, x12
008c  9a9f27eb  cset      x11, lo
0090  d280000c  mov       x12, #0x0
0094  eb0c017f  cmp       x11, x12
0098  9a9f17eb  cset      x11, eq
009c  8b0b014a  add       x10, x10, x11
00a0  d280004b  mov       x11, #0x2
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f17ea  cset      x10, eq
00ac  b4000b0a  cbz       x10, +0x20c
00b0  d280004a  mov       x10, #0x2
00b4  d280000b  mov       x11, #0x0
00b8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00bc  f82a78eb  str       x11, [x7, x10, lsl #3]
00c0  d280006a  mov       x10, #0x3
00c4  d280002b  mov       x11, #0x1
00c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00cc  f82a78eb  str       x11, [x7, x10, lsl #3]
00d0  d280008a  mov       x10, #0x4
00d4  d280000b  mov       x11, #0x0
00d8  f82a78eb  str       x11, [x7, x10, lsl #3]
00dc  d280008a  mov       x10, #0x4
00e0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00e4  d280000b  mov       x11, #0x0
00e8  eb0b015f  cmp       x10, x11
00ec  9a9f17ea  cset      x10, eq
00f0  d280004b  mov       x11, #0x2
00f4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00f8  cb02016b  sub       x11, x11, x2
00fc  eb05017f  cmp       x11, x5
0100  9a9f27eb  cset      x11, lo
0104  8b0b014a  add       x10, x10, x11
0108  d280004b  mov       x11, #0x2
010c  eb0b015f  cmp       x10, x11
0110  54000781  b.ne      +0x200
0114  d280004a  mov       x10, #0x2
0118  f86a78ea  ldr       x10, [x7, x10, lsl #3]
011c  eb01015f  cmp       x10, x1
0120  540000a1  b.ne      +0x134
0124  d280008a  mov       x10, #0x4
0128  d280002b  mov       x11, #0x1
012c  f82a78eb  str       x11, [x7, x10, lsl #3]
0130  14000033  b         +0x1fc
0134  d28000aa  mov       x10, #0x5
0138  d280004b  mov       x11, #0x2
013c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0140  d280002c  mov       x12, #0x1
0144  8b0c016b  add       x11, x11, x12
0148  f82a78eb  str       x11, [x7, x10, lsl #3]
014c  d28000ab  mov       x11, #0x5
0150  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0154  eb0b003f  cmp       x1, x11
0158  9a9f27ea  cset      x10, lo
015c  d280000b  mov       x11, #0x0
0160  eb0b015f  cmp       x10, x11
0164  540004c1  b.ne      +0x1fc
0168  d280006a  mov       x10, #0x3
016c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0170  d28000ab  mov       x11, #0x5
0174  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0178  eb0b015f  cmp       x10, x11
017c  9a9f27ea  cset      x10, lo
0180  b40000aa  cbz       x10, +0x194
0184  d280006a  mov       x10, #0x3
0188  d28000ab  mov       x11, #0x5
018c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0190  f82a78eb  str       x11, [x7, x10, lsl #3]
0194  d280004a  mov       x10, #0x2
0198  f86a78ea  ldr       x10, [x7, x10, lsl #3]
019c  d280006b  mov       x11, #0x3
01a0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01a4  eb0b015f  cmp       x10, x11
01a8  54000282  b.hs      +0x1f8
01ac  d28000ca  mov       x10, #0x6
01b0  d280004b  mov       x11, #0x2
01b4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01b8  cb02016b  sub       x11, x11, x2
01bc  386b688b  ldrb      w11, [x4, x11]
01c0  f82a78eb  str       x11, [x7, x10, lsl #3]
01c4  d280004a  mov       x10, #0x2
01c8  d280004b  mov       x11, #0x2
01cc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01d0  d280002c  mov       x12, #0x1
01d4  8b0c016b  add       x11, x11, x12
01d8  f82a78eb  str       x11, [x7, x10, lsl #3]
01dc  d280004a  mov       x10, #0x2
01e0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01e4  d100054a  sub       x10, x10, #0x1
01e8  d28000cb  mov       x11, #0x6
01ec  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01f0  382a680b  strb      w11, [x0, x10]
01f4  14000001  b         +0x1f8
01f8  14000001  b         +0x1fc
01fc  17ffffb8  b         +0xdc
0200  d280004a  mov       x10, #0x2
0204  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0208  14000002  b         +0x210
020c  d2800006  mov       x6, #0x0
0210  aa0603e0  mov       x0, x6
0214  f94003fd  ldr       x29, [sp]
0218  f94007fe  ldr       x30, [sp, #0x8]
021c  910283ff  add       sp, sp, #0xa0
0220  d65f03c0  ret

reserve_append64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000019ac
0010  d63f03a0  blr       x29
0014  aa0003e6  mov       x6, x0
0018  aa0603e0  mov       x0, x6
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10283ff  sub       sp, sp, #0xa0
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  10000f3d  adr       x29, 0x100001ba4
0044  910183e7  add       x7, sp, #0x60
0048  d28000e8  mov       x8, #0x7
004c  d280000a  mov       x10, #0x0
0050  f82a78e2  str       x2, [x7, x10, lsl #3]
0054  d280002a  mov       x10, #0x1
0058  f82a78e3  str       x3, [x7, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0064  d280000b  mov       x11, #0x0
0068  f86b78eb  ldr       x11, [x7, x11, lsl #3]
006c  eb0b015f  cmp       x10, x11
0070  9a9f27ea  cset      x10, lo
0074  d280000b  mov       x11, #0x0
0078  eb0b015f  cmp       x10, x11
007c  9a9f17ea  cset      x10, eq
0080  d280002c  mov       x12, #0x1
0084  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0088  eb0c003f  cmp       x1, x12
008c  9a9f27eb  cset      x11, lo
0090  d280000c  mov       x12, #0x0
0094  eb0c017f  cmp       x11, x12
0098  9a9f17eb  cset      x11, eq
009c  8b0b014a  add       x10, x10, x11
00a0  d280004b  mov       x11, #0x2
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f17ea  cset      x10, eq
00ac  b4000b0a  cbz       x10, +0x20c
00b0  d280004a  mov       x10, #0x2
00b4  d280000b  mov       x11, #0x0
00b8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00bc  f82a78eb  str       x11, [x7, x10, lsl #3]
00c0  d280006a  mov       x10, #0x3
00c4  d280002b  mov       x11, #0x1
00c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00cc  f82a78eb  str       x11, [x7, x10, lsl #3]
00d0  d280008a  mov       x10, #0x4
00d4  d280000b  mov       x11, #0x0
00d8  f82a78eb  str       x11, [x7, x10, lsl #3]
00dc  d280008a  mov       x10, #0x4
00e0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00e4  d280000b  mov       x11, #0x0
00e8  eb0b015f  cmp       x10, x11
00ec  9a9f17ea  cset      x10, eq
00f0  d280004b  mov       x11, #0x2
00f4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00f8  cb02016b  sub       x11, x11, x2
00fc  eb05017f  cmp       x11, x5
0100  9a9f27eb  cset      x11, lo
0104  8b0b014a  add       x10, x10, x11
0108  d280004b  mov       x11, #0x2
010c  eb0b015f  cmp       x10, x11
0110  54000781  b.ne      +0x200
0114  d280004a  mov       x10, #0x2
0118  f86a78ea  ldr       x10, [x7, x10, lsl #3]
011c  eb01015f  cmp       x10, x1
0120  540000a1  b.ne      +0x134
0124  d280008a  mov       x10, #0x4
0128  d280002b  mov       x11, #0x1
012c  f82a78eb  str       x11, [x7, x10, lsl #3]
0130  14000033  b         +0x1fc
0134  d28000aa  mov       x10, #0x5
0138  d280004b  mov       x11, #0x2
013c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0140  d280002c  mov       x12, #0x1
0144  8b0c016b  add       x11, x11, x12
0148  f82a78eb  str       x11, [x7, x10, lsl #3]
014c  d28000ab  mov       x11, #0x5
0150  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0154  eb0b003f  cmp       x1, x11
0158  9a9f27ea  cset      x10, lo
015c  d280000b  mov       x11, #0x0
0160  eb0b015f  cmp       x10, x11
0164  540004c1  b.ne      +0x1fc
0168  d280006a  mov       x10, #0x3
016c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0170  d28000ab  mov       x11, #0x5
0174  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0178  eb0b015f  cmp       x10, x11
017c  9a9f27ea  cset      x10, lo
0180  b40000aa  cbz       x10, +0x194
0184  d280006a  mov       x10, #0x3
0188  d28000ab  mov       x11, #0x5
018c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0190  f82a78eb  str       x11, [x7, x10, lsl #3]
0194  d280004a  mov       x10, #0x2
0198  f86a78ea  ldr       x10, [x7, x10, lsl #3]
019c  d280006b  mov       x11, #0x3
01a0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01a4  eb0b015f  cmp       x10, x11
01a8  54000282  b.hs      +0x1f8
01ac  d28000ca  mov       x10, #0x6
01b0  d280004b  mov       x11, #0x2
01b4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01b8  cb02016b  sub       x11, x11, x2
01bc  f86b788b  ldr       x11, [x4, x11, lsl #3]
01c0  f82a78eb  str       x11, [x7, x10, lsl #3]
01c4  d280004a  mov       x10, #0x2
01c8  d280004b  mov       x11, #0x2
01cc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01d0  d280002c  mov       x12, #0x1
01d4  8b0c016b  add       x11, x11, x12
01d8  f82a78eb  str       x11, [x7, x10, lsl #3]
01dc  d280004a  mov       x10, #0x2
01e0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01e4  d100054a  sub       x10, x10, #0x1
01e8  d28000cb  mov       x11, #0x6
01ec  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01f0  f82a780b  str       x11, [x0, x10, lsl #3]
01f4  14000001  b         +0x1f8
01f8  14000001  b         +0x1fc
01fc  17ffffb8  b         +0xdc
0200  d280004a  mov       x10, #0x2
0204  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0208  14000002  b         +0x210
020c  d2800006  mov       x6, #0x0
0210  aa0603e0  mov       x0, x6
0214  f94003fd  ldr       x29, [sp]
0218  f94007fe  ldr       x30, [sp, #0x8]
021c  910283ff  add       sp, sp, #0xa0
0220  d65f03c0  ret

reserve_extend8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000015d  adr       x29, 0x100001fd4
0010  d3401ca7  ubfx      x7, x5, #0, #8
0014  aa0703e5  mov       x5, x7
0018  d63f03a0  blr       x29
001c  aa0003e6  mov       x6, x0
0020  aa0603e0  mov       x0, x6
0024  f94003fd  ldr       x29, [sp]
0028  f94007fe  ldr       x30, [sp, #0x8]
002c  910183ff  add       sp, sp, #0x60
0030  d65f03c0  ret
0034  14000001  b         +0x38
0038  14000001  b         +0x3c
003c  d10243ff  sub       sp, sp, #0x90
0040  f90003fd  str       x29, [sp]
0044  f90007fe  str       x30, [sp, #0x8]
0048  10000c1d  adr       x29, 0x100002168
004c  910183e7  add       x7, sp, #0x60
0050  d28000c8  mov       x8, #0x6
0054  d280000a  mov       x10, #0x0
0058  f82a78e2  str       x2, [x7, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  f82a78e3  str       x3, [x7, x10, lsl #3]
0064  d280002a  mov       x10, #0x1
0068  f86a78ea  ldr       x10, [x7, x10, lsl #3]
006c  d280000b  mov       x11, #0x0
0070  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0074  eb0b015f  cmp       x10, x11
0078  9a9f27ea  cset      x10, lo
007c  d280000b  mov       x11, #0x0
0080  eb0b015f  cmp       x10, x11
0084  9a9f17ea  cset      x10, eq
0088  d280002c  mov       x12, #0x1
008c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0090  eb0c003f  cmp       x1, x12
0094  9a9f27eb  cset      x11, lo
0098  d280000c  mov       x12, #0x0
009c  eb0c017f  cmp       x11, x12
00a0  9a9f17eb  cset      x11, eq
00a4  8b0b014a  add       x10, x10, x11
00a8  d280004b  mov       x11, #0x2
00ac  eb0b015f  cmp       x10, x11
00b0  9a9f17ea  cset      x10, eq
00b4  b40007ea  cbz       x10, +0x1b0
00b8  d280004a  mov       x10, #0x2
00bc  d280000b  mov       x11, #0x0
00c0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00c4  f82a78eb  str       x11, [x7, x10, lsl #3]
00c8  d280006a  mov       x10, #0x3
00cc  d280002b  mov       x11, #0x1
00d0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00d4  f82a78eb  str       x11, [x7, x10, lsl #3]
00d8  d280004a  mov       x10, #0x2
00dc  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00e0  eb04015f  cmp       x10, x4
00e4  54000602  b.hs      +0x1a4
00e8  d280008a  mov       x10, #0x4
00ec  d280004b  mov       x11, #0x2
00f0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00f4  d280002c  mov       x12, #0x1
00f8  8b0c016b  add       x11, x11, x12
00fc  f82a78eb  str       x11, [x7, x10, lsl #3]
0100  d280008b  mov       x11, #0x4
0104  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0108  eb0b003f  cmp       x1, x11
010c  9a9f27ea  cset      x10, lo
0110  d280000b  mov       x11, #0x0
0114  eb0b015f  cmp       x10, x11
0118  54000441  b.ne      +0x1a0
011c  d280006a  mov       x10, #0x3
0120  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0124  d280008b  mov       x11, #0x4
0128  f86b78eb  ldr       x11, [x7, x11, lsl #3]
012c  eb0b015f  cmp       x10, x11
0130  9a9f27ea  cset      x10, lo
0134  b40000aa  cbz       x10, +0x148
0138  d280006a  mov       x10, #0x3
013c  d280008b  mov       x11, #0x4
0140  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0144  f82a78eb  str       x11, [x7, x10, lsl #3]
0148  d280004a  mov       x10, #0x2
014c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0150  d280006b  mov       x11, #0x3
0154  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0158  eb0b015f  cmp       x10, x11
015c  54000202  b.hs      +0x19c
0160  d28000aa  mov       x10, #0x5
0164  f82a78e5  str       x5, [x7, x10, lsl #3]
0168  d280004a  mov       x10, #0x2
016c  d280004b  mov       x11, #0x2
0170  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0174  d280002c  mov       x12, #0x1
0178  8b0c016b  add       x11, x11, x12
017c  f82a78eb  str       x11, [x7, x10, lsl #3]
0180  d280004a  mov       x10, #0x2
0184  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0188  d100054a  sub       x10, x10, #0x1
018c  d28000ab  mov       x11, #0x5
0190  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0194  382a680b  strb      w11, [x0, x10]
0198  14000001  b         +0x19c
019c  14000001  b         +0x1a0
01a0  17ffffce  b         +0xd8
01a4  d280004a  mov       x10, #0x2
01a8  f86a78e6  ldr       x6, [x7, x10, lsl #3]
01ac  14000002  b         +0x1b4
01b0  d2800006  mov       x6, #0x0
01b4  aa0603e0  mov       x0, x6
01b8  f94003fd  ldr       x29, [sp]
01bc  f94007fe  ldr       x30, [sp, #0x8]
01c0  910243ff  add       sp, sp, #0x90
01c4  d65f03c0  ret

reserve_extend64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001e0c
0010  d63f03a0  blr       x29
0014  aa0003e6  mov       x6, x0
0018  aa0603e0  mov       x0, x6
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10243ff  sub       sp, sp, #0x90
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  10000c1d  adr       x29, 0x100001fa0
0044  910183e7  add       x7, sp, #0x60
0048  d28000c8  mov       x8, #0x6
004c  d280000a  mov       x10, #0x0
0050  f82a78e2  str       x2, [x7, x10, lsl #3]
0054  d280002a  mov       x10, #0x1
0058  f82a78e3  str       x3, [x7, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0064  d280000b  mov       x11, #0x0
0068  f86b78eb  ldr       x11, [x7, x11, lsl #3]
006c  eb0b015f  cmp       x10, x11
0070  9a9f27ea  cset      x10, lo
0074  d280000b  mov       x11, #0x0
0078  eb0b015f  cmp       x10, x11
007c  9a9f17ea  cset      x10, eq
0080  d280002c  mov       x12, #0x1
0084  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0088  eb0c003f  cmp       x1, x12
008c  9a9f27eb  cset      x11, lo
0090  d280000c  mov       x12, #0x0
0094  eb0c017f  cmp       x11, x12
0098  9a9f17eb  cset      x11, eq
009c  8b0b014a  add       x10, x10, x11
00a0  d280004b  mov       x11, #0x2
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f17ea  cset      x10, eq
00ac  b40007ea  cbz       x10, +0x1a8
00b0  d280004a  mov       x10, #0x2
00b4  d280000b  mov       x11, #0x0
00b8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00bc  f82a78eb  str       x11, [x7, x10, lsl #3]
00c0  d280006a  mov       x10, #0x3
00c4  d280002b  mov       x11, #0x1
00c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00cc  f82a78eb  str       x11, [x7, x10, lsl #3]
00d0  d280004a  mov       x10, #0x2
00d4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00d8  eb04015f  cmp       x10, x4
00dc  54000602  b.hs      +0x19c
00e0  d280008a  mov       x10, #0x4
00e4  d280004b  mov       x11, #0x2
00e8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00ec  d280002c  mov       x12, #0x1
00f0  8b0c016b  add       x11, x11, x12
00f4  f82a78eb  str       x11, [x7, x10, lsl #3]
00f8  d280008b  mov       x11, #0x4
00fc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0100  eb0b003f  cmp       x1, x11
0104  9a9f27ea  cset      x10, lo
0108  d280000b  mov       x11, #0x0
010c  eb0b015f  cmp       x10, x11
0110  54000441  b.ne      +0x198
0114  d280006a  mov       x10, #0x3
0118  f86a78ea  ldr       x10, [x7, x10, lsl #3]
011c  d280008b  mov       x11, #0x4
0120  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0124  eb0b015f  cmp       x10, x11
0128  9a9f27ea  cset      x10, lo
012c  b40000aa  cbz       x10, +0x140
0130  d280006a  mov       x10, #0x3
0134  d280008b  mov       x11, #0x4
0138  f86b78eb  ldr       x11, [x7, x11, lsl #3]
013c  f82a78eb  str       x11, [x7, x10, lsl #3]
0140  d280004a  mov       x10, #0x2
0144  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0148  d280006b  mov       x11, #0x3
014c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0150  eb0b015f  cmp       x10, x11
0154  54000202  b.hs      +0x194
0158  d28000aa  mov       x10, #0x5
015c  f82a78e5  str       x5, [x7, x10, lsl #3]
0160  d280004a  mov       x10, #0x2
0164  d280004b  mov       x11, #0x2
0168  f86b78eb  ldr       x11, [x7, x11, lsl #3]
016c  d280002c  mov       x12, #0x1
0170  8b0c016b  add       x11, x11, x12
0174  f82a78eb  str       x11, [x7, x10, lsl #3]
0178  d280004a  mov       x10, #0x2
017c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0180  d100054a  sub       x10, x10, #0x1
0184  d28000ab  mov       x11, #0x5
0188  f86b78eb  ldr       x11, [x7, x11, lsl #3]
018c  f82a780b  str       x11, [x0, x10, lsl #3]
0190  14000001  b         +0x194
0194  14000001  b         +0x198
0198  17ffffce  b         +0xd0
019c  d280004a  mov       x10, #0x2
01a0  f86a78e6  ldr       x6, [x7, x10, lsl #3]
01a4  14000002  b         +0x1ac
01a8  d2800006  mov       x6, #0x0
01ac  aa0603e0  mov       x0, x6
01b0  f94003fd  ldr       x29, [sp]
01b4  f94007fe  ldr       x30, [sp, #0x8]
01b8  910243ff  add       sp, sp, #0x90
01bc  d65f03c0  ret

reserve_insert8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000015d  adr       x29, 0x1000026b4
0010  d3401ca7  ubfx      x7, x5, #0, #8
0014  aa0703e5  mov       x5, x7
0018  d63f03a0  blr       x29
001c  aa0003e6  mov       x6, x0
0020  aa0603e0  mov       x0, x6
0024  f94003fd  ldr       x29, [sp]
0028  f94007fe  ldr       x30, [sp, #0x8]
002c  910183ff  add       sp, sp, #0x60
0030  d65f03c0  ret
0034  14000001  b         +0x38
0038  14000001  b         +0x3c
003c  d103c3ff  sub       sp, sp, #0xf0
0040  f90003f3  str       x19, [sp]
0044  f90007f6  str       x22, [sp, #0x8]
0048  f9000bfa  str       x26, [sp, #0x10]
004c  f9000ffd  str       x29, [sp, #0x18]
0050  f90013fe  str       x30, [sp, #0x20]
0054  1000233d  adr       x29, 0x100002b38
0058  910183e7  add       x7, sp, #0x60
005c  d280000a  mov       x10, #0x0
0060  f82a78e2  str       x2, [x7, x10, lsl #3]
0064  d280002a  mov       x10, #0x1
0068  f82a78e3  str       x3, [x7, x10, lsl #3]
006c  d280004a  mov       x10, #0x2
0070  f82a78e4  str       x4, [x7, x10, lsl #3]
0074  d280006a  mov       x10, #0x3
0078  f82a78e5  str       x5, [x7, x10, lsl #3]
007c  d280008a  mov       x10, #0x4
0080  d280000b  mov       x11, #0x0
0084  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0088  f82a78eb  str       x11, [x7, x10, lsl #3]
008c  d28000aa  mov       x10, #0x5
0090  d280002b  mov       x11, #0x1
0094  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0098  f82a78eb  str       x11, [x7, x10, lsl #3]
009c  d28000aa  mov       x10, #0x5
00a0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00a4  d280008b  mov       x11, #0x4
00a8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00ac  eb0b015f  cmp       x10, x11
00b0  9a9f27ea  cset      x10, lo
00b4  d280000b  mov       x11, #0x0
00b8  eb0b015f  cmp       x10, x11
00bc  9a9f17ea  cset      x10, eq
00c0  d28000ac  mov       x12, #0x5
00c4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00c8  eb0c003f  cmp       x1, x12
00cc  9a9f27eb  cset      x11, lo
00d0  d280000c  mov       x12, #0x0
00d4  eb0c017f  cmp       x11, x12
00d8  9a9f17eb  cset      x11, eq
00dc  8b0b014a  add       x10, x10, x11
00e0  d280004b  mov       x11, #0x2
00e4  eb0b015f  cmp       x10, x11
00e8  9a9f17ea  cset      x10, eq
00ec  b4001d4a  cbz       x10, +0x494
00f0  d28000ca  mov       x10, #0x6
00f4  d280008b  mov       x11, #0x4
00f8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00fc  f82a78eb  str       x11, [x7, x10, lsl #3]
0100  d28000ea  mov       x10, #0x7
0104  d280000b  mov       x11, #0x0
0108  f82a78eb  str       x11, [x7, x10, lsl #3]
010c  d280010a  mov       x10, #0x8
0110  d28000ab  mov       x11, #0x5
0114  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0118  f82a78eb  str       x11, [x7, x10, lsl #3]
011c  d280012a  mov       x10, #0x9
0120  d280010b  mov       x11, #0x8
0124  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0128  f82a78eb  str       x11, [x7, x10, lsl #3]
012c  d280014a  mov       x10, #0xa
0130  d280002b  mov       x11, #0x1
0134  f82a78eb  str       x11, [x7, x10, lsl #3]
0138  d280012b  mov       x11, #0x9
013c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0140  cb0b002a  sub       x10, x1, x11
0144  d280014b  mov       x11, #0xa
0148  f86b78eb  ldr       x11, [x7, x11, lsl #3]
014c  eb0b015f  cmp       x10, x11
0150  9a9f27ea  cset      x10, lo
0154  d280000b  mov       x11, #0x0
0158  eb0b015f  cmp       x10, x11
015c  54001981  b.ne      +0x48c
0160  d280016a  mov       x10, #0xb
0164  d280012b  mov       x11, #0x9
0168  f86b78eb  ldr       x11, [x7, x11, lsl #3]
016c  d280014c  mov       x12, #0xa
0170  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0174  8b0c016b  add       x11, x11, x12
0178  f82a78eb  str       x11, [x7, x10, lsl #3]
017c  d280018a  mov       x10, #0xc
0180  d280004b  mov       x11, #0x2
0184  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0188  f82a78eb  str       x11, [x7, x10, lsl #3]
018c  d28001aa  mov       x10, #0xd
0190  d280016b  mov       x11, #0xb
0194  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0198  f82a78eb  str       x11, [x7, x10, lsl #3]
019c  d280012a  mov       x10, #0x9
01a0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01a4  d280018b  mov       x11, #0xc
01a8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01ac  eb0b015f  cmp       x10, x11
01b0  9a9f27ea  cset      x10, lo
01b4  d280000b  mov       x11, #0x0
01b8  eb0b015f  cmp       x10, x11
01bc  9a9f17ea  cset      x10, eq
01c0  d280000b  mov       x11, #0x0
01c4  eb0b015f  cmp       x10, x11
01c8  9a9f17ea  cset      x10, eq
01cc  d280012b  mov       x11, #0x9
01d0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01d4  d280016c  mov       x12, #0xb
01d8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
01dc  eb0c017f  cmp       x11, x12
01e0  9a9f17eb  cset      x11, eq
01e4  d280000c  mov       x12, #0x0
01e8  eb0c017f  cmp       x11, x12
01ec  9a9f17eb  cset      x11, eq
01f0  8b0b014a  add       x10, x10, x11
01f4  d280004b  mov       x11, #0x2
01f8  eb0b015f  cmp       x10, x11
01fc  9a9f17ea  cset      x10, eq
0200  d280000b  mov       x11, #0x0
0204  eb0b015f  cmp       x10, x11
0208  54000081  b.ne      +0x218
020c  d28001aa  mov       x10, #0xd
0210  d280000b  mov       x11, #0x0
0214  f82a78eb  str       x11, [x7, x10, lsl #3]
0218  d28001ca  mov       x10, #0xe
021c  d28001ab  mov       x11, #0xd
0220  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0224  f82a78eb  str       x11, [x7, x10, lsl #3]
0228  d280010a  mov       x10, #0x8
022c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0230  d280018b  mov       x11, #0xc
0234  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0238  eb0b015f  cmp       x10, x11
023c  9a9f27ea  cset      x10, lo
0240  d280000b  mov       x11, #0x0
0244  eb0b015f  cmp       x10, x11
0248  9a9f17ea  cset      x10, eq
024c  d280000b  mov       x11, #0x0
0250  eb0b015f  cmp       x10, x11
0254  9a9f17ea  cset      x10, eq
0258  d28001cc  mov       x12, #0xe
025c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0260  cb0c002b  sub       x11, x1, x12
0264  d280018c  mov       x12, #0xc
0268  f86c78ec  ldr       x12, [x7, x12, lsl #3]
026c  eb0c017f  cmp       x11, x12
0270  9a9f27eb  cset      x11, lo
0274  d280000c  mov       x12, #0x0
0278  eb0c017f  cmp       x11, x12
027c  9a9f17eb  cset      x11, eq
0280  d280000c  mov       x12, #0x0
0284  eb0c017f  cmp       x11, x12
0288  9a9f17eb  cset      x11, eq
028c  8b0b014a  add       x10, x10, x11
0290  d280004b  mov       x11, #0x2
0294  eb0b015f  cmp       x10, x11
0298  9a9f17ea  cset      x10, eq
029c  d280000b  mov       x11, #0x0
02a0  eb0b015f  cmp       x10, x11
02a4  54000e21  b.ne      +0x468
02a8  d280010a  mov       x10, #0x8
02ac  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02b0  d28000eb  mov       x11, #0x7
02b4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02b8  cb0b014a  sub       x10, x10, x11
02bc  d280018b  mov       x11, #0xc
02c0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02c4  eb0b015f  cmp       x10, x11
02c8  54000982  b.hs      +0x3f8
02cc  d28001ea  mov       x10, #0xf
02d0  d28001cb  mov       x11, #0xe
02d4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02d8  d280018c  mov       x12, #0xc
02dc  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02e0  8b0c016b  add       x11, x11, x12
02e4  f82a78eb  str       x11, [x7, x10, lsl #3]
02e8  d28001ca  mov       x10, #0xe
02ec  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02f0  d280000b  mov       x11, #0x0
02f4  eb0b015f  cmp       x10, x11
02f8  9a9f17ea  cset      x10, eq
02fc  d280000b  mov       x11, #0x0
0300  eb0b015f  cmp       x10, x11
0304  9a9f17ea  cset      x10, eq
0308  d280000b  mov       x11, #0x0
030c  d28000cc  mov       x12, #0x6
0310  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0314  eb0c017f  cmp       x11, x12
0318  9a9f27eb  cset      x11, lo
031c  8b0b014a  add       x10, x10, x11
0320  d280004b  mov       x11, #0x2
0324  eb0b015f  cmp       x10, x11
0328  9a9f17ea  cset      x10, eq
032c  b400056a  cbz       x10, +0x3d8
0330  d28000eb  mov       x11, #0x7
0334  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0338  8b0b000f  add       x15, x0, x11
033c  d28000ea  mov       x10, #0x7
0340  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0344  d28000cb  mov       x11, #0x6
0348  f86b78eb  ldr       x11, [x7, x11, lsl #3]
034c  8b0b014a  add       x10, x10, x11
0350  d28000eb  mov       x11, #0x7
0354  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0358  cb0b0142  sub       x2, x10, x11
035c  d2800003  mov       x3, #0x0
0360  d28001cb  mov       x11, #0xe
0364  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0368  8b0b0004  add       x4, x0, x11
036c  d28001ca  mov       x10, #0xe
0370  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0374  d28000cb  mov       x11, #0x6
0378  f86b78eb  ldr       x11, [x7, x11, lsl #3]
037c  8b0b014a  add       x10, x10, x11
0380  d28001cb  mov       x11, #0xe
0384  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0388  cb0b0145  sub       x5, x10, x11
038c  d28000ca  mov       x10, #0x6
0390  f86a78e8  ldr       x8, [x7, x10, lsl #3]
0394  aa0003f3  mov       x19, x0
0398  aa0303f6  mov       x22, x3
039c  aa0703fa  mov       x26, x7
03a0  aa0f03e0  mov       x0, x15
03a4  aa0203e1  mov       x1, x2
03a8  aa0303e2  mov       x2, x3
03ac  aa0403e3  mov       x3, x4
03b0  aa0503e4  mov       x4, x5
03b4  aa1603e5  mov       x5, x22
03b8  aa0803e6  mov       x6, x8
03bc  d63f03a0  blr       x29
03c0  aa0003ea  mov       x10, x0
03c4  aa1303e0  mov       x0, x19
03c8  aa1a03e7  mov       x7, x26
03cc  aa0a03e2  mov       x2, x10
03d0  d280020a  mov       x10, #0x10
03d4  f82a78e2  str       x2, [x7, x10, lsl #3]
03d8  d28000ea  mov       x10, #0x7
03dc  d28001cb  mov       x11, #0xe
03e0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03e4  f82a78eb  str       x11, [x7, x10, lsl #3]
03e8  d280010a  mov       x10, #0x8
03ec  d28001eb  mov       x11, #0xf
03f0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03f4  f82a78eb  str       x11, [x7, x10, lsl #3]
03f8  d28000ca  mov       x10, #0x6
03fc  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0400  d280010b  mov       x11, #0x8
0404  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0408  d28000ec  mov       x12, #0x7
040c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0410  cb0c016b  sub       x11, x11, x12
0414  eb0b015f  cmp       x10, x11
0418  54000282  b.hs      +0x468
041c  d280022a  mov       x10, #0x11
0420  d280006b  mov       x11, #0x3
0424  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0428  f82a78eb  str       x11, [x7, x10, lsl #3]
042c  d28000ca  mov       x10, #0x6
0430  d28000cb  mov       x11, #0x6
0434  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0438  d280002c  mov       x12, #0x1
043c  8b0c016b  add       x11, x11, x12
0440  f82a78eb  str       x11, [x7, x10, lsl #3]
0444  d28000ea  mov       x10, #0x7
0448  f86a78ea  ldr       x10, [x7, x10, lsl #3]
044c  d28000cb  mov       x11, #0x6
0450  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0454  d100056b  sub       x11, x11, #0x1
0458  8b0b014a  add       x10, x10, x11
045c  d280022b  mov       x11, #0x11
0460  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0464  382a680b  strb      w11, [x0, x10]
0468  d28000ea  mov       x10, #0x7
046c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0470  d28000cb  mov       x11, #0x6
0474  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0478  8b0b014a  add       x10, x10, x11
047c  d28000eb  mov       x11, #0x7
0480  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0484  cb0b0146  sub       x6, x10, x11
0488  14000002  b         +0x490
048c  d2800006  mov       x6, #0x0
0490  14000002  b         +0x498
0494  d2800006  mov       x6, #0x0
0498  aa0603e0  mov       x0, x6
049c  f94003f3  ldr       x19, [sp]
04a0  f94007f6  ldr       x22, [sp, #0x8]
04a4  f9400bfa  ldr       x26, [sp, #0x10]
04a8  f9400ffd  ldr       x29, [sp, #0x18]
04ac  f94013fe  ldr       x30, [sp, #0x20]
04b0  9103c3ff  add       sp, sp, #0xf0
04b4  d65f03c0  ret
04b8  14000001  b         +0x4bc
04bc  14000001  b         +0x4c0
04c0  d10183ff  sub       sp, sp, #0x60
04c4  f90003fd  str       x29, [sp]
04c8  f90007fe  str       x30, [sp, #0x8]
04cc  1000021d  adr       x29, 0x100002b8c
04d0  d2800008  mov       x8, #0x0
04d4  eb06011f  cmp       x8, x6
04d8  540000e2  b.hs      +0x4f4
04dc  8b0800aa  add       x10, x5, x8
04e0  8b08004b  add       x11, x2, x8
04e4  386b680b  ldrb      w11, [x0, x11]
04e8  382a686b  strb      w11, [x3, x10]
04ec  91000508  add       x8, x8, #0x1
04f0  17fffff9  b         +0x4d4
04f4  aa0603e7  mov       x7, x6
04f8  aa0703e0  mov       x0, x7
04fc  f94003fd  ldr       x29, [sp]
0500  f94007fe  ldr       x30, [sp, #0x8]
0504  910183ff  add       sp, sp, #0x60
0508  d65f03c0  ret

reserve_insert64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000219c
0010  d63f03a0  blr       x29
0014  aa0003e6  mov       x6, x0
0018  aa0603e0  mov       x0, x6
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d103c3ff  sub       sp, sp, #0xf0
0038  f90003f3  str       x19, [sp]
003c  f90007f6  str       x22, [sp, #0x8]
0040  f9000bfa  str       x26, [sp, #0x10]
0044  f9000ffd  str       x29, [sp, #0x18]
0048  f90013fe  str       x30, [sp, #0x20]
004c  1000237d  adr       x29, 0x100002628
0050  910183e7  add       x7, sp, #0x60
0054  d280000a  mov       x10, #0x0
0058  f82a78e2  str       x2, [x7, x10, lsl #3]
005c  d280002a  mov       x10, #0x1
0060  f82a78e3  str       x3, [x7, x10, lsl #3]
0064  d280004a  mov       x10, #0x2
0068  f82a78e4  str       x4, [x7, x10, lsl #3]
006c  d280006a  mov       x10, #0x3
0070  f82a78e5  str       x5, [x7, x10, lsl #3]
0074  d280008a  mov       x10, #0x4
0078  d280000b  mov       x11, #0x0
007c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0080  f82a78eb  str       x11, [x7, x10, lsl #3]
0084  d28000aa  mov       x10, #0x5
0088  d280002b  mov       x11, #0x1
008c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0090  f82a78eb  str       x11, [x7, x10, lsl #3]
0094  d28000aa  mov       x10, #0x5
0098  f86a78ea  ldr       x10, [x7, x10, lsl #3]
009c  d280008b  mov       x11, #0x4
00a0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f27ea  cset      x10, lo
00ac  d280000b  mov       x11, #0x0
00b0  eb0b015f  cmp       x10, x11
00b4  9a9f17ea  cset      x10, eq
00b8  d28000ac  mov       x12, #0x5
00bc  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00c0  eb0c003f  cmp       x1, x12
00c4  9a9f27eb  cset      x11, lo
00c8  d280000c  mov       x12, #0x0
00cc  eb0c017f  cmp       x11, x12
00d0  9a9f17eb  cset      x11, eq
00d4  8b0b014a  add       x10, x10, x11
00d8  d280004b  mov       x11, #0x2
00dc  eb0b015f  cmp       x10, x11
00e0  9a9f17ea  cset      x10, eq
00e4  b4001d8a  cbz       x10, +0x494
00e8  d28000ca  mov       x10, #0x6
00ec  d280008b  mov       x11, #0x4
00f0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00f4  f82a78eb  str       x11, [x7, x10, lsl #3]
00f8  d28000ea  mov       x10, #0x7
00fc  d280000b  mov       x11, #0x0
0100  f82a78eb  str       x11, [x7, x10, lsl #3]
0104  d280010a  mov       x10, #0x8
0108  d28000ab  mov       x11, #0x5
010c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0110  f82a78eb  str       x11, [x7, x10, lsl #3]
0114  d280012a  mov       x10, #0x9
0118  d280010b  mov       x11, #0x8
011c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0120  f82a78eb  str       x11, [x7, x10, lsl #3]
0124  d280014a  mov       x10, #0xa
0128  d280002b  mov       x11, #0x1
012c  f82a78eb  str       x11, [x7, x10, lsl #3]
0130  d280012b  mov       x11, #0x9
0134  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0138  cb0b002a  sub       x10, x1, x11
013c  d280014b  mov       x11, #0xa
0140  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0144  eb0b015f  cmp       x10, x11
0148  9a9f27ea  cset      x10, lo
014c  d280000b  mov       x11, #0x0
0150  eb0b015f  cmp       x10, x11
0154  540019c1  b.ne      +0x48c
0158  d280016a  mov       x10, #0xb
015c  d280012b  mov       x11, #0x9
0160  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0164  d280014c  mov       x12, #0xa
0168  f86c78ec  ldr       x12, [x7, x12, lsl #3]
016c  8b0c016b  add       x11, x11, x12
0170  f82a78eb  str       x11, [x7, x10, lsl #3]
0174  d280018a  mov       x10, #0xc
0178  d280004b  mov       x11, #0x2
017c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0180  f82a78eb  str       x11, [x7, x10, lsl #3]
0184  d28001aa  mov       x10, #0xd
0188  d280016b  mov       x11, #0xb
018c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0190  f82a78eb  str       x11, [x7, x10, lsl #3]
0194  d280012a  mov       x10, #0x9
0198  f86a78ea  ldr       x10, [x7, x10, lsl #3]
019c  d280018b  mov       x11, #0xc
01a0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01a4  eb0b015f  cmp       x10, x11
01a8  9a9f27ea  cset      x10, lo
01ac  d280000b  mov       x11, #0x0
01b0  eb0b015f  cmp       x10, x11
01b4  9a9f17ea  cset      x10, eq
01b8  d280000b  mov       x11, #0x0
01bc  eb0b015f  cmp       x10, x11
01c0  9a9f17ea  cset      x10, eq
01c4  d280012b  mov       x11, #0x9
01c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01cc  d280016c  mov       x12, #0xb
01d0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
01d4  eb0c017f  cmp       x11, x12
01d8  9a9f17eb  cset      x11, eq
01dc  d280000c  mov       x12, #0x0
01e0  eb0c017f  cmp       x11, x12
01e4  9a9f17eb  cset      x11, eq
01e8  8b0b014a  add       x10, x10, x11
01ec  d280004b  mov       x11, #0x2
01f0  eb0b015f  cmp       x10, x11
01f4  9a9f17ea  cset      x10, eq
01f8  d280000b  mov       x11, #0x0
01fc  eb0b015f  cmp       x10, x11
0200  54000081  b.ne      +0x210
0204  d28001aa  mov       x10, #0xd
0208  d280000b  mov       x11, #0x0
020c  f82a78eb  str       x11, [x7, x10, lsl #3]
0210  d28001ca  mov       x10, #0xe
0214  d28001ab  mov       x11, #0xd
0218  f86b78eb  ldr       x11, [x7, x11, lsl #3]
021c  f82a78eb  str       x11, [x7, x10, lsl #3]
0220  d280010a  mov       x10, #0x8
0224  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0228  d280018b  mov       x11, #0xc
022c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0230  eb0b015f  cmp       x10, x11
0234  9a9f27ea  cset      x10, lo
0238  d280000b  mov       x11, #0x0
023c  eb0b015f  cmp       x10, x11
0240  9a9f17ea  cset      x10, eq
0244  d280000b  mov       x11, #0x0
0248  eb0b015f  cmp       x10, x11
024c  9a9f17ea  cset      x10, eq
0250  d28001cc  mov       x12, #0xe
0254  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0258  cb0c002b  sub       x11, x1, x12
025c  d280018c  mov       x12, #0xc
0260  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0264  eb0c017f  cmp       x11, x12
0268  9a9f27eb  cset      x11, lo
026c  d280000c  mov       x12, #0x0
0270  eb0c017f  cmp       x11, x12
0274  9a9f17eb  cset      x11, eq
0278  d280000c  mov       x12, #0x0
027c  eb0c017f  cmp       x11, x12
0280  9a9f17eb  cset      x11, eq
0284  8b0b014a  add       x10, x10, x11
0288  d280004b  mov       x11, #0x2
028c  eb0b015f  cmp       x10, x11
0290  9a9f17ea  cset      x10, eq
0294  d280000b  mov       x11, #0x0
0298  eb0b015f  cmp       x10, x11
029c  54000e61  b.ne      +0x468
02a0  d280010a  mov       x10, #0x8
02a4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02a8  d28000eb  mov       x11, #0x7
02ac  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02b0  cb0b014a  sub       x10, x10, x11
02b4  d280018b  mov       x11, #0xc
02b8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02bc  eb0b015f  cmp       x10, x11
02c0  540009c2  b.hs      +0x3f8
02c4  d28001ea  mov       x10, #0xf
02c8  d28001cb  mov       x11, #0xe
02cc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02d0  d280018c  mov       x12, #0xc
02d4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02d8  8b0c016b  add       x11, x11, x12
02dc  f82a78eb  str       x11, [x7, x10, lsl #3]
02e0  d28001ca  mov       x10, #0xe
02e4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02e8  d280000b  mov       x11, #0x0
02ec  eb0b015f  cmp       x10, x11
02f0  9a9f17ea  cset      x10, eq
02f4  d280000b  mov       x11, #0x0
02f8  eb0b015f  cmp       x10, x11
02fc  9a9f17ea  cset      x10, eq
0300  d280000b  mov       x11, #0x0
0304  d28000cc  mov       x12, #0x6
0308  f86c78ec  ldr       x12, [x7, x12, lsl #3]
030c  eb0c017f  cmp       x11, x12
0310  9a9f27eb  cset      x11, lo
0314  8b0b014a  add       x10, x10, x11
0318  d280004b  mov       x11, #0x2
031c  eb0b015f  cmp       x10, x11
0320  9a9f17ea  cset      x10, eq
0324  b40005aa  cbz       x10, +0x3d8
0328  d28000ec  mov       x12, #0x7
032c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0330  d37df18b  lsl       x11, x12, #3
0334  8b0b000f  add       x15, x0, x11
0338  d28000ea  mov       x10, #0x7
033c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0340  d28000cb  mov       x11, #0x6
0344  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0348  8b0b014a  add       x10, x10, x11
034c  d28000eb  mov       x11, #0x7
0350  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0354  cb0b0142  sub       x2, x10, x11
0358  d2800003  mov       x3, #0x0
035c  d28001cc  mov       x12, #0xe
0360  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0364  d37df18b  lsl       x11, x12, #3
0368  8b0b0004  add       x4, x0, x11
036c  d28001ca  mov       x10, #0xe
0370  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0374  d28000cb  mov       x11, #0x6
0378  f86b78eb  ldr       x11, [x7, x11, lsl #3]
037c  8b0b014a  add       x10, x10, x11
0380  d28001cb  mov       x11, #0xe
0384  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0388  cb0b0145  sub       x5, x10, x11
038c  d28000ca  mov       x10, #0x6
0390  f86a78e8  ldr       x8, [x7, x10, lsl #3]
0394  aa0003f3  mov       x19, x0
0398  aa0303f6  mov       x22, x3
039c  aa0703fa  mov       x26, x7
03a0  aa0f03e0  mov       x0, x15
03a4  aa0203e1  mov       x1, x2
03a8  aa0303e2  mov       x2, x3
03ac  aa0403e3  mov       x3, x4
03b0  aa0503e4  mov       x4, x5
03b4  aa1603e5  mov       x5, x22
03b8  aa0803e6  mov       x6, x8
03bc  d63f03a0  blr       x29
03c0  aa0003ea  mov       x10, x0
03c4  aa1303e0  mov       x0, x19
03c8  aa1a03e7  mov       x7, x26
03cc  aa0a03e2  mov       x2, x10
03d0  d280020a  mov       x10, #0x10
03d4  f82a78e2  str       x2, [x7, x10, lsl #3]
03d8  d28000ea  mov       x10, #0x7
03dc  d28001cb  mov       x11, #0xe
03e0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03e4  f82a78eb  str       x11, [x7, x10, lsl #3]
03e8  d280010a  mov       x10, #0x8
03ec  d28001eb  mov       x11, #0xf
03f0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03f4  f82a78eb  str       x11, [x7, x10, lsl #3]
03f8  d28000ca  mov       x10, #0x6
03fc  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0400  d280010b  mov       x11, #0x8
0404  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0408  d28000ec  mov       x12, #0x7
040c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0410  cb0c016b  sub       x11, x11, x12
0414  eb0b015f  cmp       x10, x11
0418  54000282  b.hs      +0x468
041c  d280022a  mov       x10, #0x11
0420  d280006b  mov       x11, #0x3
0424  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0428  f82a78eb  str       x11, [x7, x10, lsl #3]
042c  d28000ca  mov       x10, #0x6
0430  d28000cb  mov       x11, #0x6
0434  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0438  d280002c  mov       x12, #0x1
043c  8b0c016b  add       x11, x11, x12
0440  f82a78eb  str       x11, [x7, x10, lsl #3]
0444  d28000ea  mov       x10, #0x7
0448  f86a78ea  ldr       x10, [x7, x10, lsl #3]
044c  d28000cb  mov       x11, #0x6
0450  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0454  d100056b  sub       x11, x11, #0x1
0458  8b0b014a  add       x10, x10, x11
045c  d280022b  mov       x11, #0x11
0460  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0464  f82a780b  str       x11, [x0, x10, lsl #3]
0468  d28000ea  mov       x10, #0x7
046c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0470  d28000cb  mov       x11, #0x6
0474  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0478  8b0b014a  add       x10, x10, x11
047c  d28000eb  mov       x11, #0x7
0480  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0484  cb0b0146  sub       x6, x10, x11
0488  14000002  b         +0x490
048c  d2800006  mov       x6, #0x0
0490  14000002  b         +0x498
0494  d2800006  mov       x6, #0x0
0498  aa0603e0  mov       x0, x6
049c  f94003f3  ldr       x19, [sp]
04a0  f94007f6  ldr       x22, [sp, #0x8]
04a4  f9400bfa  ldr       x26, [sp, #0x10]
04a8  f9400ffd  ldr       x29, [sp, #0x18]
04ac  f94013fe  ldr       x30, [sp, #0x20]
04b0  9103c3ff  add       sp, sp, #0xf0
04b4  d65f03c0  ret
04b8  14000001  b         +0x4bc
04bc  14000001  b         +0x4c0
04c0  d10183ff  sub       sp, sp, #0x60
04c4  f90003fd  str       x29, [sp]
04c8  f90007fe  str       x30, [sp, #0x8]
04cc  1000021d  adr       x29, 0x10000267c
04d0  d2800008  mov       x8, #0x0
04d4  eb06011f  cmp       x8, x6
04d8  540000e2  b.hs      +0x4f4
04dc  8b0800aa  add       x10, x5, x8
04e0  8b08004b  add       x11, x2, x8
04e4  f86b780b  ldr       x11, [x0, x11, lsl #3]
04e8  f82a786b  str       x11, [x3, x10, lsl #3]
04ec  91000508  add       x8, x8, #0x1
04f0  17fffff9  b         +0x4d4
04f4  aa0603e7  mov       x7, x6
04f8  aa0703e0  mov       x0, x7
04fc  f94003fd  ldr       x29, [sp]
0500  f94007fe  ldr       x30, [sp, #0x8]
0504  910183ff  add       sp, sp, #0x60
0508  d65f03c0  ret

reserve_reserve8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000304c
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10383ff  sub       sp, sp, #0xe0
0038  f90003f6  str       x22, [sp]
003c  f90007f9  str       x25, [sp, #0x8]
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  10001f5d  adr       x29, 0x100003450
004c  910183e6  add       x6, sp, #0x60
0050  d280000a  mov       x10, #0x0
0054  f82a78c2  str       x2, [x6, x10, lsl #3]
0058  d280002a  mov       x10, #0x1
005c  f82a78c3  str       x3, [x6, x10, lsl #3]
0060  d280004a  mov       x10, #0x2
0064  f82a78c4  str       x4, [x6, x10, lsl #3]
0068  d280006a  mov       x10, #0x3
006c  d280000b  mov       x11, #0x0
0070  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0074  f82a78cb  str       x11, [x6, x10, lsl #3]
0078  d280008a  mov       x10, #0x4
007c  d280002b  mov       x11, #0x1
0080  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0084  f82a78cb  str       x11, [x6, x10, lsl #3]
0088  d280008a  mov       x10, #0x4
008c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0090  d280006b  mov       x11, #0x3
0094  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0098  eb0b015f  cmp       x10, x11
009c  9a9f27ea  cset      x10, lo
00a0  d280000b  mov       x11, #0x0
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f17ea  cset      x10, eq
00ac  d280008c  mov       x12, #0x4
00b0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00b4  eb0c003f  cmp       x1, x12
00b8  9a9f27eb  cset      x11, lo
00bc  d280000c  mov       x12, #0x0
00c0  eb0c017f  cmp       x11, x12
00c4  9a9f17eb  cset      x11, eq
00c8  8b0b014a  add       x10, x10, x11
00cc  d280004b  mov       x11, #0x2
00d0  eb0b015f  cmp       x10, x11
00d4  9a9f17ea  cset      x10, eq
00d8  b40019ca  cbz       x10, +0x410
00dc  d28000aa  mov       x10, #0x5
00e0  d280006b  mov       x11, #0x3
00e4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00e8  f82a78cb  str       x11, [x6, x10, lsl #3]
00ec  d28000ca  mov       x10, #0x6
00f0  d280000b  mov       x11, #0x0
00f4  f82a78cb  str       x11, [x6, x10, lsl #3]
00f8  d28000ea  mov       x10, #0x7
00fc  d280008b  mov       x11, #0x4
0100  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0104  f82a78cb  str       x11, [x6, x10, lsl #3]
0108  d280010a  mov       x10, #0x8
010c  d28000eb  mov       x11, #0x7
0110  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0114  f82a78cb  str       x11, [x6, x10, lsl #3]
0118  d280012a  mov       x10, #0x9
011c  d280002b  mov       x11, #0x1
0120  f82a78cb  str       x11, [x6, x10, lsl #3]
0124  d280010b  mov       x11, #0x8
0128  f86b78cb  ldr       x11, [x6, x11, lsl #3]
012c  cb0b002a  sub       x10, x1, x11
0130  d280012b  mov       x11, #0x9
0134  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0138  eb0b015f  cmp       x10, x11
013c  9a9f27ea  cset      x10, lo
0140  d280000b  mov       x11, #0x0
0144  eb0b015f  cmp       x10, x11
0148  54001601  b.ne      +0x408
014c  d280014a  mov       x10, #0xa
0150  d280010b  mov       x11, #0x8
0154  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0158  d280012c  mov       x12, #0x9
015c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0160  8b0c016b  add       x11, x11, x12
0164  f82a78cb  str       x11, [x6, x10, lsl #3]
0168  d280016a  mov       x10, #0xb
016c  d280004b  mov       x11, #0x2
0170  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0174  f82a78cb  str       x11, [x6, x10, lsl #3]
0178  d280018a  mov       x10, #0xc
017c  d280014b  mov       x11, #0xa
0180  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0184  f82a78cb  str       x11, [x6, x10, lsl #3]
0188  d280010a  mov       x10, #0x8
018c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0190  d280016b  mov       x11, #0xb
0194  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0198  eb0b015f  cmp       x10, x11
019c  9a9f27ea  cset      x10, lo
01a0  d280000b  mov       x11, #0x0
01a4  eb0b015f  cmp       x10, x11
01a8  9a9f17ea  cset      x10, eq
01ac  d280000b  mov       x11, #0x0
01b0  eb0b015f  cmp       x10, x11
01b4  9a9f17ea  cset      x10, eq
01b8  d280010b  mov       x11, #0x8
01bc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01c0  d280014c  mov       x12, #0xa
01c4  f86c78cc  ldr       x12, [x6, x12, lsl #3]
01c8  eb0c017f  cmp       x11, x12
01cc  9a9f17eb  cset      x11, eq
01d0  d280000c  mov       x12, #0x0
01d4  eb0c017f  cmp       x11, x12
01d8  9a9f17eb  cset      x11, eq
01dc  8b0b014a  add       x10, x10, x11
01e0  d280004b  mov       x11, #0x2
01e4  eb0b015f  cmp       x10, x11
01e8  9a9f17ea  cset      x10, eq
01ec  d280000b  mov       x11, #0x0
01f0  eb0b015f  cmp       x10, x11
01f4  54000081  b.ne      +0x204
01f8  d280018a  mov       x10, #0xc
01fc  d280000b  mov       x11, #0x0
0200  f82a78cb  str       x11, [x6, x10, lsl #3]
0204  d28001aa  mov       x10, #0xd
0208  d280018b  mov       x11, #0xc
020c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0210  f82a78cb  str       x11, [x6, x10, lsl #3]
0214  d28000ea  mov       x10, #0x7
0218  f86a78ca  ldr       x10, [x6, x10, lsl #3]
021c  d280016b  mov       x11, #0xb
0220  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0224  eb0b015f  cmp       x10, x11
0228  9a9f27ea  cset      x10, lo
022c  d280000b  mov       x11, #0x0
0230  eb0b015f  cmp       x10, x11
0234  9a9f17ea  cset      x10, eq
0238  d280000b  mov       x11, #0x0
023c  eb0b015f  cmp       x10, x11
0240  9a9f17ea  cset      x10, eq
0244  d28001ac  mov       x12, #0xd
0248  f86c78cc  ldr       x12, [x6, x12, lsl #3]
024c  cb0c002b  sub       x11, x1, x12
0250  d280016c  mov       x12, #0xb
0254  f86c78cc  ldr       x12, [x6, x12, lsl #3]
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
0290  54000b01  b.ne      +0x3f0
0294  d28000ea  mov       x10, #0x7
0298  f86a78ca  ldr       x10, [x6, x10, lsl #3]
029c  d28000cb  mov       x11, #0x6
02a0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02a4  cb0b014a  sub       x10, x10, x11
02a8  d280016b  mov       x11, #0xb
02ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02b0  eb0b015f  cmp       x10, x11
02b4  54000922  b.hs      +0x3d8
02b8  d28001ca  mov       x10, #0xe
02bc  d28001ab  mov       x11, #0xd
02c0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02c4  d280016c  mov       x12, #0xb
02c8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02cc  8b0c016b  add       x11, x11, x12
02d0  f82a78cb  str       x11, [x6, x10, lsl #3]
02d4  d28001aa  mov       x10, #0xd
02d8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02dc  d280000b  mov       x11, #0x0
02e0  eb0b015f  cmp       x10, x11
02e4  9a9f17ea  cset      x10, eq
02e8  d280000b  mov       x11, #0x0
02ec  eb0b015f  cmp       x10, x11
02f0  9a9f17ea  cset      x10, eq
02f4  d280000b  mov       x11, #0x0
02f8  d28000ac  mov       x12, #0x5
02fc  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0300  eb0c017f  cmp       x11, x12
0304  9a9f27eb  cset      x11, lo
0308  8b0b014a  add       x10, x10, x11
030c  d280004b  mov       x11, #0x2
0310  eb0b015f  cmp       x10, x11
0314  9a9f17ea  cset      x10, eq
0318  b400050a  cbz       x10, +0x3b8
031c  d28000cb  mov       x11, #0x6
0320  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0324  8b0b000f  add       x15, x0, x11
0328  d28000ca  mov       x10, #0x6
032c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0330  d28000ab  mov       x11, #0x5
0334  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0338  8b0b014a  add       x10, x10, x11
033c  d28000cb  mov       x11, #0x6
0340  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0344  cb0b0142  sub       x2, x10, x11
0348  d2800003  mov       x3, #0x0
034c  d28001ab  mov       x11, #0xd
0350  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0354  8b0b0004  add       x4, x0, x11
0358  d28001aa  mov       x10, #0xd
035c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0360  d28000ab  mov       x11, #0x5
0364  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0368  8b0b014a  add       x10, x10, x11
036c  d28001ab  mov       x11, #0xd
0370  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0374  cb0b0147  sub       x7, x10, x11
0378  d28000aa  mov       x10, #0x5
037c  f86a78c8  ldr       x8, [x6, x10, lsl #3]
0380  aa0303f6  mov       x22, x3
0384  aa0603f9  mov       x25, x6
0388  aa0f03e0  mov       x0, x15
038c  aa0203e1  mov       x1, x2
0390  aa0303e2  mov       x2, x3
0394  aa0403e3  mov       x3, x4
0398  aa0703e4  mov       x4, x7
039c  aa1603e5  mov       x5, x22
03a0  aa0803e6  mov       x6, x8
03a4  d63f03a0  blr       x29
03a8  aa1903e6  mov       x6, x25
03ac  aa0003e2  mov       x2, x0
03b0  d28001ea  mov       x10, #0xf
03b4  f82a78c2  str       x2, [x6, x10, lsl #3]
03b8  d28000ca  mov       x10, #0x6
03bc  d28001ab  mov       x11, #0xd
03c0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03c4  f82a78cb  str       x11, [x6, x10, lsl #3]
03c8  d28000ea  mov       x10, #0x7
03cc  d28001cb  mov       x11, #0xe
03d0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03d4  f82a78cb  str       x11, [x6, x10, lsl #3]
03d8  d28000ea  mov       x10, #0x7
03dc  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03e0  d28000cb  mov       x11, #0x6
03e4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03e8  cb0b0145  sub       x5, x10, x11
03ec  14000006  b         +0x404
03f0  d28000ea  mov       x10, #0x7
03f4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03f8  d28000cb  mov       x11, #0x6
03fc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0400  cb0b0145  sub       x5, x10, x11
0404  14000002  b         +0x40c
0408  d2800005  mov       x5, #0x0
040c  14000002  b         +0x414
0410  d2800005  mov       x5, #0x0
0414  aa0503e0  mov       x0, x5
0418  f94003f6  ldr       x22, [sp]
041c  f94007f9  ldr       x25, [sp, #0x8]
0420  f9400bfd  ldr       x29, [sp, #0x10]
0424  f9400ffe  ldr       x30, [sp, #0x18]
0428  910383ff  add       sp, sp, #0xe0
042c  d65f03c0  ret
0430  14000001  b         +0x434
0434  14000001  b         +0x438
0438  d10183ff  sub       sp, sp, #0x60
043c  f90003fd  str       x29, [sp]
0440  f90007fe  str       x30, [sp, #0x8]
0444  1000021d  adr       x29, 0x1000034a4
0448  d2800008  mov       x8, #0x0
044c  eb06011f  cmp       x8, x6
0450  540000e2  b.hs      +0x46c
0454  8b0800aa  add       x10, x5, x8
0458  8b08004b  add       x11, x2, x8
045c  386b680b  ldrb      w11, [x0, x11]
0460  382a686b  strb      w11, [x3, x10]
0464  91000508  add       x8, x8, #0x1
0468  17fffff9  b         +0x44c
046c  aa0603e7  mov       x7, x6
0470  aa0703e0  mov       x0, x7
0474  f94003fd  ldr       x29, [sp]
0478  f94007fe  ldr       x30, [sp, #0x8]
047c  910183ff  add       sp, sp, #0x60
0480  d65f03c0  ret

reserve_reserve64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100002bbc
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10383ff  sub       sp, sp, #0xe0
0038  f90003f6  str       x22, [sp]
003c  f90007f9  str       x25, [sp, #0x8]
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  10001f9d  adr       x29, 0x100002fc8
004c  910183e6  add       x6, sp, #0x60
0050  d280000a  mov       x10, #0x0
0054  f82a78c2  str       x2, [x6, x10, lsl #3]
0058  d280002a  mov       x10, #0x1
005c  f82a78c3  str       x3, [x6, x10, lsl #3]
0060  d280004a  mov       x10, #0x2
0064  f82a78c4  str       x4, [x6, x10, lsl #3]
0068  d280006a  mov       x10, #0x3
006c  d280000b  mov       x11, #0x0
0070  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0074  f82a78cb  str       x11, [x6, x10, lsl #3]
0078  d280008a  mov       x10, #0x4
007c  d280002b  mov       x11, #0x1
0080  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0084  f82a78cb  str       x11, [x6, x10, lsl #3]
0088  d280008a  mov       x10, #0x4
008c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0090  d280006b  mov       x11, #0x3
0094  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0098  eb0b015f  cmp       x10, x11
009c  9a9f27ea  cset      x10, lo
00a0  d280000b  mov       x11, #0x0
00a4  eb0b015f  cmp       x10, x11
00a8  9a9f17ea  cset      x10, eq
00ac  d280008c  mov       x12, #0x4
00b0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00b4  eb0c003f  cmp       x1, x12
00b8  9a9f27eb  cset      x11, lo
00bc  d280000c  mov       x12, #0x0
00c0  eb0c017f  cmp       x11, x12
00c4  9a9f17eb  cset      x11, eq
00c8  8b0b014a  add       x10, x10, x11
00cc  d280004b  mov       x11, #0x2
00d0  eb0b015f  cmp       x10, x11
00d4  9a9f17ea  cset      x10, eq
00d8  b4001a0a  cbz       x10, +0x418
00dc  d28000aa  mov       x10, #0x5
00e0  d280006b  mov       x11, #0x3
00e4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00e8  f82a78cb  str       x11, [x6, x10, lsl #3]
00ec  d28000ca  mov       x10, #0x6
00f0  d280000b  mov       x11, #0x0
00f4  f82a78cb  str       x11, [x6, x10, lsl #3]
00f8  d28000ea  mov       x10, #0x7
00fc  d280008b  mov       x11, #0x4
0100  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0104  f82a78cb  str       x11, [x6, x10, lsl #3]
0108  d280010a  mov       x10, #0x8
010c  d28000eb  mov       x11, #0x7
0110  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0114  f82a78cb  str       x11, [x6, x10, lsl #3]
0118  d280012a  mov       x10, #0x9
011c  d280002b  mov       x11, #0x1
0120  f82a78cb  str       x11, [x6, x10, lsl #3]
0124  d280010b  mov       x11, #0x8
0128  f86b78cb  ldr       x11, [x6, x11, lsl #3]
012c  cb0b002a  sub       x10, x1, x11
0130  d280012b  mov       x11, #0x9
0134  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0138  eb0b015f  cmp       x10, x11
013c  9a9f27ea  cset      x10, lo
0140  d280000b  mov       x11, #0x0
0144  eb0b015f  cmp       x10, x11
0148  54001641  b.ne      +0x410
014c  d280014a  mov       x10, #0xa
0150  d280010b  mov       x11, #0x8
0154  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0158  d280012c  mov       x12, #0x9
015c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0160  8b0c016b  add       x11, x11, x12
0164  f82a78cb  str       x11, [x6, x10, lsl #3]
0168  d280016a  mov       x10, #0xb
016c  d280004b  mov       x11, #0x2
0170  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0174  f82a78cb  str       x11, [x6, x10, lsl #3]
0178  d280018a  mov       x10, #0xc
017c  d280014b  mov       x11, #0xa
0180  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0184  f82a78cb  str       x11, [x6, x10, lsl #3]
0188  d280010a  mov       x10, #0x8
018c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0190  d280016b  mov       x11, #0xb
0194  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0198  eb0b015f  cmp       x10, x11
019c  9a9f27ea  cset      x10, lo
01a0  d280000b  mov       x11, #0x0
01a4  eb0b015f  cmp       x10, x11
01a8  9a9f17ea  cset      x10, eq
01ac  d280000b  mov       x11, #0x0
01b0  eb0b015f  cmp       x10, x11
01b4  9a9f17ea  cset      x10, eq
01b8  d280010b  mov       x11, #0x8
01bc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01c0  d280014c  mov       x12, #0xa
01c4  f86c78cc  ldr       x12, [x6, x12, lsl #3]
01c8  eb0c017f  cmp       x11, x12
01cc  9a9f17eb  cset      x11, eq
01d0  d280000c  mov       x12, #0x0
01d4  eb0c017f  cmp       x11, x12
01d8  9a9f17eb  cset      x11, eq
01dc  8b0b014a  add       x10, x10, x11
01e0  d280004b  mov       x11, #0x2
01e4  eb0b015f  cmp       x10, x11
01e8  9a9f17ea  cset      x10, eq
01ec  d280000b  mov       x11, #0x0
01f0  eb0b015f  cmp       x10, x11
01f4  54000081  b.ne      +0x204
01f8  d280018a  mov       x10, #0xc
01fc  d280000b  mov       x11, #0x0
0200  f82a78cb  str       x11, [x6, x10, lsl #3]
0204  d28001aa  mov       x10, #0xd
0208  d280018b  mov       x11, #0xc
020c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0210  f82a78cb  str       x11, [x6, x10, lsl #3]
0214  d28000ea  mov       x10, #0x7
0218  f86a78ca  ldr       x10, [x6, x10, lsl #3]
021c  d280016b  mov       x11, #0xb
0220  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0224  eb0b015f  cmp       x10, x11
0228  9a9f27ea  cset      x10, lo
022c  d280000b  mov       x11, #0x0
0230  eb0b015f  cmp       x10, x11
0234  9a9f17ea  cset      x10, eq
0238  d280000b  mov       x11, #0x0
023c  eb0b015f  cmp       x10, x11
0240  9a9f17ea  cset      x10, eq
0244  d28001ac  mov       x12, #0xd
0248  f86c78cc  ldr       x12, [x6, x12, lsl #3]
024c  cb0c002b  sub       x11, x1, x12
0250  d280016c  mov       x12, #0xb
0254  f86c78cc  ldr       x12, [x6, x12, lsl #3]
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
0290  54000b41  b.ne      +0x3f8
0294  d28000ea  mov       x10, #0x7
0298  f86a78ca  ldr       x10, [x6, x10, lsl #3]
029c  d28000cb  mov       x11, #0x6
02a0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02a4  cb0b014a  sub       x10, x10, x11
02a8  d280016b  mov       x11, #0xb
02ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02b0  eb0b015f  cmp       x10, x11
02b4  54000962  b.hs      +0x3e0
02b8  d28001ca  mov       x10, #0xe
02bc  d28001ab  mov       x11, #0xd
02c0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02c4  d280016c  mov       x12, #0xb
02c8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02cc  8b0c016b  add       x11, x11, x12
02d0  f82a78cb  str       x11, [x6, x10, lsl #3]
02d4  d28001aa  mov       x10, #0xd
02d8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02dc  d280000b  mov       x11, #0x0
02e0  eb0b015f  cmp       x10, x11
02e4  9a9f17ea  cset      x10, eq
02e8  d280000b  mov       x11, #0x0
02ec  eb0b015f  cmp       x10, x11
02f0  9a9f17ea  cset      x10, eq
02f4  d280000b  mov       x11, #0x0
02f8  d28000ac  mov       x12, #0x5
02fc  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0300  eb0c017f  cmp       x11, x12
0304  9a9f27eb  cset      x11, lo
0308  8b0b014a  add       x10, x10, x11
030c  d280004b  mov       x11, #0x2
0310  eb0b015f  cmp       x10, x11
0314  9a9f17ea  cset      x10, eq
0318  b400054a  cbz       x10, +0x3c0
031c  d28000cc  mov       x12, #0x6
0320  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0324  d37df18b  lsl       x11, x12, #3
0328  8b0b000f  add       x15, x0, x11
032c  d28000ca  mov       x10, #0x6
0330  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0334  d28000ab  mov       x11, #0x5
0338  f86b78cb  ldr       x11, [x6, x11, lsl #3]
033c  8b0b014a  add       x10, x10, x11
0340  d28000cb  mov       x11, #0x6
0344  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0348  cb0b0142  sub       x2, x10, x11
034c  d2800003  mov       x3, #0x0
0350  d28001ac  mov       x12, #0xd
0354  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0358  d37df18b  lsl       x11, x12, #3
035c  8b0b0004  add       x4, x0, x11
0360  d28001aa  mov       x10, #0xd
0364  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0368  d28000ab  mov       x11, #0x5
036c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0370  8b0b014a  add       x10, x10, x11
0374  d28001ab  mov       x11, #0xd
0378  f86b78cb  ldr       x11, [x6, x11, lsl #3]
037c  cb0b0147  sub       x7, x10, x11
0380  d28000aa  mov       x10, #0x5
0384  f86a78c8  ldr       x8, [x6, x10, lsl #3]
0388  aa0303f6  mov       x22, x3
038c  aa0603f9  mov       x25, x6
0390  aa0f03e0  mov       x0, x15
0394  aa0203e1  mov       x1, x2
0398  aa0303e2  mov       x2, x3
039c  aa0403e3  mov       x3, x4
03a0  aa0703e4  mov       x4, x7
03a4  aa1603e5  mov       x5, x22
03a8  aa0803e6  mov       x6, x8
03ac  d63f03a0  blr       x29
03b0  aa1903e6  mov       x6, x25
03b4  aa0003e2  mov       x2, x0
03b8  d28001ea  mov       x10, #0xf
03bc  f82a78c2  str       x2, [x6, x10, lsl #3]
03c0  d28000ca  mov       x10, #0x6
03c4  d28001ab  mov       x11, #0xd
03c8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03cc  f82a78cb  str       x11, [x6, x10, lsl #3]
03d0  d28000ea  mov       x10, #0x7
03d4  d28001cb  mov       x11, #0xe
03d8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03dc  f82a78cb  str       x11, [x6, x10, lsl #3]
03e0  d28000ea  mov       x10, #0x7
03e4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03e8  d28000cb  mov       x11, #0x6
03ec  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03f0  cb0b0145  sub       x5, x10, x11
03f4  14000006  b         +0x40c
03f8  d28000ea  mov       x10, #0x7
03fc  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0400  d28000cb  mov       x11, #0x6
0404  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0408  cb0b0145  sub       x5, x10, x11
040c  14000002  b         +0x414
0410  d2800005  mov       x5, #0x0
0414  14000002  b         +0x41c
0418  d2800005  mov       x5, #0x0
041c  aa0503e0  mov       x0, x5
0420  f94003f6  ldr       x22, [sp]
0424  f94007f9  ldr       x25, [sp, #0x8]
0428  f9400bfd  ldr       x29, [sp, #0x10]
042c  f9400ffe  ldr       x30, [sp, #0x18]
0430  910383ff  add       sp, sp, #0xe0
0434  d65f03c0  ret
0438  14000001  b         +0x43c
043c  14000001  b         +0x440
0440  d10183ff  sub       sp, sp, #0x60
0444  f90003fd  str       x29, [sp]
0448  f90007fe  str       x30, [sp, #0x8]
044c  1000021d  adr       x29, 0x10000301c
0450  d2800008  mov       x8, #0x0
0454  eb06011f  cmp       x8, x6
0458  540000e2  b.hs      +0x474
045c  8b0800aa  add       x10, x5, x8
0460  8b08004b  add       x11, x2, x8
0464  f86b780b  ldr       x11, [x0, x11, lsl #3]
0468  f82a786b  str       x11, [x3, x10, lsl #3]
046c  91000508  add       x8, x8, #0x1
0470  17fffff9  b         +0x454
0474  aa0603e7  mov       x7, x6
0478  aa0703e0  mov       x0, x7
047c  f94003fd  ldr       x29, [sp]
0480  f94007fe  ldr       x30, [sp, #0x8]
0484  910183ff  add       sp, sp, #0x60
0488  d65f03c0  ret
