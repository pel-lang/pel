bench_floor:
0000  d65f03c0  ret

sequence_append8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001c3c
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
0040  10000afd  adr       x29, 0x100001dac
0044  910183e7  add       x7, sp, #0x60
0048  d28000a8  mov       x8, #0x5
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
00ac  b40006ca  cbz       x10, +0x184
00b0  d280004a  mov       x10, #0x2
00b4  d280000b  mov       x11, #0x0
00b8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00bc  f82a78eb  str       x11, [x7, x10, lsl #3]
00c0  d280006a  mov       x10, #0x3
00c4  d280000b  mov       x11, #0x0
00c8  f82a78eb  str       x11, [x7, x10, lsl #3]
00cc  d280006a  mov       x10, #0x3
00d0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00d4  d280000b  mov       x11, #0x0
00d8  eb0b015f  cmp       x10, x11
00dc  9a9f17ea  cset      x10, eq
00e0  d280004b  mov       x11, #0x2
00e4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00e8  cb02016b  sub       x11, x11, x2
00ec  eb05017f  cmp       x11, x5
00f0  9a9f27eb  cset      x11, lo
00f4  8b0b014a  add       x10, x10, x11
00f8  d280004b  mov       x11, #0x2
00fc  eb0b015f  cmp       x10, x11
0100  540003c1  b.ne      +0x178
0104  d280004a  mov       x10, #0x2
0108  f86a78ea  ldr       x10, [x7, x10, lsl #3]
010c  d280002b  mov       x11, #0x1
0110  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0114  eb0b015f  cmp       x10, x11
0118  54000282  b.hs      +0x168
011c  d280008a  mov       x10, #0x4
0120  d280004b  mov       x11, #0x2
0124  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0128  cb02016b  sub       x11, x11, x2
012c  386b688b  ldrb      w11, [x4, x11]
0130  f82a78eb  str       x11, [x7, x10, lsl #3]
0134  d280004a  mov       x10, #0x2
0138  d280004b  mov       x11, #0x2
013c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0140  d280002c  mov       x12, #0x1
0144  8b0c016b  add       x11, x11, x12
0148  f82a78eb  str       x11, [x7, x10, lsl #3]
014c  d280004a  mov       x10, #0x2
0150  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0154  d100054a  sub       x10, x10, #0x1
0158  d280008b  mov       x11, #0x4
015c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0160  382a680b  strb      w11, [x0, x10]
0164  14000004  b         +0x174
0168  d280006a  mov       x10, #0x3
016c  d280002b  mov       x11, #0x1
0170  f82a78eb  str       x11, [x7, x10, lsl #3]
0174  17ffffd6  b         +0xcc
0178  d280004a  mov       x10, #0x2
017c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0180  14000002  b         +0x188
0184  d2800006  mov       x6, #0x0
0188  aa0603e0  mov       x0, x6
018c  f94003fd  ldr       x29, [sp]
0190  f94007fe  ldr       x30, [sp, #0x8]
0194  910243ff  add       sp, sp, #0x90
0198  d65f03c0  ret

sequence_append64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001a9c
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
0040  10000afd  adr       x29, 0x100001c0c
0044  910183e7  add       x7, sp, #0x60
0048  d28000a8  mov       x8, #0x5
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
00ac  b40006ca  cbz       x10, +0x184
00b0  d280004a  mov       x10, #0x2
00b4  d280000b  mov       x11, #0x0
00b8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00bc  f82a78eb  str       x11, [x7, x10, lsl #3]
00c0  d280006a  mov       x10, #0x3
00c4  d280000b  mov       x11, #0x0
00c8  f82a78eb  str       x11, [x7, x10, lsl #3]
00cc  d280006a  mov       x10, #0x3
00d0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00d4  d280000b  mov       x11, #0x0
00d8  eb0b015f  cmp       x10, x11
00dc  9a9f17ea  cset      x10, eq
00e0  d280004b  mov       x11, #0x2
00e4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00e8  cb02016b  sub       x11, x11, x2
00ec  eb05017f  cmp       x11, x5
00f0  9a9f27eb  cset      x11, lo
00f4  8b0b014a  add       x10, x10, x11
00f8  d280004b  mov       x11, #0x2
00fc  eb0b015f  cmp       x10, x11
0100  540003c1  b.ne      +0x178
0104  d280004a  mov       x10, #0x2
0108  f86a78ea  ldr       x10, [x7, x10, lsl #3]
010c  d280002b  mov       x11, #0x1
0110  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0114  eb0b015f  cmp       x10, x11
0118  54000282  b.hs      +0x168
011c  d280008a  mov       x10, #0x4
0120  d280004b  mov       x11, #0x2
0124  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0128  cb02016b  sub       x11, x11, x2
012c  f86b788b  ldr       x11, [x4, x11, lsl #3]
0130  f82a78eb  str       x11, [x7, x10, lsl #3]
0134  d280004a  mov       x10, #0x2
0138  d280004b  mov       x11, #0x2
013c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0140  d280002c  mov       x12, #0x1
0144  8b0c016b  add       x11, x11, x12
0148  f82a78eb  str       x11, [x7, x10, lsl #3]
014c  d280004a  mov       x10, #0x2
0150  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0154  d100054a  sub       x10, x10, #0x1
0158  d280008b  mov       x11, #0x4
015c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0160  f82a780b  str       x11, [x0, x10, lsl #3]
0164  14000004  b         +0x174
0168  d280006a  mov       x10, #0x3
016c  d280002b  mov       x11, #0x1
0170  f82a78eb  str       x11, [x7, x10, lsl #3]
0174  17ffffd6  b         +0xcc
0178  d280004a  mov       x10, #0x2
017c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0180  14000002  b         +0x188
0184  d2800006  mov       x6, #0x0
0188  aa0603e0  mov       x0, x6
018c  f94003fd  ldr       x29, [sp]
0190  f94007fe  ldr       x30, [sp, #0x8]
0194  910243ff  add       sp, sp, #0x90
0198  d65f03c0  ret

sequence_fill8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001bd  adr       x29, 0x100001f90
0010  d280200b  mov       x11, #0x100
0014  9acb088c  udiv      x12, x4, x11
0018  9b0b7d8c  mul       x12, x12, x11
001c  cb0c0086  sub       x6, x4, x12
0020  aa0603e4  mov       x4, x6
0024  d63f03a0  blr       x29
0028  aa0003e5  mov       x5, x0
002c  aa0503e0  mov       x0, x5
0030  f94003fd  ldr       x29, [sp]
0034  f94007fe  ldr       x30, [sp, #0x8]
0038  910183ff  add       sp, sp, #0x60
003c  d65f03c0  ret
0040  14000001  b         +0x44
0044  14000001  b         +0x48
0048  d10203ff  sub       sp, sp, #0x80
004c  f90003fd  str       x29, [sp]
0050  f90007fe  str       x30, [sp, #0x8]
0054  10000abd  adr       x29, 0x1000020f8
0058  910183e7  add       x7, sp, #0x60
005c  d2800006  mov       x6, #0x0
0060  d2800088  mov       x8, #0x4
0064  d280000a  mov       x10, #0x0
0068  f82a78e2  str       x2, [x7, x10, lsl #3]
006c  d280002a  mov       x10, #0x1
0070  f82a78e3  str       x3, [x7, x10, lsl #3]
0074  d280002a  mov       x10, #0x1
0078  f86a78ea  ldr       x10, [x7, x10, lsl #3]
007c  d280000b  mov       x11, #0x0
0080  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0084  eb0b015f  cmp       x10, x11
0088  9a9f27ea  cset      x10, lo
008c  d280000b  mov       x11, #0x0
0090  eb0b015f  cmp       x10, x11
0094  9a9f17ea  cset      x10, eq
0098  d280002c  mov       x12, #0x1
009c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00a0  eb0c003f  cmp       x1, x12
00a4  9a9f27eb  cset      x11, lo
00a8  d280000c  mov       x12, #0x0
00ac  eb0c017f  cmp       x11, x12
00b0  9a9f17eb  cset      x11, eq
00b4  8b0b014a  add       x10, x10, x11
00b8  d280004b  mov       x11, #0x2
00bc  eb0b015f  cmp       x10, x11
00c0  9a9f17ea  cset      x10, eq
00c4  b400064a  cbz       x10, +0x18c
00c8  d280004a  mov       x10, #0x2
00cc  d280000b  mov       x11, #0x0
00d0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00d4  f82a78eb  str       x11, [x7, x10, lsl #3]
00d8  d280000b  mov       x11, #0x0
00dc  eb0b00df  cmp       x6, x11
00e0  9a9f17ea  cset      x10, eq
00e4  d280004b  mov       x11, #0x2
00e8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00ec  d280002c  mov       x12, #0x1
00f0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00f4  eb0c017f  cmp       x11, x12
00f8  9a9f27eb  cset      x11, lo
00fc  8b0b014a  add       x10, x10, x11
0100  d280004b  mov       x11, #0x2
0104  eb0b015f  cmp       x10, x11
0108  54000321  b.ne      +0x16c
010c  d280004a  mov       x10, #0x2
0110  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0114  d280002b  mov       x11, #0x1
0118  f86b78eb  ldr       x11, [x7, x11, lsl #3]
011c  eb0b015f  cmp       x10, x11
0120  54000202  b.hs      +0x160
0124  d280006a  mov       x10, #0x3
0128  f82a78e4  str       x4, [x7, x10, lsl #3]
012c  d280004a  mov       x10, #0x2
0130  d280004b  mov       x11, #0x2
0134  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0138  d280002c  mov       x12, #0x1
013c  8b0c016b  add       x11, x11, x12
0140  f82a78eb  str       x11, [x7, x10, lsl #3]
0144  d280004a  mov       x10, #0x2
0148  f86a78ea  ldr       x10, [x7, x10, lsl #3]
014c  d100054a  sub       x10, x10, #0x1
0150  d280006b  mov       x11, #0x3
0154  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0158  382a680b  strb      w11, [x0, x10]
015c  14000003  b         +0x168
0160  d2800005  mov       x5, #0x0
0164  d2800026  mov       x6, #0x1
0168  17ffffdc  b         +0xd8
016c  d280000b  mov       x11, #0x0
0170  eb0b00df  cmp       x6, x11
0174  540000a1  b.ne      +0x188
0178  d280004a  mov       x10, #0x2
017c  f86a78e5  ldr       x5, [x7, x10, lsl #3]
0180  d2800026  mov       x6, #0x1
0184  14000001  b         +0x188
0188  14000003  b         +0x194
018c  d2800005  mov       x5, #0x0
0190  d2800026  mov       x6, #0x1
0194  aa0503e0  mov       x0, x5
0198  f94003fd  ldr       x29, [sp]
019c  f94007fe  ldr       x30, [sp, #0x8]
01a0  910203ff  add       sp, sp, #0x80
01a4  d65f03c0  ret

sequence_fill64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001ddc
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10203ff  sub       sp, sp, #0x80
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  10000abd  adr       x29, 0x100001f44
0044  910183e7  add       x7, sp, #0x60
0048  d2800006  mov       x6, #0x0
004c  d2800088  mov       x8, #0x4
0050  d280000a  mov       x10, #0x0
0054  f82a78e2  str       x2, [x7, x10, lsl #3]
0058  d280002a  mov       x10, #0x1
005c  f82a78e3  str       x3, [x7, x10, lsl #3]
0060  d280002a  mov       x10, #0x1
0064  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0068  d280000b  mov       x11, #0x0
006c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0070  eb0b015f  cmp       x10, x11
0074  9a9f27ea  cset      x10, lo
0078  d280000b  mov       x11, #0x0
007c  eb0b015f  cmp       x10, x11
0080  9a9f17ea  cset      x10, eq
0084  d280002c  mov       x12, #0x1
0088  f86c78ec  ldr       x12, [x7, x12, lsl #3]
008c  eb0c003f  cmp       x1, x12
0090  9a9f27eb  cset      x11, lo
0094  d280000c  mov       x12, #0x0
0098  eb0c017f  cmp       x11, x12
009c  9a9f17eb  cset      x11, eq
00a0  8b0b014a  add       x10, x10, x11
00a4  d280004b  mov       x11, #0x2
00a8  eb0b015f  cmp       x10, x11
00ac  9a9f17ea  cset      x10, eq
00b0  b400064a  cbz       x10, +0x178
00b4  d280004a  mov       x10, #0x2
00b8  d280000b  mov       x11, #0x0
00bc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00c0  f82a78eb  str       x11, [x7, x10, lsl #3]
00c4  d280000b  mov       x11, #0x0
00c8  eb0b00df  cmp       x6, x11
00cc  9a9f17ea  cset      x10, eq
00d0  d280004b  mov       x11, #0x2
00d4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00d8  d280002c  mov       x12, #0x1
00dc  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00e0  eb0c017f  cmp       x11, x12
00e4  9a9f27eb  cset      x11, lo
00e8  8b0b014a  add       x10, x10, x11
00ec  d280004b  mov       x11, #0x2
00f0  eb0b015f  cmp       x10, x11
00f4  54000321  b.ne      +0x158
00f8  d280004a  mov       x10, #0x2
00fc  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0100  d280002b  mov       x11, #0x1
0104  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0108  eb0b015f  cmp       x10, x11
010c  54000202  b.hs      +0x14c
0110  d280006a  mov       x10, #0x3
0114  f82a78e4  str       x4, [x7, x10, lsl #3]
0118  d280004a  mov       x10, #0x2
011c  d280004b  mov       x11, #0x2
0120  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0124  d280002c  mov       x12, #0x1
0128  8b0c016b  add       x11, x11, x12
012c  f82a78eb  str       x11, [x7, x10, lsl #3]
0130  d280004a  mov       x10, #0x2
0134  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0138  d100054a  sub       x10, x10, #0x1
013c  d280006b  mov       x11, #0x3
0140  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0144  f82a780b  str       x11, [x0, x10, lsl #3]
0148  14000003  b         +0x154
014c  d2800005  mov       x5, #0x0
0150  d2800026  mov       x6, #0x1
0154  17ffffdc  b         +0xc4
0158  d280000b  mov       x11, #0x0
015c  eb0b00df  cmp       x6, x11
0160  540000a1  b.ne      +0x174
0164  d280004a  mov       x10, #0x2
0168  f86a78e5  ldr       x5, [x7, x10, lsl #3]
016c  d2800026  mov       x6, #0x1
0170  14000001  b         +0x174
0174  14000003  b         +0x180
0178  d2800005  mov       x5, #0x0
017c  d2800026  mov       x6, #0x1
0180  aa0503e0  mov       x0, x5
0184  f94003fd  ldr       x29, [sp]
0188  f94007fe  ldr       x30, [sp, #0x8]
018c  910203ff  add       sp, sp, #0x80
0190  d65f03c0  ret

sequence_replace8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001bd  adr       x29, 0x1000022c0
0010  d280200b  mov       x11, #0x100
0014  9acb08ac  udiv      x12, x5, x11
0018  9b0b7d8c  mul       x12, x12, x11
001c  cb0c00a7  sub       x7, x5, x12
0020  aa0703e5  mov       x5, x7
0024  d63f03a0  blr       x29
0028  aa0003e6  mov       x6, x0
002c  aa0603e0  mov       x0, x6
0030  f94003fd  ldr       x29, [sp]
0034  f94007fe  ldr       x30, [sp, #0x8]
0038  910183ff  add       sp, sp, #0x60
003c  d65f03c0  ret
0040  14000001  b         +0x44
0044  14000001  b         +0x48
0048  d10243ff  sub       sp, sp, #0x90
004c  f90003fd  str       x29, [sp]
0050  f90007fe  str       x30, [sp, #0x8]
0054  100009dd  adr       x29, 0x10000240c
0058  910183e7  add       x7, sp, #0x60
005c  d28000a8  mov       x8, #0x5
0060  d280000a  mov       x10, #0x0
0064  f82a78e2  str       x2, [x7, x10, lsl #3]
0068  d280002a  mov       x10, #0x1
006c  f82a78e3  str       x3, [x7, x10, lsl #3]
0070  d280002a  mov       x10, #0x1
0074  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0078  d280000b  mov       x11, #0x0
007c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0080  eb0b015f  cmp       x10, x11
0084  9a9f27ea  cset      x10, lo
0088  d280000b  mov       x11, #0x0
008c  eb0b015f  cmp       x10, x11
0090  9a9f17ea  cset      x10, eq
0094  d280002c  mov       x12, #0x1
0098  f86c78ec  ldr       x12, [x7, x12, lsl #3]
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
00cc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00d0  f82a78eb  str       x11, [x7, x10, lsl #3]
00d4  d280006a  mov       x10, #0x3
00d8  f82a78e4  str       x4, [x7, x10, lsl #3]
00dc  d280004a  mov       x10, #0x2
00e0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00e4  d280006b  mov       x11, #0x3
00e8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00ec  eb0b015f  cmp       x10, x11
00f0  9a9f27ea  cset      x10, lo
00f4  d280000b  mov       x11, #0x0
00f8  eb0b015f  cmp       x10, x11
00fc  54000361  b.ne      +0x168
0100  d280004a  mov       x10, #0x2
0104  d280006b  mov       x11, #0x3
0108  f86b78eb  ldr       x11, [x7, x11, lsl #3]
010c  f82a78eb  str       x11, [x7, x10, lsl #3]
0110  d280004a  mov       x10, #0x2
0114  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0118  d280002b  mov       x11, #0x1
011c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0120  eb0b015f  cmp       x10, x11
0124  54000202  b.hs      +0x164
0128  d280008a  mov       x10, #0x4
012c  f82a78e5  str       x5, [x7, x10, lsl #3]
0130  d280004a  mov       x10, #0x2
0134  d280004b  mov       x11, #0x2
0138  f86b78eb  ldr       x11, [x7, x11, lsl #3]
013c  d280002c  mov       x12, #0x1
0140  8b0c016b  add       x11, x11, x12
0144  f82a78eb  str       x11, [x7, x10, lsl #3]
0148  d280004a  mov       x10, #0x2
014c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0150  d100054a  sub       x10, x10, #0x1
0154  d280008b  mov       x11, #0x4
0158  f86b78eb  ldr       x11, [x7, x11, lsl #3]
015c  382a680b  strb      w11, [x0, x10]
0160  14000001  b         +0x164
0164  14000001  b         +0x168
0168  d280004a  mov       x10, #0x2
016c  f86a78e6  ldr       x6, [x7, x10, lsl #3]
0170  14000002  b         +0x178
0174  d2800006  mov       x6, #0x0
0178  aa0603e0  mov       x0, x6
017c  f94003fd  ldr       x29, [sp]
0180  f94007fe  ldr       x30, [sp, #0x8]
0184  910243ff  add       sp, sp, #0x90
0188  d65f03c0  ret

sequence_replace64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000212c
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
0040  100009dd  adr       x29, 0x100002278
0044  910183e7  add       x7, sp, #0x60
0048  d28000a8  mov       x8, #0x5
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
00ac  b40005aa  cbz       x10, +0x160
00b0  d280004a  mov       x10, #0x2
00b4  d280000b  mov       x11, #0x0
00b8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00bc  f82a78eb  str       x11, [x7, x10, lsl #3]
00c0  d280006a  mov       x10, #0x3
00c4  f82a78e4  str       x4, [x7, x10, lsl #3]
00c8  d280004a  mov       x10, #0x2
00cc  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00d0  d280006b  mov       x11, #0x3
00d4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00d8  eb0b015f  cmp       x10, x11
00dc  9a9f27ea  cset      x10, lo
00e0  d280000b  mov       x11, #0x0
00e4  eb0b015f  cmp       x10, x11
00e8  54000361  b.ne      +0x154
00ec  d280004a  mov       x10, #0x2
00f0  d280006b  mov       x11, #0x3
00f4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00f8  f82a78eb  str       x11, [x7, x10, lsl #3]
00fc  d280004a  mov       x10, #0x2
0100  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0104  d280002b  mov       x11, #0x1
0108  f86b78eb  ldr       x11, [x7, x11, lsl #3]
010c  eb0b015f  cmp       x10, x11
0110  54000202  b.hs      +0x150
0114  d280008a  mov       x10, #0x4
0118  f82a78e5  str       x5, [x7, x10, lsl #3]
011c  d280004a  mov       x10, #0x2
0120  d280004b  mov       x11, #0x2
0124  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0128  d280002c  mov       x12, #0x1
012c  8b0c016b  add       x11, x11, x12
0130  f82a78eb  str       x11, [x7, x10, lsl #3]
0134  d280004a  mov       x10, #0x2
0138  f86a78ea  ldr       x10, [x7, x10, lsl #3]
013c  d100054a  sub       x10, x10, #0x1
0140  d280008b  mov       x11, #0x4
0144  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0148  f82a780b  str       x11, [x0, x10, lsl #3]
014c  14000001  b         +0x150
0150  14000001  b         +0x154
0154  d280004a  mov       x10, #0x2
0158  f86a78e6  ldr       x6, [x7, x10, lsl #3]
015c  14000002  b         +0x164
0160  d2800006  mov       x6, #0x0
0164  aa0603e0  mov       x0, x6
0168  f94003fd  ldr       x29, [sp]
016c  f94007fe  ldr       x30, [sp, #0x8]
0170  910243ff  add       sp, sp, #0x90
0174  d65f03c0  ret

sequence_strip8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001bd  adr       x29, 0x100002650
0010  d280200b  mov       x11, #0x100
0014  9acb086c  udiv      x12, x3, x11
0018  9b0b7d8c  mul       x12, x12, x11
001c  cb0c0065  sub       x5, x3, x12
0020  aa0503e3  mov       x3, x5
0024  d63f03a0  blr       x29
0028  aa0003e4  mov       x4, x0
002c  aa0403e0  mov       x0, x4
0030  f94003fd  ldr       x29, [sp]
0034  f94007fe  ldr       x30, [sp, #0x8]
0038  910183ff  add       sp, sp, #0x60
003c  d65f03c0  ret
0040  14000001  b         +0x44
0044  14000001  b         +0x48
0048  d10243ff  sub       sp, sp, #0x90
004c  f90003fd  str       x29, [sp]
0050  f90007fe  str       x30, [sp, #0x8]
0054  10000dbd  adr       x29, 0x100002818
0058  910183e6  add       x6, sp, #0x60
005c  d2800005  mov       x5, #0x0
0060  d28000a7  mov       x7, #0x5
0064  d280000a  mov       x10, #0x0
0068  f82a78c2  str       x2, [x6, x10, lsl #3]
006c  d280002a  mov       x10, #0x1
0070  f82a78c2  str       x2, [x6, x10, lsl #3]
0074  d280002a  mov       x10, #0x1
0078  f86a78ca  ldr       x10, [x6, x10, lsl #3]
007c  d280000b  mov       x11, #0x0
0080  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0084  eb0b015f  cmp       x10, x11
0088  9a9f27ea  cset      x10, lo
008c  d280000b  mov       x11, #0x0
0090  eb0b015f  cmp       x10, x11
0094  9a9f17ea  cset      x10, eq
0098  d280002c  mov       x12, #0x1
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
00c4  b400094a  cbz       x10, +0x1ec
00c8  d280004a  mov       x10, #0x2
00cc  d280000b  mov       x11, #0x0
00d0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00d4  f82a78cb  str       x11, [x6, x10, lsl #3]
00d8  d280006a  mov       x10, #0x3
00dc  d280000b  mov       x11, #0x0
00e0  f82a78cb  str       x11, [x6, x10, lsl #3]
00e4  d280000b  mov       x11, #0x0
00e8  eb0b00bf  cmp       x5, x11
00ec  9a9f17ea  cset      x10, eq
00f0  d280006b  mov       x11, #0x3
00f4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f8  d280000c  mov       x12, #0x0
00fc  eb0c017f  cmp       x11, x12
0100  9a9f17eb  cset      x11, eq
0104  d280000c  mov       x12, #0x0
0108  d280004d  mov       x13, #0x2
010c  f86d78cd  ldr       x13, [x6, x13, lsl #3]
0110  eb0d019f  cmp       x12, x13
0114  9a9f27ec  cset      x12, lo
0118  8b0c016b  add       x11, x11, x12
011c  d280004c  mov       x12, #0x2
0120  eb0c017f  cmp       x11, x12
0124  9a9f17eb  cset      x11, eq
0128  8b0b014a  add       x10, x10, x11
012c  d280004b  mov       x11, #0x2
0130  eb0b015f  cmp       x10, x11
0134  9a9f17ea  cset      x10, eq
0138  b40004aa  cbz       x10, +0x1cc
013c  d280004a  mov       x10, #0x2
0140  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0144  d100054a  sub       x10, x10, #0x1
0148  386a680a  ldrb      w10, [x0, x10]
014c  eb03015f  cmp       x10, x3
0150  9a9f17ea  cset      x10, eq
0154  d280000b  mov       x11, #0x0
0158  eb0b015f  cmp       x10, x11
015c  540000a1  b.ne      +0x170
0160  d280006a  mov       x10, #0x3
0164  d280002b  mov       x11, #0x1
0168  f82a78cb  str       x11, [x6, x10, lsl #3]
016c  14000017  b         +0x1c8
0170  d280008a  mov       x10, #0x4
0174  d280004b  mov       x11, #0x2
0178  f86b78cb  ldr       x11, [x6, x11, lsl #3]
017c  d280002c  mov       x12, #0x1
0180  cb0c016b  sub       x11, x11, x12
0184  f82a78cb  str       x11, [x6, x10, lsl #3]
0188  d280004a  mov       x10, #0x2
018c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0190  d280008b  mov       x11, #0x4
0194  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0198  eb0b015f  cmp       x10, x11
019c  9a9f27ea  cset      x10, lo
01a0  d280000b  mov       x11, #0x0
01a4  eb0b015f  cmp       x10, x11
01a8  540000c1  b.ne      +0x1c0
01ac  d280004a  mov       x10, #0x2
01b0  d280008b  mov       x11, #0x4
01b4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01b8  f82a78cb  str       x11, [x6, x10, lsl #3]
01bc  14000003  b         +0x1c8
01c0  d2800004  mov       x4, #0x0
01c4  d2800025  mov       x5, #0x1
01c8  17ffffc7  b         +0xe4
01cc  d280000b  mov       x11, #0x0
01d0  eb0b00bf  cmp       x5, x11
01d4  540000a1  b.ne      +0x1e8
01d8  d280004a  mov       x10, #0x2
01dc  f86a78c4  ldr       x4, [x6, x10, lsl #3]
01e0  d2800025  mov       x5, #0x1
01e4  14000001  b         +0x1e8
01e8  14000003  b         +0x1f4
01ec  d2800004  mov       x4, #0x0
01f0  d2800025  mov       x5, #0x1
01f4  aa0403e0  mov       x0, x4
01f8  f94003fd  ldr       x29, [sp]
01fc  f94007fe  ldr       x30, [sp, #0x8]
0200  910243ff  add       sp, sp, #0x90
0204  d65f03c0  ret

sequence_strip64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000243c
0010  d63f03a0  blr       x29
0014  aa0003e4  mov       x4, x0
0018  aa0403e0  mov       x0, x4
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10243ff  sub       sp, sp, #0x90
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  10000dbd  adr       x29, 0x100002604
0044  910183e6  add       x6, sp, #0x60
0048  d2800005  mov       x5, #0x0
004c  d28000a7  mov       x7, #0x5
0050  d280000a  mov       x10, #0x0
0054  f82a78c2  str       x2, [x6, x10, lsl #3]
0058  d280002a  mov       x10, #0x1
005c  f82a78c2  str       x2, [x6, x10, lsl #3]
0060  d280002a  mov       x10, #0x1
0064  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0068  d280000b  mov       x11, #0x0
006c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0070  eb0b015f  cmp       x10, x11
0074  9a9f27ea  cset      x10, lo
0078  d280000b  mov       x11, #0x0
007c  eb0b015f  cmp       x10, x11
0080  9a9f17ea  cset      x10, eq
0084  d280002c  mov       x12, #0x1
0088  f86c78cc  ldr       x12, [x6, x12, lsl #3]
008c  eb0c003f  cmp       x1, x12
0090  9a9f27eb  cset      x11, lo
0094  d280000c  mov       x12, #0x0
0098  eb0c017f  cmp       x11, x12
009c  9a9f17eb  cset      x11, eq
00a0  8b0b014a  add       x10, x10, x11
00a4  d280004b  mov       x11, #0x2
00a8  eb0b015f  cmp       x10, x11
00ac  9a9f17ea  cset      x10, eq
00b0  b400094a  cbz       x10, +0x1d8
00b4  d280004a  mov       x10, #0x2
00b8  d280000b  mov       x11, #0x0
00bc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00c0  f82a78cb  str       x11, [x6, x10, lsl #3]
00c4  d280006a  mov       x10, #0x3
00c8  d280000b  mov       x11, #0x0
00cc  f82a78cb  str       x11, [x6, x10, lsl #3]
00d0  d280000b  mov       x11, #0x0
00d4  eb0b00bf  cmp       x5, x11
00d8  9a9f17ea  cset      x10, eq
00dc  d280006b  mov       x11, #0x3
00e0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00e4  d280000c  mov       x12, #0x0
00e8  eb0c017f  cmp       x11, x12
00ec  9a9f17eb  cset      x11, eq
00f0  d280000c  mov       x12, #0x0
00f4  d280004d  mov       x13, #0x2
00f8  f86d78cd  ldr       x13, [x6, x13, lsl #3]
00fc  eb0d019f  cmp       x12, x13
0100  9a9f27ec  cset      x12, lo
0104  8b0c016b  add       x11, x11, x12
0108  d280004c  mov       x12, #0x2
010c  eb0c017f  cmp       x11, x12
0110  9a9f17eb  cset      x11, eq
0114  8b0b014a  add       x10, x10, x11
0118  d280004b  mov       x11, #0x2
011c  eb0b015f  cmp       x10, x11
0120  9a9f17ea  cset      x10, eq
0124  b40004aa  cbz       x10, +0x1b8
0128  d280004a  mov       x10, #0x2
012c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0130  d100054a  sub       x10, x10, #0x1
0134  f86a780a  ldr       x10, [x0, x10, lsl #3]
0138  eb03015f  cmp       x10, x3
013c  9a9f17ea  cset      x10, eq
0140  d280000b  mov       x11, #0x0
0144  eb0b015f  cmp       x10, x11
0148  540000a1  b.ne      +0x15c
014c  d280006a  mov       x10, #0x3
0150  d280002b  mov       x11, #0x1
0154  f82a78cb  str       x11, [x6, x10, lsl #3]
0158  14000017  b         +0x1b4
015c  d280008a  mov       x10, #0x4
0160  d280004b  mov       x11, #0x2
0164  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0168  d280002c  mov       x12, #0x1
016c  cb0c016b  sub       x11, x11, x12
0170  f82a78cb  str       x11, [x6, x10, lsl #3]
0174  d280004a  mov       x10, #0x2
0178  f86a78ca  ldr       x10, [x6, x10, lsl #3]
017c  d280008b  mov       x11, #0x4
0180  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0184  eb0b015f  cmp       x10, x11
0188  9a9f27ea  cset      x10, lo
018c  d280000b  mov       x11, #0x0
0190  eb0b015f  cmp       x10, x11
0194  540000c1  b.ne      +0x1ac
0198  d280004a  mov       x10, #0x2
019c  d280008b  mov       x11, #0x4
01a0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01a4  f82a78cb  str       x11, [x6, x10, lsl #3]
01a8  14000003  b         +0x1b4
01ac  d2800004  mov       x4, #0x0
01b0  d2800025  mov       x5, #0x1
01b4  17ffffc7  b         +0xd0
01b8  d280000b  mov       x11, #0x0
01bc  eb0b00bf  cmp       x5, x11
01c0  540000a1  b.ne      +0x1d4
01c4  d280004a  mov       x10, #0x2
01c8  f86a78c4  ldr       x4, [x6, x10, lsl #3]
01cc  d2800025  mov       x5, #0x1
01d0  14000001  b         +0x1d4
01d4  14000003  b         +0x1e0
01d8  d2800004  mov       x4, #0x0
01dc  d2800025  mov       x5, #0x1
01e0  aa0403e0  mov       x0, x4
01e4  f94003fd  ldr       x29, [sp]
01e8  f94007fe  ldr       x30, [sp, #0x8]
01ec  910243ff  add       sp, sp, #0x90
01f0  d65f03c0  ret
