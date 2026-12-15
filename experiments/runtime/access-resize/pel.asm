bench_floor:
0000  d65f03c0  ret

resize_adjust8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001dcc
0010  d63f03a0  blr       x29
0014  aa0003e4  mov       x4, x0
0018  aa0403e0  mov       x0, x4
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d102c3ff  sub       sp, sp, #0xb0
0038  f90003f8  str       x24, [sp]
003c  f90007fd  str       x29, [sp, #0x8]
0040  f9000bfe  str       x30, [sp, #0x10]
0044  1000145d  adr       x29, 0x10000206c
0048  910183e5  add       x5, sp, #0x60
004c  d280000a  mov       x10, #0x0
0050  f82a78a2  str       x2, [x5, x10, lsl #3]
0054  d280002a  mov       x10, #0x1
0058  f82a78a3  str       x3, [x5, x10, lsl #3]
005c  d280004a  mov       x10, #0x2
0060  d280000b  mov       x11, #0x0
0064  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0068  f82a78ab  str       x11, [x5, x10, lsl #3]
006c  d280004b  mov       x11, #0x2
0070  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0074  eb0b003f  cmp       x1, x11
0078  9a9f27ea  cset      x10, lo
007c  d280000b  mov       x11, #0x0
0080  eb0b015f  cmp       x10, x11
0084  9a9f17ea  cset      x10, eq
0088  b400114a  cbz       x10, +0x2b0
008c  d280006a  mov       x10, #0x3
0090  d280002b  mov       x11, #0x1
0094  f82a78ab  str       x11, [x5, x10, lsl #3]
0098  d280004b  mov       x11, #0x2
009c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00a0  cb0b002a  sub       x10, x1, x11
00a4  d280006b  mov       x11, #0x3
00a8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00ac  eb0b015f  cmp       x10, x11
00b0  9a9f27ea  cset      x10, lo
00b4  d280000b  mov       x11, #0x0
00b8  eb0b015f  cmp       x10, x11
00bc  54000f61  b.ne      +0x2a8
00c0  d280008a  mov       x10, #0x4
00c4  d280004b  mov       x11, #0x2
00c8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00cc  d280006c  mov       x12, #0x3
00d0  f86c78ac  ldr       x12, [x5, x12, lsl #3]
00d4  8b0c016b  add       x11, x11, x12
00d8  f82a78ab  str       x11, [x5, x10, lsl #3]
00dc  d28000aa  mov       x10, #0x5
00e0  d280002b  mov       x11, #0x1
00e4  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00e8  f82a78ab  str       x11, [x5, x10, lsl #3]
00ec  d28000ca  mov       x10, #0x6
00f0  d280008b  mov       x11, #0x4
00f4  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00f8  f82a78ab  str       x11, [x5, x10, lsl #3]
00fc  d280004a  mov       x10, #0x2
0100  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0104  d28000ab  mov       x11, #0x5
0108  f86b78ab  ldr       x11, [x5, x11, lsl #3]
010c  eb0b015f  cmp       x10, x11
0110  9a9f27ea  cset      x10, lo
0114  d280000b  mov       x11, #0x0
0118  eb0b015f  cmp       x10, x11
011c  9a9f17ea  cset      x10, eq
0120  d280000b  mov       x11, #0x0
0124  eb0b015f  cmp       x10, x11
0128  9a9f17ea  cset      x10, eq
012c  d280004b  mov       x11, #0x2
0130  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0134  d280008c  mov       x12, #0x4
0138  f86c78ac  ldr       x12, [x5, x12, lsl #3]
013c  eb0c017f  cmp       x11, x12
0140  9a9f17eb  cset      x11, eq
0144  d280000c  mov       x12, #0x0
0148  eb0c017f  cmp       x11, x12
014c  9a9f17eb  cset      x11, eq
0150  8b0b014a  add       x10, x10, x11
0154  d280004b  mov       x11, #0x2
0158  eb0b015f  cmp       x10, x11
015c  9a9f17ea  cset      x10, eq
0160  d280000b  mov       x11, #0x0
0164  eb0b015f  cmp       x10, x11
0168  54000081  b.ne      +0x178
016c  d28000ca  mov       x10, #0x6
0170  d280000b  mov       x11, #0x0
0174  f82a78ab  str       x11, [x5, x10, lsl #3]
0178  d28000ea  mov       x10, #0x7
017c  d28000cb  mov       x11, #0x6
0180  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0184  f82a78ab  str       x11, [x5, x10, lsl #3]
0188  d28000eb  mov       x11, #0x7
018c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0190  cb0b002a  sub       x10, x1, x11
0194  d28000ab  mov       x11, #0x5
0198  f86b78ab  ldr       x11, [x5, x11, lsl #3]
019c  eb0b015f  cmp       x10, x11
01a0  9a9f27ea  cset      x10, lo
01a4  d280000b  mov       x11, #0x0
01a8  eb0b015f  cmp       x10, x11
01ac  54000781  b.ne      +0x29c
01b0  d280010a  mov       x10, #0x8
01b4  d28000eb  mov       x11, #0x7
01b8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01bc  d28000ac  mov       x12, #0x5
01c0  f86c78ac  ldr       x12, [x5, x12, lsl #3]
01c4  8b0c016b  add       x11, x11, x12
01c8  f82a78ab  str       x11, [x5, x10, lsl #3]
01cc  d28000ea  mov       x10, #0x7
01d0  f86a78aa  ldr       x10, [x5, x10, lsl #3]
01d4  d280000b  mov       x11, #0x0
01d8  eb0b015f  cmp       x10, x11
01dc  9a9f17ea  cset      x10, eq
01e0  d280000b  mov       x11, #0x0
01e4  eb0b015f  cmp       x10, x11
01e8  9a9f17ea  cset      x10, eq
01ec  d280000b  mov       x11, #0x0
01f0  d280004c  mov       x12, #0x2
01f4  f86c78ac  ldr       x12, [x5, x12, lsl #3]
01f8  eb0c017f  cmp       x11, x12
01fc  9a9f27eb  cset      x11, lo
0200  8b0b014a  add       x10, x10, x11
0204  d280004b  mov       x11, #0x2
0208  eb0b015f  cmp       x10, x11
020c  9a9f17ea  cset      x10, eq
0210  b40003aa  cbz       x10, +0x284
0214  d280004a  mov       x10, #0x2
0218  f86a78aa  ldr       x10, [x5, x10, lsl #3]
021c  d100014f  sub       x15, x10, #0x0
0220  d2800002  mov       x2, #0x0
0224  d28000eb  mov       x11, #0x7
0228  f86b78ab  ldr       x11, [x5, x11, lsl #3]
022c  8b0b0003  add       x3, x0, x11
0230  d28000ea  mov       x10, #0x7
0234  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0238  d280004b  mov       x11, #0x2
023c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0240  8b0b014a  add       x10, x10, x11
0244  d28000eb  mov       x11, #0x7
0248  f86b78ab  ldr       x11, [x5, x11, lsl #3]
024c  cb0b0146  sub       x6, x10, x11
0250  d280004a  mov       x10, #0x2
0254  f86a78a7  ldr       x7, [x5, x10, lsl #3]
0258  aa0503f8  mov       x24, x5
025c  aa0f03e1  mov       x1, x15
0260  aa0603e4  mov       x4, x6
0264  aa0203e5  mov       x5, x2
0268  aa0703e6  mov       x6, x7
026c  d63f03a0  blr       x29
0270  aa1803e5  mov       x5, x24
0274  aa0003e2  mov       x2, x0
0278  d280012a  mov       x10, #0x9
027c  aa0203eb  mov       x11, x2
0280  f82a78a2  str       x2, [x5, x10, lsl #3]
0284  d280010a  mov       x10, #0x8
0288  f86a78aa  ldr       x10, [x5, x10, lsl #3]
028c  d28000eb  mov       x11, #0x7
0290  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0294  cb0b0144  sub       x4, x10, x11
0298  14000003  b         +0x2a4
029c  d280004a  mov       x10, #0x2
02a0  f86a78a4  ldr       x4, [x5, x10, lsl #3]
02a4  14000002  b         +0x2ac
02a8  d2800004  mov       x4, #0x0
02ac  14000002  b         +0x2b4
02b0  d2800004  mov       x4, #0x0
02b4  aa0403e0  mov       x0, x4
02b8  f94003f8  ldr       x24, [sp]
02bc  f94007fd  ldr       x29, [sp, #0x8]
02c0  f9400bfe  ldr       x30, [sp, #0x10]
02c4  9102c3ff  add       sp, sp, #0xb0
02c8  d65f03c0  ret
02cc  14000001  b         +0x2d0
02d0  14000001  b         +0x2d4
02d4  d2800008  mov       x8, #0x0
02d8  eb06011f  cmp       x8, x6
02dc  540001e2  b.hs      +0x318
02e0  8b0800aa  add       x10, x5, x8
02e4  8b08004b  add       x11, x2, x8
02e8  d280010c  mov       x12, #0x8
02ec  cb0800cd  sub       x13, x6, x8
02f0  eb0c01bf  cmp       x13, x12
02f4  540000a3  b.lo      +0x308
02f8  f86b680b  ldr       x11, [x0, x11]
02fc  f82a686b  str       x11, [x3, x10]
0300  91002108  add       x8, x8, #0x8
0304  17fffff5  b         +0x2d8
0308  386b680b  ldrb      w11, [x0, x11]
030c  382a686b  strb      w11, [x3, x10]
0310  91000508  add       x8, x8, #0x1
0314  17fffff1  b         +0x2d8
0318  aa0603e0  mov       x0, x6
031c  d65f03c0  ret

resize_adjust64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001abc
0010  d63f03a0  blr       x29
0014  aa0003e4  mov       x4, x0
0018  aa0403e0  mov       x0, x4
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d102c3ff  sub       sp, sp, #0xb0
0038  f90003f8  str       x24, [sp]
003c  f90007fd  str       x29, [sp, #0x8]
0040  f9000bfe  str       x30, [sp, #0x10]
0044  1000149d  adr       x29, 0x100001d64
0048  910183e5  add       x5, sp, #0x60
004c  d280000a  mov       x10, #0x0
0050  f82a78a2  str       x2, [x5, x10, lsl #3]
0054  d280002a  mov       x10, #0x1
0058  f82a78a3  str       x3, [x5, x10, lsl #3]
005c  d280004a  mov       x10, #0x2
0060  d280000b  mov       x11, #0x0
0064  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0068  f82a78ab  str       x11, [x5, x10, lsl #3]
006c  d280004b  mov       x11, #0x2
0070  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0074  eb0b003f  cmp       x1, x11
0078  9a9f27ea  cset      x10, lo
007c  d280000b  mov       x11, #0x0
0080  eb0b015f  cmp       x10, x11
0084  9a9f17ea  cset      x10, eq
0088  b400118a  cbz       x10, +0x2b8
008c  d280006a  mov       x10, #0x3
0090  d280002b  mov       x11, #0x1
0094  f82a78ab  str       x11, [x5, x10, lsl #3]
0098  d280004b  mov       x11, #0x2
009c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00a0  cb0b002a  sub       x10, x1, x11
00a4  d280006b  mov       x11, #0x3
00a8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00ac  eb0b015f  cmp       x10, x11
00b0  9a9f27ea  cset      x10, lo
00b4  d280000b  mov       x11, #0x0
00b8  eb0b015f  cmp       x10, x11
00bc  54000fa1  b.ne      +0x2b0
00c0  d280008a  mov       x10, #0x4
00c4  d280004b  mov       x11, #0x2
00c8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00cc  d280006c  mov       x12, #0x3
00d0  f86c78ac  ldr       x12, [x5, x12, lsl #3]
00d4  8b0c016b  add       x11, x11, x12
00d8  f82a78ab  str       x11, [x5, x10, lsl #3]
00dc  d28000aa  mov       x10, #0x5
00e0  d280002b  mov       x11, #0x1
00e4  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00e8  f82a78ab  str       x11, [x5, x10, lsl #3]
00ec  d28000ca  mov       x10, #0x6
00f0  d280008b  mov       x11, #0x4
00f4  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00f8  f82a78ab  str       x11, [x5, x10, lsl #3]
00fc  d280004a  mov       x10, #0x2
0100  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0104  d28000ab  mov       x11, #0x5
0108  f86b78ab  ldr       x11, [x5, x11, lsl #3]
010c  eb0b015f  cmp       x10, x11
0110  9a9f27ea  cset      x10, lo
0114  d280000b  mov       x11, #0x0
0118  eb0b015f  cmp       x10, x11
011c  9a9f17ea  cset      x10, eq
0120  d280000b  mov       x11, #0x0
0124  eb0b015f  cmp       x10, x11
0128  9a9f17ea  cset      x10, eq
012c  d280004b  mov       x11, #0x2
0130  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0134  d280008c  mov       x12, #0x4
0138  f86c78ac  ldr       x12, [x5, x12, lsl #3]
013c  eb0c017f  cmp       x11, x12
0140  9a9f17eb  cset      x11, eq
0144  d280000c  mov       x12, #0x0
0148  eb0c017f  cmp       x11, x12
014c  9a9f17eb  cset      x11, eq
0150  8b0b014a  add       x10, x10, x11
0154  d280004b  mov       x11, #0x2
0158  eb0b015f  cmp       x10, x11
015c  9a9f17ea  cset      x10, eq
0160  d280000b  mov       x11, #0x0
0164  eb0b015f  cmp       x10, x11
0168  54000081  b.ne      +0x178
016c  d28000ca  mov       x10, #0x6
0170  d280000b  mov       x11, #0x0
0174  f82a78ab  str       x11, [x5, x10, lsl #3]
0178  d28000ea  mov       x10, #0x7
017c  d28000cb  mov       x11, #0x6
0180  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0184  f82a78ab  str       x11, [x5, x10, lsl #3]
0188  d28000eb  mov       x11, #0x7
018c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0190  cb0b002a  sub       x10, x1, x11
0194  d28000ab  mov       x11, #0x5
0198  f86b78ab  ldr       x11, [x5, x11, lsl #3]
019c  eb0b015f  cmp       x10, x11
01a0  9a9f27ea  cset      x10, lo
01a4  d280000b  mov       x11, #0x0
01a8  eb0b015f  cmp       x10, x11
01ac  540007c1  b.ne      +0x2a4
01b0  d280010a  mov       x10, #0x8
01b4  d28000eb  mov       x11, #0x7
01b8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01bc  d28000ac  mov       x12, #0x5
01c0  f86c78ac  ldr       x12, [x5, x12, lsl #3]
01c4  8b0c016b  add       x11, x11, x12
01c8  f82a78ab  str       x11, [x5, x10, lsl #3]
01cc  d28000ea  mov       x10, #0x7
01d0  f86a78aa  ldr       x10, [x5, x10, lsl #3]
01d4  d280000b  mov       x11, #0x0
01d8  eb0b015f  cmp       x10, x11
01dc  9a9f17ea  cset      x10, eq
01e0  d280000b  mov       x11, #0x0
01e4  eb0b015f  cmp       x10, x11
01e8  9a9f17ea  cset      x10, eq
01ec  d280000b  mov       x11, #0x0
01f0  d280004c  mov       x12, #0x2
01f4  f86c78ac  ldr       x12, [x5, x12, lsl #3]
01f8  eb0c017f  cmp       x11, x12
01fc  9a9f27eb  cset      x11, lo
0200  8b0b014a  add       x10, x10, x11
0204  d280004b  mov       x11, #0x2
0208  eb0b015f  cmp       x10, x11
020c  9a9f17ea  cset      x10, eq
0210  b40003ea  cbz       x10, +0x28c
0214  d280004a  mov       x10, #0x2
0218  f86a78aa  ldr       x10, [x5, x10, lsl #3]
021c  d100014f  sub       x15, x10, #0x0
0220  d2800002  mov       x2, #0x0
0224  d280010b  mov       x11, #0x8
0228  d28000ec  mov       x12, #0x7
022c  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0230  9b0c7d6b  mul       x11, x11, x12
0234  8b0b0003  add       x3, x0, x11
0238  d28000ea  mov       x10, #0x7
023c  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0240  d280004b  mov       x11, #0x2
0244  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0248  8b0b014a  add       x10, x10, x11
024c  d28000eb  mov       x11, #0x7
0250  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0254  cb0b0146  sub       x6, x10, x11
0258  d280004a  mov       x10, #0x2
025c  f86a78a7  ldr       x7, [x5, x10, lsl #3]
0260  aa0503f8  mov       x24, x5
0264  aa0f03e1  mov       x1, x15
0268  aa0603e4  mov       x4, x6
026c  aa0203e5  mov       x5, x2
0270  aa0703e6  mov       x6, x7
0274  d63f03a0  blr       x29
0278  aa1803e5  mov       x5, x24
027c  aa0003e2  mov       x2, x0
0280  d280012a  mov       x10, #0x9
0284  aa0203eb  mov       x11, x2
0288  f82a78a2  str       x2, [x5, x10, lsl #3]
028c  d280010a  mov       x10, #0x8
0290  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0294  d28000eb  mov       x11, #0x7
0298  f86b78ab  ldr       x11, [x5, x11, lsl #3]
029c  cb0b0144  sub       x4, x10, x11
02a0  14000003  b         +0x2ac
02a4  d280004a  mov       x10, #0x2
02a8  f86a78a4  ldr       x4, [x5, x10, lsl #3]
02ac  14000002  b         +0x2b4
02b0  d2800004  mov       x4, #0x0
02b4  14000002  b         +0x2bc
02b8  d2800004  mov       x4, #0x0
02bc  aa0403e0  mov       x0, x4
02c0  f94003f8  ldr       x24, [sp]
02c4  f94007fd  ldr       x29, [sp, #0x8]
02c8  f9400bfe  ldr       x30, [sp, #0x10]
02cc  9102c3ff  add       sp, sp, #0xb0
02d0  d65f03c0  ret
02d4  14000001  b         +0x2d8
02d8  14000001  b         +0x2dc
02dc  d2800008  mov       x8, #0x0
02e0  14000006  b         +0x2f8
02e4  8b0800aa  add       x10, x5, x8
02e8  8b08004b  add       x11, x2, x8
02ec  f86b780b  ldr       x11, [x0, x11, lsl #3]
02f0  f82a786b  str       x11, [x3, x10, lsl #3]
02f4  91000508  add       x8, x8, #0x1
02f8  eb06011f  cmp       x8, x6
02fc  54ffff43  b.lo      +0x2e4
0300  aa0603e0  mov       x0, x6
0304  d65f03c0  ret

resize_tail8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000035fc
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d2800005  mov       x5, #0x0
0038  d2800006  mov       x6, #0x0
003c  eb02003f  cmp       x1, x2
0040  9a9f27ea  cset      x10, lo
0044  d280000b  mov       x11, #0x0
0048  eb0b015f  cmp       x10, x11
004c  9a9f17ea  cset      x10, eq
0050  b400034a  cbz       x10, +0xb8
0054  cb02002a  sub       x10, x1, x2
0058  eb03015f  cmp       x10, x3
005c  9a9f27ea  cset      x10, lo
0060  d280000b  mov       x11, #0x0
0064  eb0b015f  cmp       x10, x11
0068  9a9f17ea  cset      x10, eq
006c  b400020a  cbz       x10, +0xac
0070  cb02002a  sub       x10, x1, x2
0074  eb04015f  cmp       x10, x4
0078  9a9f27ea  cset      x10, lo
007c  d280000b  mov       x11, #0x0
0080  eb0b015f  cmp       x10, x11
0084  9a9f17ea  cset      x10, eq
0088  b40000aa  cbz       x10, +0x9c
008c  8b04004a  add       x10, x2, x4
0090  cb020145  sub       x5, x10, x2
0094  d2800026  mov       x6, #0x1
0098  14000004  b         +0xa8
009c  8b03004a  add       x10, x2, x3
00a0  cb020145  sub       x5, x10, x2
00a4  d2800026  mov       x6, #0x1
00a8  14000003  b         +0xb4
00ac  d2800005  mov       x5, #0x0
00b0  d2800026  mov       x6, #0x1
00b4  14000003  b         +0xc0
00b8  d2800005  mov       x5, #0x0
00bc  d2800026  mov       x6, #0x1
00c0  aa0503e0  mov       x0, x5
00c4  d65f03c0  ret

resize_tail64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000352c
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d2800005  mov       x5, #0x0
0038  d2800006  mov       x6, #0x0
003c  eb02003f  cmp       x1, x2
0040  9a9f27ea  cset      x10, lo
0044  d280000b  mov       x11, #0x0
0048  eb0b015f  cmp       x10, x11
004c  9a9f17ea  cset      x10, eq
0050  b400034a  cbz       x10, +0xb8
0054  cb02002a  sub       x10, x1, x2
0058  eb03015f  cmp       x10, x3
005c  9a9f27ea  cset      x10, lo
0060  d280000b  mov       x11, #0x0
0064  eb0b015f  cmp       x10, x11
0068  9a9f17ea  cset      x10, eq
006c  b400020a  cbz       x10, +0xac
0070  cb02002a  sub       x10, x1, x2
0074  eb04015f  cmp       x10, x4
0078  9a9f27ea  cset      x10, lo
007c  d280000b  mov       x11, #0x0
0080  eb0b015f  cmp       x10, x11
0084  9a9f17ea  cset      x10, eq
0088  b40000aa  cbz       x10, +0x9c
008c  8b04004a  add       x10, x2, x4
0090  cb020145  sub       x5, x10, x2
0094  d2800026  mov       x6, #0x1
0098  14000004  b         +0xa8
009c  8b03004a  add       x10, x2, x3
00a0  cb020145  sub       x5, x10, x2
00a4  d2800026  mov       x6, #0x1
00a8  14000003  b         +0xb4
00ac  d2800005  mov       x5, #0x0
00b0  d2800026  mov       x6, #0x1
00b4  14000003  b         +0xc0
00b8  d2800005  mov       x5, #0x0
00bc  d2800026  mov       x6, #0x1
00c0  aa0503e0  mov       x0, x5
00c4  d65f03c0  ret

resize_relocate8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000313c
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10343ff  sub       sp, sp, #0xd0
0038  f90003f7  str       x23, [sp]
003c  f90007f9  str       x25, [sp, #0x8]
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  10001a5d  adr       x29, 0x1000034a0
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
0078  d280006b  mov       x11, #0x3
007c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0080  eb0b003f  cmp       x1, x11
0084  9a9f27ea  cset      x10, lo
0088  d280000b  mov       x11, #0x0
008c  eb0b015f  cmp       x10, x11
0090  9a9f17ea  cset      x10, eq
0094  b40016ea  cbz       x10, +0x370
0098  d280008a  mov       x10, #0x4
009c  d280002b  mov       x11, #0x1
00a0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00a4  f82a78cb  str       x11, [x6, x10, lsl #3]
00a8  d280006b  mov       x11, #0x3
00ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00b0  cb0b002a  sub       x10, x1, x11
00b4  d280008b  mov       x11, #0x4
00b8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00bc  eb0b015f  cmp       x10, x11
00c0  9a9f27ea  cset      x10, lo
00c4  d280000b  mov       x11, #0x0
00c8  eb0b015f  cmp       x10, x11
00cc  540014e1  b.ne      +0x368
00d0  d28000aa  mov       x10, #0x5
00d4  d280006b  mov       x11, #0x3
00d8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00dc  d280008c  mov       x12, #0x4
00e0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00e4  8b0c016b  add       x11, x11, x12
00e8  f82a78cb  str       x11, [x6, x10, lsl #3]
00ec  d28000ca  mov       x10, #0x6
00f0  d280004b  mov       x11, #0x2
00f4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f8  f82a78cb  str       x11, [x6, x10, lsl #3]
00fc  d28000ea  mov       x10, #0x7
0100  d28000ab  mov       x11, #0x5
0104  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0108  f82a78cb  str       x11, [x6, x10, lsl #3]
010c  d280006a  mov       x10, #0x3
0110  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0114  d28000cb  mov       x11, #0x6
0118  f86b78cb  ldr       x11, [x6, x11, lsl #3]
011c  eb0b015f  cmp       x10, x11
0120  9a9f27ea  cset      x10, lo
0124  d280000b  mov       x11, #0x0
0128  eb0b015f  cmp       x10, x11
012c  9a9f17ea  cset      x10, eq
0130  d280000b  mov       x11, #0x0
0134  eb0b015f  cmp       x10, x11
0138  9a9f17ea  cset      x10, eq
013c  d280006b  mov       x11, #0x3
0140  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0144  d28000ac  mov       x12, #0x5
0148  f86c78cc  ldr       x12, [x6, x12, lsl #3]
014c  eb0c017f  cmp       x11, x12
0150  9a9f17eb  cset      x11, eq
0154  d280000c  mov       x12, #0x0
0158  eb0c017f  cmp       x11, x12
015c  9a9f17eb  cset      x11, eq
0160  8b0b014a  add       x10, x10, x11
0164  d280004b  mov       x11, #0x2
0168  eb0b015f  cmp       x10, x11
016c  9a9f17ea  cset      x10, eq
0170  d280000b  mov       x11, #0x0
0174  eb0b015f  cmp       x10, x11
0178  54000081  b.ne      +0x188
017c  d28000ea  mov       x10, #0x7
0180  d280000b  mov       x11, #0x0
0184  f82a78cb  str       x11, [x6, x10, lsl #3]
0188  d280010a  mov       x10, #0x8
018c  d28000eb  mov       x11, #0x7
0190  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0194  f82a78cb  str       x11, [x6, x10, lsl #3]
0198  d280012a  mov       x10, #0x9
019c  d280010b  mov       x11, #0x8
01a0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01a4  f82a78cb  str       x11, [x6, x10, lsl #3]
01a8  d280006b  mov       x11, #0x3
01ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01b0  cb0b002a  sub       x10, x1, x11
01b4  d28000cb  mov       x11, #0x6
01b8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01bc  eb0b015f  cmp       x10, x11
01c0  9a9f27ea  cset      x10, lo
01c4  d280000b  mov       x11, #0x0
01c8  eb0b015f  cmp       x10, x11
01cc  540000a1  b.ne      +0x1e0
01d0  d280012a  mov       x10, #0x9
01d4  d280006b  mov       x11, #0x3
01d8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01dc  f82a78cb  str       x11, [x6, x10, lsl #3]
01e0  d280014a  mov       x10, #0xa
01e4  d280012b  mov       x11, #0x9
01e8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01ec  f82a78cb  str       x11, [x6, x10, lsl #3]
01f0  d280014b  mov       x11, #0xa
01f4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01f8  cb0b002a  sub       x10, x1, x11
01fc  d28000cb  mov       x11, #0x6
0200  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0204  eb0b015f  cmp       x10, x11
0208  9a9f27ea  cset      x10, lo
020c  d280000b  mov       x11, #0x0
0210  eb0b015f  cmp       x10, x11
0214  540009e1  b.ne      +0x350
0218  d280016a  mov       x10, #0xb
021c  d280014b  mov       x11, #0xa
0220  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0224  d28000cc  mov       x12, #0x6
0228  f86c78cc  ldr       x12, [x6, x12, lsl #3]
022c  8b0c016b  add       x11, x11, x12
0230  f82a78cb  str       x11, [x6, x10, lsl #3]
0234  d280014a  mov       x10, #0xa
0238  f86a78ca  ldr       x10, [x6, x10, lsl #3]
023c  d280006b  mov       x11, #0x3
0240  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0244  eb0b015f  cmp       x10, x11
0248  9a9f17ea  cset      x10, eq
024c  d280000b  mov       x11, #0x0
0250  eb0b015f  cmp       x10, x11
0254  9a9f17ea  cset      x10, eq
0258  d280000b  mov       x11, #0x0
025c  d28000ac  mov       x12, #0x5
0260  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0264  d280006d  mov       x13, #0x3
0268  f86d78cd  ldr       x13, [x6, x13, lsl #3]
026c  cb0d018c  sub       x12, x12, x13
0270  eb0c017f  cmp       x11, x12
0274  9a9f27eb  cset      x11, lo
0278  8b0b014a  add       x10, x10, x11
027c  d280004b  mov       x11, #0x2
0280  eb0b015f  cmp       x10, x11
0284  9a9f17ea  cset      x10, eq
0288  b400058a  cbz       x10, +0x338
028c  d280006b  mov       x11, #0x3
0290  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0294  8b0b0002  add       x2, x0, x11
0298  d28000aa  mov       x10, #0x5
029c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02a0  d280006b  mov       x11, #0x3
02a4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02a8  cb0b0143  sub       x3, x10, x11
02ac  d2800004  mov       x4, #0x0
02b0  d280014b  mov       x11, #0xa
02b4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02b8  8b0b0007  add       x7, x0, x11
02bc  d280014a  mov       x10, #0xa
02c0  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02c4  d28000ab  mov       x11, #0x5
02c8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02cc  d280006c  mov       x12, #0x3
02d0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02d4  cb0c016b  sub       x11, x11, x12
02d8  8b0b014a  add       x10, x10, x11
02dc  d280014b  mov       x11, #0xa
02e0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02e4  cb0b0148  sub       x8, x10, x11
02e8  d28000aa  mov       x10, #0x5
02ec  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02f0  d280006b  mov       x11, #0x3
02f4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02f8  cb0b0149  sub       x9, x10, x11
02fc  aa0403f7  mov       x23, x4
0300  aa0603f9  mov       x25, x6
0304  aa0203e0  mov       x0, x2
0308  aa0303e1  mov       x1, x3
030c  aa0403e2  mov       x2, x4
0310  aa0703e3  mov       x3, x7
0314  aa0803e4  mov       x4, x8
0318  aa1703e5  mov       x5, x23
031c  aa0903e6  mov       x6, x9
0320  d63f03a0  blr       x29
0324  aa1903e6  mov       x6, x25
0328  aa0003e2  mov       x2, x0
032c  d280018a  mov       x10, #0xc
0330  aa0203eb  mov       x11, x2
0334  f82a78c2  str       x2, [x6, x10, lsl #3]
0338  d280016a  mov       x10, #0xb
033c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0340  d280014b  mov       x11, #0xa
0344  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0348  cb0b0145  sub       x5, x10, x11
034c  14000006  b         +0x364
0350  d28000aa  mov       x10, #0x5
0354  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0358  d280006b  mov       x11, #0x3
035c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0360  cb0b0145  sub       x5, x10, x11
0364  14000002  b         +0x36c
0368  d2800005  mov       x5, #0x0
036c  14000002  b         +0x374
0370  d2800005  mov       x5, #0x0
0374  aa0503e0  mov       x0, x5
0378  f94003f7  ldr       x23, [sp]
037c  f94007f9  ldr       x25, [sp, #0x8]
0380  f9400bfd  ldr       x29, [sp, #0x10]
0384  f9400ffe  ldr       x30, [sp, #0x18]
0388  910343ff  add       sp, sp, #0xd0
038c  d65f03c0  ret
0390  14000001  b         +0x394
0394  14000001  b         +0x398
0398  d2800008  mov       x8, #0x0
039c  eb06011f  cmp       x8, x6
03a0  540001e2  b.hs      +0x3dc
03a4  8b0800aa  add       x10, x5, x8
03a8  8b08004b  add       x11, x2, x8
03ac  d280010c  mov       x12, #0x8
03b0  cb0800cd  sub       x13, x6, x8
03b4  eb0c01bf  cmp       x13, x12
03b8  540000a3  b.lo      +0x3cc
03bc  f86b680b  ldr       x11, [x0, x11]
03c0  f82a686b  str       x11, [x3, x10]
03c4  91002108  add       x8, x8, #0x8
03c8  17fffff5  b         +0x39c
03cc  386b680b  ldrb      w11, [x0, x11]
03d0  382a686b  strb      w11, [x3, x10]
03d4  91000508  add       x8, x8, #0x1
03d8  17fffff1  b         +0x39c
03dc  aa0603e0  mov       x0, x6
03e0  d65f03c0  ret

resize_relocate64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100002d5c
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10343ff  sub       sp, sp, #0xd0
0038  f90003f7  str       x23, [sp]
003c  f90007f9  str       x25, [sp, #0x8]
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  10001add  adr       x29, 0x1000030d0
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
0078  d280006b  mov       x11, #0x3
007c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0080  eb0b003f  cmp       x1, x11
0084  9a9f27ea  cset      x10, lo
0088  d280000b  mov       x11, #0x0
008c  eb0b015f  cmp       x10, x11
0090  9a9f17ea  cset      x10, eq
0094  b400176a  cbz       x10, +0x380
0098  d280008a  mov       x10, #0x4
009c  d280002b  mov       x11, #0x1
00a0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00a4  f82a78cb  str       x11, [x6, x10, lsl #3]
00a8  d280006b  mov       x11, #0x3
00ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00b0  cb0b002a  sub       x10, x1, x11
00b4  d280008b  mov       x11, #0x4
00b8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00bc  eb0b015f  cmp       x10, x11
00c0  9a9f27ea  cset      x10, lo
00c4  d280000b  mov       x11, #0x0
00c8  eb0b015f  cmp       x10, x11
00cc  54001561  b.ne      +0x378
00d0  d28000aa  mov       x10, #0x5
00d4  d280006b  mov       x11, #0x3
00d8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00dc  d280008c  mov       x12, #0x4
00e0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00e4  8b0c016b  add       x11, x11, x12
00e8  f82a78cb  str       x11, [x6, x10, lsl #3]
00ec  d28000ca  mov       x10, #0x6
00f0  d280004b  mov       x11, #0x2
00f4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f8  f82a78cb  str       x11, [x6, x10, lsl #3]
00fc  d28000ea  mov       x10, #0x7
0100  d28000ab  mov       x11, #0x5
0104  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0108  f82a78cb  str       x11, [x6, x10, lsl #3]
010c  d280006a  mov       x10, #0x3
0110  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0114  d28000cb  mov       x11, #0x6
0118  f86b78cb  ldr       x11, [x6, x11, lsl #3]
011c  eb0b015f  cmp       x10, x11
0120  9a9f27ea  cset      x10, lo
0124  d280000b  mov       x11, #0x0
0128  eb0b015f  cmp       x10, x11
012c  9a9f17ea  cset      x10, eq
0130  d280000b  mov       x11, #0x0
0134  eb0b015f  cmp       x10, x11
0138  9a9f17ea  cset      x10, eq
013c  d280006b  mov       x11, #0x3
0140  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0144  d28000ac  mov       x12, #0x5
0148  f86c78cc  ldr       x12, [x6, x12, lsl #3]
014c  eb0c017f  cmp       x11, x12
0150  9a9f17eb  cset      x11, eq
0154  d280000c  mov       x12, #0x0
0158  eb0c017f  cmp       x11, x12
015c  9a9f17eb  cset      x11, eq
0160  8b0b014a  add       x10, x10, x11
0164  d280004b  mov       x11, #0x2
0168  eb0b015f  cmp       x10, x11
016c  9a9f17ea  cset      x10, eq
0170  d280000b  mov       x11, #0x0
0174  eb0b015f  cmp       x10, x11
0178  54000081  b.ne      +0x188
017c  d28000ea  mov       x10, #0x7
0180  d280000b  mov       x11, #0x0
0184  f82a78cb  str       x11, [x6, x10, lsl #3]
0188  d280010a  mov       x10, #0x8
018c  d28000eb  mov       x11, #0x7
0190  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0194  f82a78cb  str       x11, [x6, x10, lsl #3]
0198  d280012a  mov       x10, #0x9
019c  d280010b  mov       x11, #0x8
01a0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01a4  f82a78cb  str       x11, [x6, x10, lsl #3]
01a8  d280006b  mov       x11, #0x3
01ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01b0  cb0b002a  sub       x10, x1, x11
01b4  d28000cb  mov       x11, #0x6
01b8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01bc  eb0b015f  cmp       x10, x11
01c0  9a9f27ea  cset      x10, lo
01c4  d280000b  mov       x11, #0x0
01c8  eb0b015f  cmp       x10, x11
01cc  540000a1  b.ne      +0x1e0
01d0  d280012a  mov       x10, #0x9
01d4  d280006b  mov       x11, #0x3
01d8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01dc  f82a78cb  str       x11, [x6, x10, lsl #3]
01e0  d280014a  mov       x10, #0xa
01e4  d280012b  mov       x11, #0x9
01e8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01ec  f82a78cb  str       x11, [x6, x10, lsl #3]
01f0  d280014b  mov       x11, #0xa
01f4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01f8  cb0b002a  sub       x10, x1, x11
01fc  d28000cb  mov       x11, #0x6
0200  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0204  eb0b015f  cmp       x10, x11
0208  9a9f27ea  cset      x10, lo
020c  d280000b  mov       x11, #0x0
0210  eb0b015f  cmp       x10, x11
0214  54000a61  b.ne      +0x360
0218  d280016a  mov       x10, #0xb
021c  d280014b  mov       x11, #0xa
0220  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0224  d28000cc  mov       x12, #0x6
0228  f86c78cc  ldr       x12, [x6, x12, lsl #3]
022c  8b0c016b  add       x11, x11, x12
0230  f82a78cb  str       x11, [x6, x10, lsl #3]
0234  d280014a  mov       x10, #0xa
0238  f86a78ca  ldr       x10, [x6, x10, lsl #3]
023c  d280006b  mov       x11, #0x3
0240  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0244  eb0b015f  cmp       x10, x11
0248  9a9f17ea  cset      x10, eq
024c  d280000b  mov       x11, #0x0
0250  eb0b015f  cmp       x10, x11
0254  9a9f17ea  cset      x10, eq
0258  d280000b  mov       x11, #0x0
025c  d28000ac  mov       x12, #0x5
0260  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0264  d280006d  mov       x13, #0x3
0268  f86d78cd  ldr       x13, [x6, x13, lsl #3]
026c  cb0d018c  sub       x12, x12, x13
0270  eb0c017f  cmp       x11, x12
0274  9a9f27eb  cset      x11, lo
0278  8b0b014a  add       x10, x10, x11
027c  d280004b  mov       x11, #0x2
0280  eb0b015f  cmp       x10, x11
0284  9a9f17ea  cset      x10, eq
0288  b400060a  cbz       x10, +0x348
028c  d280010b  mov       x11, #0x8
0290  d280006c  mov       x12, #0x3
0294  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0298  9b0c7d6b  mul       x11, x11, x12
029c  8b0b0002  add       x2, x0, x11
02a0  d28000aa  mov       x10, #0x5
02a4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02a8  d280006b  mov       x11, #0x3
02ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02b0  cb0b0143  sub       x3, x10, x11
02b4  d2800004  mov       x4, #0x0
02b8  d280010b  mov       x11, #0x8
02bc  d280014c  mov       x12, #0xa
02c0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02c4  9b0c7d6b  mul       x11, x11, x12
02c8  8b0b0007  add       x7, x0, x11
02cc  d280014a  mov       x10, #0xa
02d0  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02d4  d28000ab  mov       x11, #0x5
02d8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02dc  d280006c  mov       x12, #0x3
02e0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02e4  cb0c016b  sub       x11, x11, x12
02e8  8b0b014a  add       x10, x10, x11
02ec  d280014b  mov       x11, #0xa
02f0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02f4  cb0b0148  sub       x8, x10, x11
02f8  d28000aa  mov       x10, #0x5
02fc  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0300  d280006b  mov       x11, #0x3
0304  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0308  cb0b0149  sub       x9, x10, x11
030c  aa0403f7  mov       x23, x4
0310  aa0603f9  mov       x25, x6
0314  aa0203e0  mov       x0, x2
0318  aa0303e1  mov       x1, x3
031c  aa0403e2  mov       x2, x4
0320  aa0703e3  mov       x3, x7
0324  aa0803e4  mov       x4, x8
0328  aa1703e5  mov       x5, x23
032c  aa0903e6  mov       x6, x9
0330  d63f03a0  blr       x29
0334  aa1903e6  mov       x6, x25
0338  aa0003e2  mov       x2, x0
033c  d280018a  mov       x10, #0xc
0340  aa0203eb  mov       x11, x2
0344  f82a78c2  str       x2, [x6, x10, lsl #3]
0348  d280016a  mov       x10, #0xb
034c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0350  d280014b  mov       x11, #0xa
0354  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0358  cb0b0145  sub       x5, x10, x11
035c  14000006  b         +0x374
0360  d28000aa  mov       x10, #0x5
0364  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0368  d280006b  mov       x11, #0x3
036c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0370  cb0b0145  sub       x5, x10, x11
0374  14000002  b         +0x37c
0378  d2800005  mov       x5, #0x0
037c  14000002  b         +0x384
0380  d2800005  mov       x5, #0x0
0384  aa0503e0  mov       x0, x5
0388  f94003f7  ldr       x23, [sp]
038c  f94007f9  ldr       x25, [sp, #0x8]
0390  f9400bfd  ldr       x29, [sp, #0x10]
0394  f9400ffe  ldr       x30, [sp, #0x18]
0398  910343ff  add       sp, sp, #0xd0
039c  d65f03c0  ret
03a0  14000001  b         +0x3a4
03a4  14000001  b         +0x3a8
03a8  d2800008  mov       x8, #0x0
03ac  14000006  b         +0x3c4
03b0  8b0800aa  add       x10, x5, x8
03b4  8b08004b  add       x11, x2, x8
03b8  f86b780b  ldr       x11, [x0, x11, lsl #3]
03bc  f82a786b  str       x11, [x3, x10, lsl #3]
03c0  91000508  add       x8, x8, #0x1
03c4  eb06011f  cmp       x8, x6
03c8  54ffff43  b.lo      +0x3b0
03cc  aa0603e0  mov       x0, x6
03d0  d65f03c0  ret

resize_append8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001bd  adr       x29, 0x100002440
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
0048  d102c3ff  sub       sp, sp, #0xb0
004c  f90003f3  str       x19, [sp]
0050  f90007f8  str       x24, [sp, #0x8]
0054  f9000bfd  str       x29, [sp, #0x10]
0058  f9000ffe  str       x30, [sp, #0x18]
005c  100015fd  adr       x29, 0x100002718
0060  910183e5  add       x5, sp, #0x60
0064  d280000a  mov       x10, #0x0
0068  f82a78a2  str       x2, [x5, x10, lsl #3]
006c  d280002a  mov       x10, #0x1
0070  f82a78a3  str       x3, [x5, x10, lsl #3]
0074  d280004a  mov       x10, #0x2
0078  d280000b  mov       x11, #0x0
007c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0080  f82a78ab  str       x11, [x5, x10, lsl #3]
0084  d280004b  mov       x11, #0x2
0088  f86b78ab  ldr       x11, [x5, x11, lsl #3]
008c  eb0b003f  cmp       x1, x11
0090  9a9f27ea  cset      x10, lo
0094  d280000b  mov       x11, #0x0
0098  eb0b015f  cmp       x10, x11
009c  9a9f17ea  cset      x10, eq
00a0  b40012ca  cbz       x10, +0x2f8
00a4  d280006a  mov       x10, #0x3
00a8  d280002b  mov       x11, #0x1
00ac  f82a78ab  str       x11, [x5, x10, lsl #3]
00b0  d280004b  mov       x11, #0x2
00b4  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00b8  cb0b002a  sub       x10, x1, x11
00bc  d280006b  mov       x11, #0x3
00c0  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00c4  eb0b015f  cmp       x10, x11
00c8  9a9f27ea  cset      x10, lo
00cc  d280000b  mov       x11, #0x0
00d0  eb0b015f  cmp       x10, x11
00d4  540010e1  b.ne      +0x2f0
00d8  d280008a  mov       x10, #0x4
00dc  d280004b  mov       x11, #0x2
00e0  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00e4  d280006c  mov       x12, #0x3
00e8  f86c78ac  ldr       x12, [x5, x12, lsl #3]
00ec  8b0c016b  add       x11, x11, x12
00f0  f82a78ab  str       x11, [x5, x10, lsl #3]
00f4  d28000aa  mov       x10, #0x5
00f8  d280000b  mov       x11, #0x0
00fc  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0100  9100056b  add       x11, x11, #0x1
0104  f82a78ab  str       x11, [x5, x10, lsl #3]
0108  d28000ca  mov       x10, #0x6
010c  d280008b  mov       x11, #0x4
0110  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0114  f82a78ab  str       x11, [x5, x10, lsl #3]
0118  d280004a  mov       x10, #0x2
011c  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0120  d28000ab  mov       x11, #0x5
0124  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0128  eb0b015f  cmp       x10, x11
012c  9a9f27ea  cset      x10, lo
0130  d280000b  mov       x11, #0x0
0134  eb0b015f  cmp       x10, x11
0138  9a9f17ea  cset      x10, eq
013c  d280000b  mov       x11, #0x0
0140  eb0b015f  cmp       x10, x11
0144  9a9f17ea  cset      x10, eq
0148  d280004b  mov       x11, #0x2
014c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0150  d280008c  mov       x12, #0x4
0154  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0158  eb0c017f  cmp       x11, x12
015c  9a9f17eb  cset      x11, eq
0160  d280000c  mov       x12, #0x0
0164  eb0c017f  cmp       x11, x12
0168  9a9f17eb  cset      x11, eq
016c  8b0b014a  add       x10, x10, x11
0170  d280004b  mov       x11, #0x2
0174  eb0b015f  cmp       x10, x11
0178  9a9f17ea  cset      x10, eq
017c  d280000b  mov       x11, #0x0
0180  eb0b015f  cmp       x10, x11
0184  54000081  b.ne      +0x194
0188  d28000ca  mov       x10, #0x6
018c  d280000b  mov       x11, #0x0
0190  f82a78ab  str       x11, [x5, x10, lsl #3]
0194  d28000ea  mov       x10, #0x7
0198  d28000cb  mov       x11, #0x6
019c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01a0  f82a78ab  str       x11, [x5, x10, lsl #3]
01a4  d28000eb  mov       x11, #0x7
01a8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01ac  cb0b002a  sub       x10, x1, x11
01b0  d28000ab  mov       x11, #0x5
01b4  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01b8  eb0b015f  cmp       x10, x11
01bc  9a9f27ea  cset      x10, lo
01c0  d280000b  mov       x11, #0x0
01c4  eb0b015f  cmp       x10, x11
01c8  540008e1  b.ne      +0x2e4
01cc  d280010a  mov       x10, #0x8
01d0  d28000eb  mov       x11, #0x7
01d4  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01d8  d28000ac  mov       x12, #0x5
01dc  f86c78ac  ldr       x12, [x5, x12, lsl #3]
01e0  8b0c016b  add       x11, x11, x12
01e4  f82a78ab  str       x11, [x5, x10, lsl #3]
01e8  d28000ea  mov       x10, #0x7
01ec  f86a78aa  ldr       x10, [x5, x10, lsl #3]
01f0  d280000b  mov       x11, #0x0
01f4  eb0b015f  cmp       x10, x11
01f8  9a9f17ea  cset      x10, eq
01fc  d280000b  mov       x11, #0x0
0200  eb0b015f  cmp       x10, x11
0204  9a9f17ea  cset      x10, eq
0208  d280000b  mov       x11, #0x0
020c  d280004c  mov       x12, #0x2
0210  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0214  eb0c017f  cmp       x11, x12
0218  9a9f27eb  cset      x11, lo
021c  8b0b014a  add       x10, x10, x11
0220  d280004b  mov       x11, #0x2
0224  eb0b015f  cmp       x10, x11
0228  9a9f17ea  cset      x10, eq
022c  b400040a  cbz       x10, +0x2ac
0230  d280004a  mov       x10, #0x2
0234  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0238  d100014f  sub       x15, x10, #0x0
023c  d2800002  mov       x2, #0x0
0240  d28000eb  mov       x11, #0x7
0244  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0248  8b0b0003  add       x3, x0, x11
024c  d28000ea  mov       x10, #0x7
0250  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0254  d280004b  mov       x11, #0x2
0258  f86b78ab  ldr       x11, [x5, x11, lsl #3]
025c  8b0b014a  add       x10, x10, x11
0260  d28000eb  mov       x11, #0x7
0264  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0268  cb0b0146  sub       x6, x10, x11
026c  d280004a  mov       x10, #0x2
0270  f86a78a7  ldr       x7, [x5, x10, lsl #3]
0274  aa0003f3  mov       x19, x0
0278  aa0503f8  mov       x24, x5
027c  aa0f03e1  mov       x1, x15
0280  aa0603e4  mov       x4, x6
0284  aa0203e5  mov       x5, x2
0288  aa0703e6  mov       x6, x7
028c  d63f03a0  blr       x29
0290  aa0003ea  mov       x10, x0
0294  aa1303e0  mov       x0, x19
0298  aa1803e5  mov       x5, x24
029c  aa0a03e2  mov       x2, x10
02a0  d280012a  mov       x10, #0x9
02a4  aa0203eb  mov       x11, x2
02a8  f82a78a2  str       x2, [x5, x10, lsl #3]
02ac  d28000ea  mov       x10, #0x7
02b0  f86a78aa  ldr       x10, [x5, x10, lsl #3]
02b4  d280000b  mov       x11, #0x0
02b8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02bc  8b0b014a  add       x10, x10, x11
02c0  d280002b  mov       x11, #0x1
02c4  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02c8  382a680b  strb      w11, [x0, x10]
02cc  d280010a  mov       x10, #0x8
02d0  f86a78aa  ldr       x10, [x5, x10, lsl #3]
02d4  d28000eb  mov       x11, #0x7
02d8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02dc  cb0b0144  sub       x4, x10, x11
02e0  14000003  b         +0x2ec
02e4  d280004a  mov       x10, #0x2
02e8  f86a78a4  ldr       x4, [x5, x10, lsl #3]
02ec  14000002  b         +0x2f4
02f0  d2800004  mov       x4, #0x0
02f4  14000002  b         +0x2fc
02f8  d2800004  mov       x4, #0x0
02fc  aa0403e0  mov       x0, x4
0300  f94003f3  ldr       x19, [sp]
0304  f94007f8  ldr       x24, [sp, #0x8]
0308  f9400bfd  ldr       x29, [sp, #0x10]
030c  f9400ffe  ldr       x30, [sp, #0x18]
0310  9102c3ff  add       sp, sp, #0xb0
0314  d65f03c0  ret
0318  14000001  b         +0x31c
031c  14000001  b         +0x320
0320  d2800008  mov       x8, #0x0
0324  eb06011f  cmp       x8, x6
0328  540001e2  b.hs      +0x364
032c  8b0800aa  add       x10, x5, x8
0330  8b08004b  add       x11, x2, x8
0334  d280010c  mov       x12, #0x8
0338  cb0800cd  sub       x13, x6, x8
033c  eb0c01bf  cmp       x13, x12
0340  540000a3  b.lo      +0x354
0344  f86b680b  ldr       x11, [x0, x11]
0348  f82a686b  str       x11, [x3, x10]
034c  91002108  add       x8, x8, #0x8
0350  17fffff5  b         +0x324
0354  386b680b  ldrb      w11, [x0, x11]
0358  382a686b  strb      w11, [x3, x10]
035c  91000508  add       x8, x8, #0x1
0360  17fffff1  b         +0x324
0364  aa0603e0  mov       x0, x6
0368  d65f03c0  ret

resize_append64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000020ec
0010  d63f03a0  blr       x29
0014  aa0003e4  mov       x4, x0
0018  aa0403e0  mov       x0, x4
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d102c3ff  sub       sp, sp, #0xb0
0038  f90003f3  str       x19, [sp]
003c  f90007f8  str       x24, [sp, #0x8]
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  1000163d  adr       x29, 0x1000023cc
004c  910183e5  add       x5, sp, #0x60
0050  d280000a  mov       x10, #0x0
0054  f82a78a2  str       x2, [x5, x10, lsl #3]
0058  d280002a  mov       x10, #0x1
005c  f82a78a3  str       x3, [x5, x10, lsl #3]
0060  d280004a  mov       x10, #0x2
0064  d280000b  mov       x11, #0x0
0068  f86b78ab  ldr       x11, [x5, x11, lsl #3]
006c  f82a78ab  str       x11, [x5, x10, lsl #3]
0070  d280004b  mov       x11, #0x2
0074  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0078  eb0b003f  cmp       x1, x11
007c  9a9f27ea  cset      x10, lo
0080  d280000b  mov       x11, #0x0
0084  eb0b015f  cmp       x10, x11
0088  9a9f17ea  cset      x10, eq
008c  b400130a  cbz       x10, +0x2ec
0090  d280006a  mov       x10, #0x3
0094  d280002b  mov       x11, #0x1
0098  f82a78ab  str       x11, [x5, x10, lsl #3]
009c  d280004b  mov       x11, #0x2
00a0  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00a4  cb0b002a  sub       x10, x1, x11
00a8  d280006b  mov       x11, #0x3
00ac  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00b0  eb0b015f  cmp       x10, x11
00b4  9a9f27ea  cset      x10, lo
00b8  d280000b  mov       x11, #0x0
00bc  eb0b015f  cmp       x10, x11
00c0  54001121  b.ne      +0x2e4
00c4  d280008a  mov       x10, #0x4
00c8  d280004b  mov       x11, #0x2
00cc  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00d0  d280006c  mov       x12, #0x3
00d4  f86c78ac  ldr       x12, [x5, x12, lsl #3]
00d8  8b0c016b  add       x11, x11, x12
00dc  f82a78ab  str       x11, [x5, x10, lsl #3]
00e0  d28000aa  mov       x10, #0x5
00e4  d280000b  mov       x11, #0x0
00e8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00ec  9100056b  add       x11, x11, #0x1
00f0  f82a78ab  str       x11, [x5, x10, lsl #3]
00f4  d28000ca  mov       x10, #0x6
00f8  d280008b  mov       x11, #0x4
00fc  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0100  f82a78ab  str       x11, [x5, x10, lsl #3]
0104  d280004a  mov       x10, #0x2
0108  f86a78aa  ldr       x10, [x5, x10, lsl #3]
010c  d28000ab  mov       x11, #0x5
0110  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0114  eb0b015f  cmp       x10, x11
0118  9a9f27ea  cset      x10, lo
011c  d280000b  mov       x11, #0x0
0120  eb0b015f  cmp       x10, x11
0124  9a9f17ea  cset      x10, eq
0128  d280000b  mov       x11, #0x0
012c  eb0b015f  cmp       x10, x11
0130  9a9f17ea  cset      x10, eq
0134  d280004b  mov       x11, #0x2
0138  f86b78ab  ldr       x11, [x5, x11, lsl #3]
013c  d280008c  mov       x12, #0x4
0140  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0144  eb0c017f  cmp       x11, x12
0148  9a9f17eb  cset      x11, eq
014c  d280000c  mov       x12, #0x0
0150  eb0c017f  cmp       x11, x12
0154  9a9f17eb  cset      x11, eq
0158  8b0b014a  add       x10, x10, x11
015c  d280004b  mov       x11, #0x2
0160  eb0b015f  cmp       x10, x11
0164  9a9f17ea  cset      x10, eq
0168  d280000b  mov       x11, #0x0
016c  eb0b015f  cmp       x10, x11
0170  54000081  b.ne      +0x180
0174  d28000ca  mov       x10, #0x6
0178  d280000b  mov       x11, #0x0
017c  f82a78ab  str       x11, [x5, x10, lsl #3]
0180  d28000ea  mov       x10, #0x7
0184  d28000cb  mov       x11, #0x6
0188  f86b78ab  ldr       x11, [x5, x11, lsl #3]
018c  f82a78ab  str       x11, [x5, x10, lsl #3]
0190  d28000eb  mov       x11, #0x7
0194  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0198  cb0b002a  sub       x10, x1, x11
019c  d28000ab  mov       x11, #0x5
01a0  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01a4  eb0b015f  cmp       x10, x11
01a8  9a9f27ea  cset      x10, lo
01ac  d280000b  mov       x11, #0x0
01b0  eb0b015f  cmp       x10, x11
01b4  54000921  b.ne      +0x2d8
01b8  d280010a  mov       x10, #0x8
01bc  d28000eb  mov       x11, #0x7
01c0  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01c4  d28000ac  mov       x12, #0x5
01c8  f86c78ac  ldr       x12, [x5, x12, lsl #3]
01cc  8b0c016b  add       x11, x11, x12
01d0  f82a78ab  str       x11, [x5, x10, lsl #3]
01d4  d28000ea  mov       x10, #0x7
01d8  f86a78aa  ldr       x10, [x5, x10, lsl #3]
01dc  d280000b  mov       x11, #0x0
01e0  eb0b015f  cmp       x10, x11
01e4  9a9f17ea  cset      x10, eq
01e8  d280000b  mov       x11, #0x0
01ec  eb0b015f  cmp       x10, x11
01f0  9a9f17ea  cset      x10, eq
01f4  d280000b  mov       x11, #0x0
01f8  d280004c  mov       x12, #0x2
01fc  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0200  eb0c017f  cmp       x11, x12
0204  9a9f27eb  cset      x11, lo
0208  8b0b014a  add       x10, x10, x11
020c  d280004b  mov       x11, #0x2
0210  eb0b015f  cmp       x10, x11
0214  9a9f17ea  cset      x10, eq
0218  b400044a  cbz       x10, +0x2a0
021c  d280004a  mov       x10, #0x2
0220  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0224  d100014f  sub       x15, x10, #0x0
0228  d2800002  mov       x2, #0x0
022c  d280010b  mov       x11, #0x8
0230  d28000ec  mov       x12, #0x7
0234  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0238  9b0c7d6b  mul       x11, x11, x12
023c  8b0b0003  add       x3, x0, x11
0240  d28000ea  mov       x10, #0x7
0244  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0248  d280004b  mov       x11, #0x2
024c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0250  8b0b014a  add       x10, x10, x11
0254  d28000eb  mov       x11, #0x7
0258  f86b78ab  ldr       x11, [x5, x11, lsl #3]
025c  cb0b0146  sub       x6, x10, x11
0260  d280004a  mov       x10, #0x2
0264  f86a78a7  ldr       x7, [x5, x10, lsl #3]
0268  aa0003f3  mov       x19, x0
026c  aa0503f8  mov       x24, x5
0270  aa0f03e1  mov       x1, x15
0274  aa0603e4  mov       x4, x6
0278  aa0203e5  mov       x5, x2
027c  aa0703e6  mov       x6, x7
0280  d63f03a0  blr       x29
0284  aa0003ea  mov       x10, x0
0288  aa1303e0  mov       x0, x19
028c  aa1803e5  mov       x5, x24
0290  aa0a03e2  mov       x2, x10
0294  d280012a  mov       x10, #0x9
0298  aa0203eb  mov       x11, x2
029c  f82a78a2  str       x2, [x5, x10, lsl #3]
02a0  d28000ea  mov       x10, #0x7
02a4  f86a78aa  ldr       x10, [x5, x10, lsl #3]
02a8  d280000b  mov       x11, #0x0
02ac  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02b0  8b0b014a  add       x10, x10, x11
02b4  d280002b  mov       x11, #0x1
02b8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02bc  f82a780b  str       x11, [x0, x10, lsl #3]
02c0  d280010a  mov       x10, #0x8
02c4  f86a78aa  ldr       x10, [x5, x10, lsl #3]
02c8  d28000eb  mov       x11, #0x7
02cc  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02d0  cb0b0144  sub       x4, x10, x11
02d4  14000003  b         +0x2e0
02d8  d280004a  mov       x10, #0x2
02dc  f86a78a4  ldr       x4, [x5, x10, lsl #3]
02e0  14000002  b         +0x2e8
02e4  d2800004  mov       x4, #0x0
02e8  14000002  b         +0x2f0
02ec  d2800004  mov       x4, #0x0
02f0  aa0403e0  mov       x0, x4
02f4  f94003f3  ldr       x19, [sp]
02f8  f94007f8  ldr       x24, [sp, #0x8]
02fc  f9400bfd  ldr       x29, [sp, #0x10]
0300  f9400ffe  ldr       x30, [sp, #0x18]
0304  9102c3ff  add       sp, sp, #0xb0
0308  d65f03c0  ret
030c  14000001  b         +0x310
0310  14000001  b         +0x314
0314  d2800008  mov       x8, #0x0
0318  14000006  b         +0x330
031c  8b0800aa  add       x10, x5, x8
0320  8b08004b  add       x11, x2, x8
0324  f86b780b  ldr       x11, [x0, x11, lsl #3]
0328  f82a786b  str       x11, [x3, x10, lsl #3]
032c  91000508  add       x8, x8, #0x1
0330  eb06011f  cmp       x8, x6
0334  54ffff43  b.lo      +0x31c
0338  aa0603e0  mov       x0, x6
033c  d65f03c0  ret

resize_observe8:
0000  d10283ff  sub       sp, sp, #0xa0
0004  f90003f3  str       x19, [sp]
0008  f90007f7  str       x23, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  1000141d  adr       x29, 0x100002cd4
0018  910183e4  add       x4, sp, #0x60
001c  d280000a  mov       x10, #0x0
0020  f82a7882  str       x2, [x4, x10, lsl #3]
0024  d280000b  mov       x11, #0x0
0028  f86b788b  ldr       x11, [x4, x11, lsl #3]
002c  eb0b003f  cmp       x1, x11
0030  9a9f27ea  cset      x10, lo
0034  d280000b  mov       x11, #0x0
0038  eb0b015f  cmp       x10, x11
003c  9a9f17ea  cset      x10, eq
0040  b40011aa  cbz       x10, +0x274
0044  d280002a  mov       x10, #0x1
0048  d280002b  mov       x11, #0x1
004c  f82a788b  str       x11, [x4, x10, lsl #3]
0050  d280000b  mov       x11, #0x0
0054  f86b788b  ldr       x11, [x4, x11, lsl #3]
0058  cb0b002a  sub       x10, x1, x11
005c  d280002b  mov       x11, #0x1
0060  f86b788b  ldr       x11, [x4, x11, lsl #3]
0064  eb0b015f  cmp       x10, x11
0068  9a9f27ea  cset      x10, lo
006c  d280000b  mov       x11, #0x0
0070  eb0b015f  cmp       x10, x11
0074  54000fc1  b.ne      +0x26c
0078  d280004a  mov       x10, #0x2
007c  d280000b  mov       x11, #0x0
0080  f86b788b  ldr       x11, [x4, x11, lsl #3]
0084  d280002c  mov       x12, #0x1
0088  f86c788c  ldr       x12, [x4, x12, lsl #3]
008c  8b0c016b  add       x11, x11, x12
0090  f82a788b  str       x11, [x4, x10, lsl #3]
0094  d280006a  mov       x10, #0x3
0098  9100044b  add       x11, x2, #0x1
009c  f82a788b  str       x11, [x4, x10, lsl #3]
00a0  d280008a  mov       x10, #0x4
00a4  d280004b  mov       x11, #0x2
00a8  f86b788b  ldr       x11, [x4, x11, lsl #3]
00ac  f82a788b  str       x11, [x4, x10, lsl #3]
00b0  d280000a  mov       x10, #0x0
00b4  f86a788a  ldr       x10, [x4, x10, lsl #3]
00b8  d280006b  mov       x11, #0x3
00bc  f86b788b  ldr       x11, [x4, x11, lsl #3]
00c0  eb0b015f  cmp       x10, x11
00c4  9a9f27ea  cset      x10, lo
00c8  d280000b  mov       x11, #0x0
00cc  eb0b015f  cmp       x10, x11
00d0  9a9f17ea  cset      x10, eq
00d4  d280000b  mov       x11, #0x0
00d8  eb0b015f  cmp       x10, x11
00dc  9a9f17ea  cset      x10, eq
00e0  d280000b  mov       x11, #0x0
00e4  f86b788b  ldr       x11, [x4, x11, lsl #3]
00e8  d280004c  mov       x12, #0x2
00ec  f86c788c  ldr       x12, [x4, x12, lsl #3]
00f0  eb0c017f  cmp       x11, x12
00f4  9a9f17eb  cset      x11, eq
00f8  d280000c  mov       x12, #0x0
00fc  eb0c017f  cmp       x11, x12
0100  9a9f17eb  cset      x11, eq
0104  8b0b014a  add       x10, x10, x11
0108  d280004b  mov       x11, #0x2
010c  eb0b015f  cmp       x10, x11
0110  9a9f17ea  cset      x10, eq
0114  d280000b  mov       x11, #0x0
0118  eb0b015f  cmp       x10, x11
011c  54000081  b.ne      +0x12c
0120  d280008a  mov       x10, #0x4
0124  d280000b  mov       x11, #0x0
0128  f82a788b  str       x11, [x4, x10, lsl #3]
012c  d28000aa  mov       x10, #0x5
0130  d280008b  mov       x11, #0x4
0134  f86b788b  ldr       x11, [x4, x11, lsl #3]
0138  f82a788b  str       x11, [x4, x10, lsl #3]
013c  d28000ab  mov       x11, #0x5
0140  f86b788b  ldr       x11, [x4, x11, lsl #3]
0144  cb0b002a  sub       x10, x1, x11
0148  d280006b  mov       x11, #0x3
014c  f86b788b  ldr       x11, [x4, x11, lsl #3]
0150  eb0b015f  cmp       x10, x11
0154  9a9f27ea  cset      x10, lo
0158  d280000b  mov       x11, #0x0
015c  eb0b015f  cmp       x10, x11
0160  9a9f17ea  cset      x10, eq
0164  b40007ea  cbz       x10, +0x260
0168  d28000ca  mov       x10, #0x6
016c  d28000ab  mov       x11, #0x5
0170  f86b788b  ldr       x11, [x4, x11, lsl #3]
0174  d280006c  mov       x12, #0x3
0178  f86c788c  ldr       x12, [x4, x12, lsl #3]
017c  8b0c016b  add       x11, x11, x12
0180  f82a788b  str       x11, [x4, x10, lsl #3]
0184  d28000aa  mov       x10, #0x5
0188  f86a788a  ldr       x10, [x4, x10, lsl #3]
018c  d280000b  mov       x11, #0x0
0190  eb0b015f  cmp       x10, x11
0194  9a9f17ea  cset      x10, eq
0198  d280000b  mov       x11, #0x0
019c  eb0b015f  cmp       x10, x11
01a0  9a9f17ea  cset      x10, eq
01a4  d280000b  mov       x11, #0x0
01a8  d280000c  mov       x12, #0x0
01ac  f86c788c  ldr       x12, [x4, x12, lsl #3]
01b0  eb0c017f  cmp       x11, x12
01b4  9a9f27eb  cset      x11, lo
01b8  8b0b014a  add       x10, x10, x11
01bc  d280004b  mov       x11, #0x2
01c0  eb0b015f  cmp       x10, x11
01c4  9a9f17ea  cset      x10, eq
01c8  b400044a  cbz       x10, +0x250
01cc  d280000a  mov       x10, #0x0
01d0  f86a788a  ldr       x10, [x4, x10, lsl #3]
01d4  d1000145  sub       x5, x10, #0x0
01d8  d2800006  mov       x6, #0x0
01dc  d28000ab  mov       x11, #0x5
01e0  f86b788b  ldr       x11, [x4, x11, lsl #3]
01e4  8b0b0007  add       x7, x0, x11
01e8  d28000aa  mov       x10, #0x5
01ec  f86a788a  ldr       x10, [x4, x10, lsl #3]
01f0  d280000b  mov       x11, #0x0
01f4  f86b788b  ldr       x11, [x4, x11, lsl #3]
01f8  8b0b014a  add       x10, x10, x11
01fc  d28000ab  mov       x11, #0x5
0200  f86b788b  ldr       x11, [x4, x11, lsl #3]
0204  cb0b0148  sub       x8, x10, x11
0208  d280000a  mov       x10, #0x0
020c  f86a7889  ldr       x9, [x4, x10, lsl #3]
0210  aa0003f3  mov       x19, x0
0214  aa0403f7  mov       x23, x4
0218  aa0503e1  mov       x1, x5
021c  aa0603e2  mov       x2, x6
0220  aa0703e3  mov       x3, x7
0224  aa0803e4  mov       x4, x8
0228  aa0603e5  mov       x5, x6
022c  aa0903e6  mov       x6, x9
0230  d63f03a0  blr       x29
0234  aa0003ea  mov       x10, x0
0238  aa1303e0  mov       x0, x19
023c  aa1703e4  mov       x4, x23
0240  aa0a03e5  mov       x5, x10
0244  d28000ea  mov       x10, #0x7
0248  aa0503eb  mov       x11, x5
024c  f82a7885  str       x5, [x4, x10, lsl #3]
0250  d28000aa  mov       x10, #0x5
0254  f86a788a  ldr       x10, [x4, x10, lsl #3]
0258  386a6803  ldrb      w3, [x0, x10]
025c  14000003  b         +0x268
0260  d280000a  mov       x10, #0x0
0264  386a6803  ldrb      w3, [x0, x10]
0268  14000002  b         +0x270
026c  d2800003  mov       x3, #0x0
0270  14000002  b         +0x278
0274  d2800003  mov       x3, #0x0
0278  aa0303e0  mov       x0, x3
027c  f94003f3  ldr       x19, [sp]
0280  f94007f7  ldr       x23, [sp, #0x8]
0284  f9400bfd  ldr       x29, [sp, #0x10]
0288  f9400ffe  ldr       x30, [sp, #0x18]
028c  910283ff  add       sp, sp, #0xa0
0290  d65f03c0  ret
0294  14000001  b         +0x298
0298  14000001  b         +0x29c
029c  d2800008  mov       x8, #0x0
02a0  eb06011f  cmp       x8, x6
02a4  540001e2  b.hs      +0x2e0
02a8  8b0800aa  add       x10, x5, x8
02ac  8b08004b  add       x11, x2, x8
02b0  d280010c  mov       x12, #0x8
02b4  cb0800cd  sub       x13, x6, x8
02b8  eb0c01bf  cmp       x13, x12
02bc  540000a3  b.lo      +0x2d0
02c0  f86b680b  ldr       x11, [x0, x11]
02c4  f82a686b  str       x11, [x3, x10]
02c8  91002108  add       x8, x8, #0x8
02cc  17fffff5  b         +0x2a0
02d0  386b680b  ldrb      w11, [x0, x11]
02d4  382a686b  strb      w11, [x3, x10]
02d8  91000508  add       x8, x8, #0x1
02dc  17fffff1  b         +0x2a0
02e0  aa0603e0  mov       x0, x6
02e4  d65f03c0  ret

resize_observe64:
0000  d10283ff  sub       sp, sp, #0xa0
0004  f90003f3  str       x19, [sp]
0008  f90007f7  str       x23, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  1000145d  adr       x29, 0x100002a0c
0018  910183e4  add       x4, sp, #0x60
001c  d280000a  mov       x10, #0x0
0020  f82a7882  str       x2, [x4, x10, lsl #3]
0024  d280000b  mov       x11, #0x0
0028  f86b788b  ldr       x11, [x4, x11, lsl #3]
002c  eb0b003f  cmp       x1, x11
0030  9a9f27ea  cset      x10, lo
0034  d280000b  mov       x11, #0x0
0038  eb0b015f  cmp       x10, x11
003c  9a9f17ea  cset      x10, eq
0040  b40011ea  cbz       x10, +0x27c
0044  d280002a  mov       x10, #0x1
0048  d280002b  mov       x11, #0x1
004c  f82a788b  str       x11, [x4, x10, lsl #3]
0050  d280000b  mov       x11, #0x0
0054  f86b788b  ldr       x11, [x4, x11, lsl #3]
0058  cb0b002a  sub       x10, x1, x11
005c  d280002b  mov       x11, #0x1
0060  f86b788b  ldr       x11, [x4, x11, lsl #3]
0064  eb0b015f  cmp       x10, x11
0068  9a9f27ea  cset      x10, lo
006c  d280000b  mov       x11, #0x0
0070  eb0b015f  cmp       x10, x11
0074  54001001  b.ne      +0x274
0078  d280004a  mov       x10, #0x2
007c  d280000b  mov       x11, #0x0
0080  f86b788b  ldr       x11, [x4, x11, lsl #3]
0084  d280002c  mov       x12, #0x1
0088  f86c788c  ldr       x12, [x4, x12, lsl #3]
008c  8b0c016b  add       x11, x11, x12
0090  f82a788b  str       x11, [x4, x10, lsl #3]
0094  d280006a  mov       x10, #0x3
0098  9100044b  add       x11, x2, #0x1
009c  f82a788b  str       x11, [x4, x10, lsl #3]
00a0  d280008a  mov       x10, #0x4
00a4  d280004b  mov       x11, #0x2
00a8  f86b788b  ldr       x11, [x4, x11, lsl #3]
00ac  f82a788b  str       x11, [x4, x10, lsl #3]
00b0  d280000a  mov       x10, #0x0
00b4  f86a788a  ldr       x10, [x4, x10, lsl #3]
00b8  d280006b  mov       x11, #0x3
00bc  f86b788b  ldr       x11, [x4, x11, lsl #3]
00c0  eb0b015f  cmp       x10, x11
00c4  9a9f27ea  cset      x10, lo
00c8  d280000b  mov       x11, #0x0
00cc  eb0b015f  cmp       x10, x11
00d0  9a9f17ea  cset      x10, eq
00d4  d280000b  mov       x11, #0x0
00d8  eb0b015f  cmp       x10, x11
00dc  9a9f17ea  cset      x10, eq
00e0  d280000b  mov       x11, #0x0
00e4  f86b788b  ldr       x11, [x4, x11, lsl #3]
00e8  d280004c  mov       x12, #0x2
00ec  f86c788c  ldr       x12, [x4, x12, lsl #3]
00f0  eb0c017f  cmp       x11, x12
00f4  9a9f17eb  cset      x11, eq
00f8  d280000c  mov       x12, #0x0
00fc  eb0c017f  cmp       x11, x12
0100  9a9f17eb  cset      x11, eq
0104  8b0b014a  add       x10, x10, x11
0108  d280004b  mov       x11, #0x2
010c  eb0b015f  cmp       x10, x11
0110  9a9f17ea  cset      x10, eq
0114  d280000b  mov       x11, #0x0
0118  eb0b015f  cmp       x10, x11
011c  54000081  b.ne      +0x12c
0120  d280008a  mov       x10, #0x4
0124  d280000b  mov       x11, #0x0
0128  f82a788b  str       x11, [x4, x10, lsl #3]
012c  d28000aa  mov       x10, #0x5
0130  d280008b  mov       x11, #0x4
0134  f86b788b  ldr       x11, [x4, x11, lsl #3]
0138  f82a788b  str       x11, [x4, x10, lsl #3]
013c  d28000ab  mov       x11, #0x5
0140  f86b788b  ldr       x11, [x4, x11, lsl #3]
0144  cb0b002a  sub       x10, x1, x11
0148  d280006b  mov       x11, #0x3
014c  f86b788b  ldr       x11, [x4, x11, lsl #3]
0150  eb0b015f  cmp       x10, x11
0154  9a9f27ea  cset      x10, lo
0158  d280000b  mov       x11, #0x0
015c  eb0b015f  cmp       x10, x11
0160  9a9f17ea  cset      x10, eq
0164  b400082a  cbz       x10, +0x268
0168  d28000ca  mov       x10, #0x6
016c  d28000ab  mov       x11, #0x5
0170  f86b788b  ldr       x11, [x4, x11, lsl #3]
0174  d280006c  mov       x12, #0x3
0178  f86c788c  ldr       x12, [x4, x12, lsl #3]
017c  8b0c016b  add       x11, x11, x12
0180  f82a788b  str       x11, [x4, x10, lsl #3]
0184  d28000aa  mov       x10, #0x5
0188  f86a788a  ldr       x10, [x4, x10, lsl #3]
018c  d280000b  mov       x11, #0x0
0190  eb0b015f  cmp       x10, x11
0194  9a9f17ea  cset      x10, eq
0198  d280000b  mov       x11, #0x0
019c  eb0b015f  cmp       x10, x11
01a0  9a9f17ea  cset      x10, eq
01a4  d280000b  mov       x11, #0x0
01a8  d280000c  mov       x12, #0x0
01ac  f86c788c  ldr       x12, [x4, x12, lsl #3]
01b0  eb0c017f  cmp       x11, x12
01b4  9a9f27eb  cset      x11, lo
01b8  8b0b014a  add       x10, x10, x11
01bc  d280004b  mov       x11, #0x2
01c0  eb0b015f  cmp       x10, x11
01c4  9a9f17ea  cset      x10, eq
01c8  b400048a  cbz       x10, +0x258
01cc  d280000a  mov       x10, #0x0
01d0  f86a788a  ldr       x10, [x4, x10, lsl #3]
01d4  d1000145  sub       x5, x10, #0x0
01d8  d2800006  mov       x6, #0x0
01dc  d280010b  mov       x11, #0x8
01e0  d28000ac  mov       x12, #0x5
01e4  f86c788c  ldr       x12, [x4, x12, lsl #3]
01e8  9b0c7d6b  mul       x11, x11, x12
01ec  8b0b0007  add       x7, x0, x11
01f0  d28000aa  mov       x10, #0x5
01f4  f86a788a  ldr       x10, [x4, x10, lsl #3]
01f8  d280000b  mov       x11, #0x0
01fc  f86b788b  ldr       x11, [x4, x11, lsl #3]
0200  8b0b014a  add       x10, x10, x11
0204  d28000ab  mov       x11, #0x5
0208  f86b788b  ldr       x11, [x4, x11, lsl #3]
020c  cb0b0148  sub       x8, x10, x11
0210  d280000a  mov       x10, #0x0
0214  f86a7889  ldr       x9, [x4, x10, lsl #3]
0218  aa0003f3  mov       x19, x0
021c  aa0403f7  mov       x23, x4
0220  aa0503e1  mov       x1, x5
0224  aa0603e2  mov       x2, x6
0228  aa0703e3  mov       x3, x7
022c  aa0803e4  mov       x4, x8
0230  aa0603e5  mov       x5, x6
0234  aa0903e6  mov       x6, x9
0238  d63f03a0  blr       x29
023c  aa0003ea  mov       x10, x0
0240  aa1303e0  mov       x0, x19
0244  aa1703e4  mov       x4, x23
0248  aa0a03e5  mov       x5, x10
024c  d28000ea  mov       x10, #0x7
0250  aa0503eb  mov       x11, x5
0254  f82a7885  str       x5, [x4, x10, lsl #3]
0258  d28000aa  mov       x10, #0x5
025c  f86a788a  ldr       x10, [x4, x10, lsl #3]
0260  f86a7803  ldr       x3, [x0, x10, lsl #3]
0264  14000003  b         +0x270
0268  d280000a  mov       x10, #0x0
026c  f86a7803  ldr       x3, [x0, x10, lsl #3]
0270  14000002  b         +0x278
0274  d2800003  mov       x3, #0x0
0278  14000002  b         +0x280
027c  d2800003  mov       x3, #0x0
0280  aa0303e0  mov       x0, x3
0284  f94003f3  ldr       x19, [sp]
0288  f94007f7  ldr       x23, [sp, #0x8]
028c  f9400bfd  ldr       x29, [sp, #0x10]
0290  f9400ffe  ldr       x30, [sp, #0x18]
0294  910283ff  add       sp, sp, #0xa0
0298  d65f03c0  ret
029c  14000001  b         +0x2a0
02a0  14000001  b         +0x2a4
02a4  d2800008  mov       x8, #0x0
02a8  14000006  b         +0x2c0
02ac  8b0800aa  add       x10, x5, x8
02b0  8b08004b  add       x11, x2, x8
02b4  f86b780b  ldr       x11, [x0, x11, lsl #3]
02b8  f82a786b  str       x11, [x3, x10, lsl #3]
02bc  91000508  add       x8, x8, #0x1
02c0  eb06011f  cmp       x8, x6
02c4  54ffff43  b.lo      +0x2ac
02c8  aa0603e0  mov       x0, x6
02cc  d65f03c0  ret
