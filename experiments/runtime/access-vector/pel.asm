bench_floor:
0000  d65f03c0  ret

vector_push8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001bd  adr       x29, 0x100002340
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
0048  d2800005  mov       x5, #0x0
004c  d2800006  mov       x6, #0x0
0050  aa0203e7  mov       x7, x2
0054  aa0303e8  mov       x8, x3
0058  eb07011f  cmp       x8, x7
005c  9a9f27ea  cset      x10, lo
0060  d280000b  mov       x11, #0x0
0064  eb0b015f  cmp       x10, x11
0068  9a9f17ea  cset      x10, eq
006c  eb08003f  cmp       x1, x8
0070  9a9f27eb  cset      x11, lo
0074  d280000c  mov       x12, #0x0
0078  eb0c017f  cmp       x11, x12
007c  9a9f17eb  cset      x11, eq
0080  8b0b014a  add       x10, x10, x11
0084  d280004b  mov       x11, #0x2
0088  eb0b015f  cmp       x10, x11
008c  9a9f17ea  cset      x10, eq
0090  b40001ca  cbz       x10, +0xc8
0094  eb0800ff  cmp       x7, x8
0098  54000122  b.hs      +0xbc
009c  aa0403e9  mov       x9, x4
00a0  d280000a  mov       x10, #0x0
00a4  8b07014a  add       x10, x10, x7
00a8  aa0903eb  mov       x11, x9
00ac  382a6809  strb      w9, [x0, x10]
00b0  910004e5  add       x5, x7, #0x1
00b4  d2800026  mov       x6, #0x1
00b8  14000003  b         +0xc4
00bc  aa0703e5  mov       x5, x7
00c0  d2800026  mov       x6, #0x1
00c4  14000003  b         +0xd0
00c8  d2800005  mov       x5, #0x0
00cc  d2800026  mov       x6, #0x1
00d0  aa0503e0  mov       x0, x5
00d4  d65f03c0  ret

vector_push64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000225c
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
003c  aa0203e7  mov       x7, x2
0040  aa0303e8  mov       x8, x3
0044  eb07011f  cmp       x8, x7
0048  9a9f27ea  cset      x10, lo
004c  d280000b  mov       x11, #0x0
0050  eb0b015f  cmp       x10, x11
0054  9a9f17ea  cset      x10, eq
0058  eb08003f  cmp       x1, x8
005c  9a9f27eb  cset      x11, lo
0060  d280000c  mov       x12, #0x0
0064  eb0c017f  cmp       x11, x12
0068  9a9f17eb  cset      x11, eq
006c  8b0b014a  add       x10, x10, x11
0070  d280004b  mov       x11, #0x2
0074  eb0b015f  cmp       x10, x11
0078  9a9f17ea  cset      x10, eq
007c  b40001ca  cbz       x10, +0xb4
0080  eb0800ff  cmp       x7, x8
0084  54000122  b.hs      +0xa8
0088  aa0403e9  mov       x9, x4
008c  d280000a  mov       x10, #0x0
0090  8b07014a  add       x10, x10, x7
0094  aa0903eb  mov       x11, x9
0098  f82a7809  str       x9, [x0, x10, lsl #3]
009c  910004e5  add       x5, x7, #0x1
00a0  d2800026  mov       x6, #0x1
00a4  14000003  b         +0xb0
00a8  aa0703e5  mov       x5, x7
00ac  d2800026  mov       x6, #0x1
00b0  14000003  b         +0xbc
00b4  d2800005  mov       x5, #0x0
00b8  d2800026  mov       x6, #0x1
00bc  aa0503e0  mov       x0, x5
00c0  d65f03c0  ret

vector_truncate8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100002dcc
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
003c  eb02007f  cmp       x3, x2
0040  9a9f27ea  cset      x10, lo
0044  d280000b  mov       x11, #0x0
0048  eb0b015f  cmp       x10, x11
004c  9a9f17ea  cset      x10, eq
0050  eb03003f  cmp       x1, x3
0054  9a9f27eb  cset      x11, lo
0058  d280000c  mov       x12, #0x0
005c  eb0c017f  cmp       x11, x12
0060  9a9f17eb  cset      x11, eq
0064  8b0b014a  add       x10, x10, x11
0068  d280004b  mov       x11, #0x2
006c  eb0b015f  cmp       x10, x11
0070  9a9f17ea  cset      x10, eq
0074  b40001aa  cbz       x10, +0xa8
0078  eb04005f  cmp       x2, x4
007c  9a9f27ea  cset      x10, lo
0080  d280000b  mov       x11, #0x0
0084  eb0b015f  cmp       x10, x11
0088  9a9f17ea  cset      x10, eq
008c  b400008a  cbz       x10, +0x9c
0090  aa0403e5  mov       x5, x4
0094  d2800026  mov       x6, #0x1
0098  14000003  b         +0xa4
009c  aa0203e5  mov       x5, x2
00a0  d2800026  mov       x6, #0x1
00a4  14000003  b         +0xb0
00a8  d2800005  mov       x5, #0x0
00ac  d2800026  mov       x6, #0x1
00b0  aa0503e0  mov       x0, x5
00b4  d65f03c0  ret

vector_truncate64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100002d0c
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
003c  eb02007f  cmp       x3, x2
0040  9a9f27ea  cset      x10, lo
0044  d280000b  mov       x11, #0x0
0048  eb0b015f  cmp       x10, x11
004c  9a9f17ea  cset      x10, eq
0050  eb03003f  cmp       x1, x3
0054  9a9f27eb  cset      x11, lo
0058  d280000c  mov       x12, #0x0
005c  eb0c017f  cmp       x11, x12
0060  9a9f17eb  cset      x11, eq
0064  8b0b014a  add       x10, x10, x11
0068  d280004b  mov       x11, #0x2
006c  eb0b015f  cmp       x10, x11
0070  9a9f17ea  cset      x10, eq
0074  b40001aa  cbz       x10, +0xa8
0078  eb04005f  cmp       x2, x4
007c  9a9f27ea  cset      x10, lo
0080  d280000b  mov       x11, #0x0
0084  eb0b015f  cmp       x10, x11
0088  9a9f17ea  cset      x10, eq
008c  b400008a  cbz       x10, +0x9c
0090  aa0403e5  mov       x5, x4
0094  d2800026  mov       x6, #0x1
0098  14000003  b         +0xa4
009c  aa0203e5  mov       x5, x2
00a0  d2800026  mov       x6, #0x1
00a4  14000003  b         +0xb0
00a8  d2800005  mov       x5, #0x0
00ac  d2800026  mov       x6, #0x1
00b0  aa0503e0  mov       x0, x5
00b4  d65f03c0  ret

vector_reserve8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100002c2c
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
003c  eb02007f  cmp       x3, x2
0040  9a9f27ea  cset      x10, lo
0044  d280000b  mov       x11, #0x0
0048  eb0b015f  cmp       x10, x11
004c  9a9f17ea  cset      x10, eq
0050  eb03003f  cmp       x1, x3
0054  9a9f27eb  cset      x11, lo
0058  d280000c  mov       x12, #0x0
005c  eb0c017f  cmp       x11, x12
0060  9a9f17eb  cset      x11, eq
0064  8b0b014a  add       x10, x10, x11
0068  d280004b  mov       x11, #0x2
006c  eb0b015f  cmp       x10, x11
0070  9a9f17ea  cset      x10, eq
0074  b40002ca  cbz       x10, +0xcc
0078  eb02009f  cmp       x4, x2
007c  9a9f27ea  cset      x10, lo
0080  d280000b  mov       x11, #0x0
0084  eb0b015f  cmp       x10, x11
0088  9a9f17ea  cset      x10, eq
008c  eb04003f  cmp       x1, x4
0090  9a9f27eb  cset      x11, lo
0094  d280000c  mov       x12, #0x0
0098  eb0c017f  cmp       x11, x12
009c  9a9f17eb  cset      x11, eq
00a0  8b0b014a  add       x10, x10, x11
00a4  d280004b  mov       x11, #0x2
00a8  eb0b015f  cmp       x10, x11
00ac  9a9f17ea  cset      x10, eq
00b0  b400008a  cbz       x10, +0xc0
00b4  aa0403e5  mov       x5, x4
00b8  d2800026  mov       x6, #0x1
00bc  14000003  b         +0xc8
00c0  aa0303e5  mov       x5, x3
00c4  d2800026  mov       x6, #0x1
00c8  14000003  b         +0xd4
00cc  d2800005  mov       x5, #0x0
00d0  d2800026  mov       x6, #0x1
00d4  aa0503e0  mov       x0, x5
00d8  d65f03c0  ret

vector_reserve64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100002b4c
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
003c  eb02007f  cmp       x3, x2
0040  9a9f27ea  cset      x10, lo
0044  d280000b  mov       x11, #0x0
0048  eb0b015f  cmp       x10, x11
004c  9a9f17ea  cset      x10, eq
0050  eb03003f  cmp       x1, x3
0054  9a9f27eb  cset      x11, lo
0058  d280000c  mov       x12, #0x0
005c  eb0c017f  cmp       x11, x12
0060  9a9f17eb  cset      x11, eq
0064  8b0b014a  add       x10, x10, x11
0068  d280004b  mov       x11, #0x2
006c  eb0b015f  cmp       x10, x11
0070  9a9f17ea  cset      x10, eq
0074  b40002ca  cbz       x10, +0xcc
0078  eb02009f  cmp       x4, x2
007c  9a9f27ea  cset      x10, lo
0080  d280000b  mov       x11, #0x0
0084  eb0b015f  cmp       x10, x11
0088  9a9f17ea  cset      x10, eq
008c  eb04003f  cmp       x1, x4
0090  9a9f27eb  cset      x11, lo
0094  d280000c  mov       x12, #0x0
0098  eb0c017f  cmp       x11, x12
009c  9a9f17eb  cset      x11, eq
00a0  8b0b014a  add       x10, x10, x11
00a4  d280004b  mov       x11, #0x2
00a8  eb0b015f  cmp       x10, x11
00ac  9a9f17ea  cset      x10, eq
00b0  b400008a  cbz       x10, +0xc0
00b4  aa0403e5  mov       x5, x4
00b8  d2800026  mov       x6, #0x1
00bc  14000003  b         +0xc8
00c0  aa0303e5  mov       x5, x3
00c4  d2800026  mov       x6, #0x1
00c8  14000003  b         +0xd4
00cc  d2800005  mov       x5, #0x0
00d0  d2800026  mov       x6, #0x1
00d4  aa0503e0  mov       x0, x5
00d8  d65f03c0  ret

vector_relocate8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000279c
0010  d63f03a0  blr       x29
0014  aa0003e4  mov       x4, x0
0018  aa0403e0  mov       x0, x4
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10303ff  sub       sp, sp, #0xc0
0038  f90003f8  str       x24, [sp]
003c  f90007fd  str       x29, [sp, #0x8]
0040  f9000bfe  str       x30, [sp, #0x10]
0044  1000187d  adr       x29, 0x100002ac0
0048  910183e5  add       x5, sp, #0x60
004c  d280000a  mov       x10, #0x0
0050  f82a78a2  str       x2, [x5, x10, lsl #3]
0054  d280002a  mov       x10, #0x1
0058  f82a78a3  str       x3, [x5, x10, lsl #3]
005c  d280004a  mov       x10, #0x2
0060  d280000b  mov       x11, #0x0
0064  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0068  f82a78ab  str       x11, [x5, x10, lsl #3]
006c  d280006a  mov       x10, #0x3
0070  d280002b  mov       x11, #0x1
0074  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0078  f82a78ab  str       x11, [x5, x10, lsl #3]
007c  d280006a  mov       x10, #0x3
0080  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0084  d280004b  mov       x11, #0x2
0088  f86b78ab  ldr       x11, [x5, x11, lsl #3]
008c  eb0b015f  cmp       x10, x11
0090  9a9f27ea  cset      x10, lo
0094  d280000b  mov       x11, #0x0
0098  eb0b015f  cmp       x10, x11
009c  9a9f17ea  cset      x10, eq
00a0  d280006c  mov       x12, #0x3
00a4  f86c78ac  ldr       x12, [x5, x12, lsl #3]
00a8  eb0c003f  cmp       x1, x12
00ac  9a9f27eb  cset      x11, lo
00b0  d280000c  mov       x12, #0x0
00b4  eb0c017f  cmp       x11, x12
00b8  9a9f17eb  cset      x11, eq
00bc  8b0b014a  add       x10, x10, x11
00c0  d280004b  mov       x11, #0x2
00c4  eb0b015f  cmp       x10, x11
00c8  9a9f17ea  cset      x10, eq
00cc  b400134a  cbz       x10, +0x334
00d0  d280008a  mov       x10, #0x4
00d4  d280002b  mov       x11, #0x1
00d8  f82a78ab  str       x11, [x5, x10, lsl #3]
00dc  d280006b  mov       x11, #0x3
00e0  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00e4  cb0b002a  sub       x10, x1, x11
00e8  d280008b  mov       x11, #0x4
00ec  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00f0  eb0b015f  cmp       x10, x11
00f4  9a9f27ea  cset      x10, lo
00f8  d280000b  mov       x11, #0x0
00fc  eb0b015f  cmp       x10, x11
0100  54001161  b.ne      +0x32c
0104  d28000aa  mov       x10, #0x5
0108  d280006b  mov       x11, #0x3
010c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0110  d280008c  mov       x12, #0x4
0114  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0118  8b0c016b  add       x11, x11, x12
011c  f82a78ab  str       x11, [x5, x10, lsl #3]
0120  d28000ca  mov       x10, #0x6
0124  d280002b  mov       x11, #0x1
0128  f86b78ab  ldr       x11, [x5, x11, lsl #3]
012c  9100056b  add       x11, x11, #0x1
0130  f82a78ab  str       x11, [x5, x10, lsl #3]
0134  d28000ea  mov       x10, #0x7
0138  d28000ab  mov       x11, #0x5
013c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0140  f82a78ab  str       x11, [x5, x10, lsl #3]
0144  d280006a  mov       x10, #0x3
0148  f86a78aa  ldr       x10, [x5, x10, lsl #3]
014c  d28000cb  mov       x11, #0x6
0150  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0154  eb0b015f  cmp       x10, x11
0158  9a9f27ea  cset      x10, lo
015c  d280000b  mov       x11, #0x0
0160  eb0b015f  cmp       x10, x11
0164  9a9f17ea  cset      x10, eq
0168  d280000b  mov       x11, #0x0
016c  eb0b015f  cmp       x10, x11
0170  9a9f17ea  cset      x10, eq
0174  d280006b  mov       x11, #0x3
0178  f86b78ab  ldr       x11, [x5, x11, lsl #3]
017c  d28000ac  mov       x12, #0x5
0180  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0184  eb0c017f  cmp       x11, x12
0188  9a9f17eb  cset      x11, eq
018c  d280000c  mov       x12, #0x0
0190  eb0c017f  cmp       x11, x12
0194  9a9f17eb  cset      x11, eq
0198  8b0b014a  add       x10, x10, x11
019c  d280004b  mov       x11, #0x2
01a0  eb0b015f  cmp       x10, x11
01a4  9a9f17ea  cset      x10, eq
01a8  d280000b  mov       x11, #0x0
01ac  eb0b015f  cmp       x10, x11
01b0  54000081  b.ne      +0x1c0
01b4  d28000ea  mov       x10, #0x7
01b8  d280000b  mov       x11, #0x0
01bc  f82a78ab  str       x11, [x5, x10, lsl #3]
01c0  d280010a  mov       x10, #0x8
01c4  d28000eb  mov       x11, #0x7
01c8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01cc  f82a78ab  str       x11, [x5, x10, lsl #3]
01d0  d28000ca  mov       x10, #0x6
01d4  f86a78aa  ldr       x10, [x5, x10, lsl #3]
01d8  d280004b  mov       x11, #0x2
01dc  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01e0  eb0b015f  cmp       x10, x11
01e4  9a9f27ea  cset      x10, lo
01e8  d280000b  mov       x11, #0x0
01ec  eb0b015f  cmp       x10, x11
01f0  9a9f17ea  cset      x10, eq
01f4  d280010c  mov       x12, #0x8
01f8  f86c78ac  ldr       x12, [x5, x12, lsl #3]
01fc  cb0c002b  sub       x11, x1, x12
0200  d28000cc  mov       x12, #0x6
0204  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0208  eb0c017f  cmp       x11, x12
020c  9a9f27eb  cset      x11, lo
0210  d280000c  mov       x12, #0x0
0214  eb0c017f  cmp       x11, x12
0218  9a9f17eb  cset      x11, eq
021c  8b0b014a  add       x10, x10, x11
0220  d280004b  mov       x11, #0x2
0224  eb0b015f  cmp       x10, x11
0228  540007c1  b.ne      +0x320
022c  d280012a  mov       x10, #0x9
0230  d280010b  mov       x11, #0x8
0234  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0238  d28000cc  mov       x12, #0x6
023c  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0240  8b0c016b  add       x11, x11, x12
0244  f82a78ab  str       x11, [x5, x10, lsl #3]
0248  d280010a  mov       x10, #0x8
024c  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0250  d280000b  mov       x11, #0x0
0254  eb0b015f  cmp       x10, x11
0258  9a9f17ea  cset      x10, eq
025c  d280000b  mov       x11, #0x0
0260  eb0b015f  cmp       x10, x11
0264  9a9f17ea  cset      x10, eq
0268  d280000b  mov       x11, #0x0
026c  d280004c  mov       x12, #0x2
0270  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0274  eb0c017f  cmp       x11, x12
0278  9a9f27eb  cset      x11, lo
027c  8b0b014a  add       x10, x10, x11
0280  d280004b  mov       x11, #0x2
0284  eb0b015f  cmp       x10, x11
0288  9a9f17ea  cset      x10, eq
028c  b40003ea  cbz       x10, +0x308
0290  d280000a  mov       x10, #0x0
0294  d280004b  mov       x11, #0x2
0298  f86b78ab  ldr       x11, [x5, x11, lsl #3]
029c  8b0b014a  add       x10, x10, x11
02a0  d100014f  sub       x15, x10, #0x0
02a4  d2800002  mov       x2, #0x0
02a8  d280010b  mov       x11, #0x8
02ac  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02b0  8b0b0003  add       x3, x0, x11
02b4  d280010a  mov       x10, #0x8
02b8  f86a78aa  ldr       x10, [x5, x10, lsl #3]
02bc  d280004b  mov       x11, #0x2
02c0  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02c4  8b0b014a  add       x10, x10, x11
02c8  d280010b  mov       x11, #0x8
02cc  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02d0  cb0b0146  sub       x6, x10, x11
02d4  d280004a  mov       x10, #0x2
02d8  f86a78a7  ldr       x7, [x5, x10, lsl #3]
02dc  aa0503f8  mov       x24, x5
02e0  aa0f03e1  mov       x1, x15
02e4  aa0603e4  mov       x4, x6
02e8  aa0203e5  mov       x5, x2
02ec  aa0703e6  mov       x6, x7
02f0  d63f03a0  blr       x29
02f4  aa1803e5  mov       x5, x24
02f8  aa0003e2  mov       x2, x0
02fc  d280014a  mov       x10, #0xa
0300  aa0203eb  mov       x11, x2
0304  f82a78a2  str       x2, [x5, x10, lsl #3]
0308  d280012a  mov       x10, #0x9
030c  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0310  d280010b  mov       x11, #0x8
0314  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0318  cb0b0144  sub       x4, x10, x11
031c  14000003  b         +0x328
0320  d280006a  mov       x10, #0x3
0324  f86a78a4  ldr       x4, [x5, x10, lsl #3]
0328  14000002  b         +0x330
032c  d2800004  mov       x4, #0x0
0330  14000002  b         +0x338
0334  d2800004  mov       x4, #0x0
0338  aa0403e0  mov       x0, x4
033c  f94003f8  ldr       x24, [sp]
0340  f94007fd  ldr       x29, [sp, #0x8]
0344  f9400bfe  ldr       x30, [sp, #0x10]
0348  910303ff  add       sp, sp, #0xc0
034c  d65f03c0  ret
0350  14000001  b         +0x354
0354  14000001  b         +0x358
0358  d2800008  mov       x8, #0x0
035c  eb06011f  cmp       x8, x6
0360  540001e2  b.hs      +0x39c
0364  8b0800aa  add       x10, x5, x8
0368  8b08004b  add       x11, x2, x8
036c  d280010c  mov       x12, #0x8
0370  cb0800cd  sub       x13, x6, x8
0374  eb0c01bf  cmp       x13, x12
0378  540000a3  b.lo      +0x38c
037c  f86b680b  ldr       x11, [x0, x11]
0380  f82a686b  str       x11, [x3, x10]
0384  91002108  add       x8, x8, #0x8
0388  17fffff5  b         +0x35c
038c  386b680b  ldrb      w11, [x0, x11]
0390  382a686b  strb      w11, [x3, x10]
0394  91000508  add       x8, x8, #0x1
0398  17fffff1  b         +0x35c
039c  aa0603e0  mov       x0, x6
03a0  d65f03c0  ret

vector_relocate64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000240c
0010  d63f03a0  blr       x29
0014  aa0003e4  mov       x4, x0
0018  aa0403e0  mov       x0, x4
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10303ff  sub       sp, sp, #0xc0
0038  f90003f8  str       x24, [sp]
003c  f90007fd  str       x29, [sp, #0x8]
0040  f9000bfe  str       x30, [sp, #0x10]
0044  100018bd  adr       x29, 0x100002738
0048  910183e5  add       x5, sp, #0x60
004c  d280000a  mov       x10, #0x0
0050  f82a78a2  str       x2, [x5, x10, lsl #3]
0054  d280002a  mov       x10, #0x1
0058  f82a78a3  str       x3, [x5, x10, lsl #3]
005c  d280004a  mov       x10, #0x2
0060  d280000b  mov       x11, #0x0
0064  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0068  f82a78ab  str       x11, [x5, x10, lsl #3]
006c  d280006a  mov       x10, #0x3
0070  d280002b  mov       x11, #0x1
0074  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0078  f82a78ab  str       x11, [x5, x10, lsl #3]
007c  d280006a  mov       x10, #0x3
0080  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0084  d280004b  mov       x11, #0x2
0088  f86b78ab  ldr       x11, [x5, x11, lsl #3]
008c  eb0b015f  cmp       x10, x11
0090  9a9f27ea  cset      x10, lo
0094  d280000b  mov       x11, #0x0
0098  eb0b015f  cmp       x10, x11
009c  9a9f17ea  cset      x10, eq
00a0  d280006c  mov       x12, #0x3
00a4  f86c78ac  ldr       x12, [x5, x12, lsl #3]
00a8  eb0c003f  cmp       x1, x12
00ac  9a9f27eb  cset      x11, lo
00b0  d280000c  mov       x12, #0x0
00b4  eb0c017f  cmp       x11, x12
00b8  9a9f17eb  cset      x11, eq
00bc  8b0b014a  add       x10, x10, x11
00c0  d280004b  mov       x11, #0x2
00c4  eb0b015f  cmp       x10, x11
00c8  9a9f17ea  cset      x10, eq
00cc  b400138a  cbz       x10, +0x33c
00d0  d280008a  mov       x10, #0x4
00d4  d280002b  mov       x11, #0x1
00d8  f82a78ab  str       x11, [x5, x10, lsl #3]
00dc  d280006b  mov       x11, #0x3
00e0  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00e4  cb0b002a  sub       x10, x1, x11
00e8  d280008b  mov       x11, #0x4
00ec  f86b78ab  ldr       x11, [x5, x11, lsl #3]
00f0  eb0b015f  cmp       x10, x11
00f4  9a9f27ea  cset      x10, lo
00f8  d280000b  mov       x11, #0x0
00fc  eb0b015f  cmp       x10, x11
0100  540011a1  b.ne      +0x334
0104  d28000aa  mov       x10, #0x5
0108  d280006b  mov       x11, #0x3
010c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0110  d280008c  mov       x12, #0x4
0114  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0118  8b0c016b  add       x11, x11, x12
011c  f82a78ab  str       x11, [x5, x10, lsl #3]
0120  d28000ca  mov       x10, #0x6
0124  d280002b  mov       x11, #0x1
0128  f86b78ab  ldr       x11, [x5, x11, lsl #3]
012c  9100056b  add       x11, x11, #0x1
0130  f82a78ab  str       x11, [x5, x10, lsl #3]
0134  d28000ea  mov       x10, #0x7
0138  d28000ab  mov       x11, #0x5
013c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0140  f82a78ab  str       x11, [x5, x10, lsl #3]
0144  d280006a  mov       x10, #0x3
0148  f86a78aa  ldr       x10, [x5, x10, lsl #3]
014c  d28000cb  mov       x11, #0x6
0150  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0154  eb0b015f  cmp       x10, x11
0158  9a9f27ea  cset      x10, lo
015c  d280000b  mov       x11, #0x0
0160  eb0b015f  cmp       x10, x11
0164  9a9f17ea  cset      x10, eq
0168  d280000b  mov       x11, #0x0
016c  eb0b015f  cmp       x10, x11
0170  9a9f17ea  cset      x10, eq
0174  d280006b  mov       x11, #0x3
0178  f86b78ab  ldr       x11, [x5, x11, lsl #3]
017c  d28000ac  mov       x12, #0x5
0180  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0184  eb0c017f  cmp       x11, x12
0188  9a9f17eb  cset      x11, eq
018c  d280000c  mov       x12, #0x0
0190  eb0c017f  cmp       x11, x12
0194  9a9f17eb  cset      x11, eq
0198  8b0b014a  add       x10, x10, x11
019c  d280004b  mov       x11, #0x2
01a0  eb0b015f  cmp       x10, x11
01a4  9a9f17ea  cset      x10, eq
01a8  d280000b  mov       x11, #0x0
01ac  eb0b015f  cmp       x10, x11
01b0  54000081  b.ne      +0x1c0
01b4  d28000ea  mov       x10, #0x7
01b8  d280000b  mov       x11, #0x0
01bc  f82a78ab  str       x11, [x5, x10, lsl #3]
01c0  d280010a  mov       x10, #0x8
01c4  d28000eb  mov       x11, #0x7
01c8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01cc  f82a78ab  str       x11, [x5, x10, lsl #3]
01d0  d28000ca  mov       x10, #0x6
01d4  f86a78aa  ldr       x10, [x5, x10, lsl #3]
01d8  d280004b  mov       x11, #0x2
01dc  f86b78ab  ldr       x11, [x5, x11, lsl #3]
01e0  eb0b015f  cmp       x10, x11
01e4  9a9f27ea  cset      x10, lo
01e8  d280000b  mov       x11, #0x0
01ec  eb0b015f  cmp       x10, x11
01f0  9a9f17ea  cset      x10, eq
01f4  d280010c  mov       x12, #0x8
01f8  f86c78ac  ldr       x12, [x5, x12, lsl #3]
01fc  cb0c002b  sub       x11, x1, x12
0200  d28000cc  mov       x12, #0x6
0204  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0208  eb0c017f  cmp       x11, x12
020c  9a9f27eb  cset      x11, lo
0210  d280000c  mov       x12, #0x0
0214  eb0c017f  cmp       x11, x12
0218  9a9f17eb  cset      x11, eq
021c  8b0b014a  add       x10, x10, x11
0220  d280004b  mov       x11, #0x2
0224  eb0b015f  cmp       x10, x11
0228  54000801  b.ne      +0x328
022c  d280012a  mov       x10, #0x9
0230  d280010b  mov       x11, #0x8
0234  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0238  d28000cc  mov       x12, #0x6
023c  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0240  8b0c016b  add       x11, x11, x12
0244  f82a78ab  str       x11, [x5, x10, lsl #3]
0248  d280010a  mov       x10, #0x8
024c  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0250  d280000b  mov       x11, #0x0
0254  eb0b015f  cmp       x10, x11
0258  9a9f17ea  cset      x10, eq
025c  d280000b  mov       x11, #0x0
0260  eb0b015f  cmp       x10, x11
0264  9a9f17ea  cset      x10, eq
0268  d280000b  mov       x11, #0x0
026c  d280004c  mov       x12, #0x2
0270  f86c78ac  ldr       x12, [x5, x12, lsl #3]
0274  eb0c017f  cmp       x11, x12
0278  9a9f27eb  cset      x11, lo
027c  8b0b014a  add       x10, x10, x11
0280  d280004b  mov       x11, #0x2
0284  eb0b015f  cmp       x10, x11
0288  9a9f17ea  cset      x10, eq
028c  b400042a  cbz       x10, +0x310
0290  d280000a  mov       x10, #0x0
0294  d280004b  mov       x11, #0x2
0298  f86b78ab  ldr       x11, [x5, x11, lsl #3]
029c  8b0b014a  add       x10, x10, x11
02a0  d100014f  sub       x15, x10, #0x0
02a4  d2800002  mov       x2, #0x0
02a8  d280010b  mov       x11, #0x8
02ac  d280010c  mov       x12, #0x8
02b0  f86c78ac  ldr       x12, [x5, x12, lsl #3]
02b4  9b0c7d6b  mul       x11, x11, x12
02b8  8b0b0003  add       x3, x0, x11
02bc  d280010a  mov       x10, #0x8
02c0  f86a78aa  ldr       x10, [x5, x10, lsl #3]
02c4  d280004b  mov       x11, #0x2
02c8  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02cc  8b0b014a  add       x10, x10, x11
02d0  d280010b  mov       x11, #0x8
02d4  f86b78ab  ldr       x11, [x5, x11, lsl #3]
02d8  cb0b0146  sub       x6, x10, x11
02dc  d280004a  mov       x10, #0x2
02e0  f86a78a7  ldr       x7, [x5, x10, lsl #3]
02e4  aa0503f8  mov       x24, x5
02e8  aa0f03e1  mov       x1, x15
02ec  aa0603e4  mov       x4, x6
02f0  aa0203e5  mov       x5, x2
02f4  aa0703e6  mov       x6, x7
02f8  d63f03a0  blr       x29
02fc  aa1803e5  mov       x5, x24
0300  aa0003e2  mov       x2, x0
0304  d280014a  mov       x10, #0xa
0308  aa0203eb  mov       x11, x2
030c  f82a78a2  str       x2, [x5, x10, lsl #3]
0310  d280012a  mov       x10, #0x9
0314  f86a78aa  ldr       x10, [x5, x10, lsl #3]
0318  d280010b  mov       x11, #0x8
031c  f86b78ab  ldr       x11, [x5, x11, lsl #3]
0320  cb0b0144  sub       x4, x10, x11
0324  14000003  b         +0x330
0328  d280006a  mov       x10, #0x3
032c  f86a78a4  ldr       x4, [x5, x10, lsl #3]
0330  14000002  b         +0x338
0334  d2800004  mov       x4, #0x0
0338  14000002  b         +0x340
033c  d2800004  mov       x4, #0x0
0340  aa0403e0  mov       x0, x4
0344  f94003f8  ldr       x24, [sp]
0348  f94007fd  ldr       x29, [sp, #0x8]
034c  f9400bfe  ldr       x30, [sp, #0x10]
0350  910303ff  add       sp, sp, #0xc0
0354  d65f03c0  ret
0358  14000001  b         +0x35c
035c  14000001  b         +0x360
0360  d2800008  mov       x8, #0x0
0364  14000006  b         +0x37c
0368  8b0800aa  add       x10, x5, x8
036c  8b08004b  add       x11, x2, x8
0370  f86b780b  ldr       x11, [x0, x11, lsl #3]
0374  f82a786b  str       x11, [x3, x10, lsl #3]
0378  91000508  add       x8, x8, #0x1
037c  eb06011f  cmp       x8, x6
0380  54ffff43  b.lo      +0x368
0384  aa0603e0  mov       x0, x6
0388  d65f03c0  ret

vector_extend8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001bd  adr       x29, 0x100001e10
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
0048  d10343ff  sub       sp, sp, #0xd0
004c  f90003f3  str       x19, [sp]
0050  f90007f9  str       x25, [sp, #0x8]
0054  f9000bfd  str       x29, [sp, #0x10]
0058  f9000ffe  str       x30, [sp, #0x18]
005c  10001d5d  adr       x29, 0x1000021d4
0060  910183e6  add       x6, sp, #0x60
0064  d280000a  mov       x10, #0x0
0068  f82a78c2  str       x2, [x6, x10, lsl #3]
006c  d280002a  mov       x10, #0x1
0070  f82a78c3  str       x3, [x6, x10, lsl #3]
0074  d280004a  mov       x10, #0x2
0078  f82a78c4  str       x4, [x6, x10, lsl #3]
007c  d280006a  mov       x10, #0x3
0080  d280000b  mov       x11, #0x0
0084  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0088  f82a78cb  str       x11, [x6, x10, lsl #3]
008c  d280008a  mov       x10, #0x4
0090  d280002b  mov       x11, #0x1
0094  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0098  f82a78cb  str       x11, [x6, x10, lsl #3]
009c  d280008a  mov       x10, #0x4
00a0  f86a78ca  ldr       x10, [x6, x10, lsl #3]
00a4  d280006b  mov       x11, #0x3
00a8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00ac  eb0b015f  cmp       x10, x11
00b0  9a9f27ea  cset      x10, lo
00b4  d280000b  mov       x11, #0x0
00b8  eb0b015f  cmp       x10, x11
00bc  9a9f17ea  cset      x10, eq
00c0  d280008c  mov       x12, #0x4
00c4  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00c8  eb0c003f  cmp       x1, x12
00cc  9a9f27eb  cset      x11, lo
00d0  d280000c  mov       x12, #0x0
00d4  eb0c017f  cmp       x11, x12
00d8  9a9f17eb  cset      x11, eq
00dc  8b0b014a  add       x10, x10, x11
00e0  d280004b  mov       x11, #0x2
00e4  eb0b015f  cmp       x10, x11
00e8  9a9f17ea  cset      x10, eq
00ec  b40017ca  cbz       x10, +0x3e4
00f0  d28000aa  mov       x10, #0x5
00f4  d280002b  mov       x11, #0x1
00f8  f82a78cb  str       x11, [x6, x10, lsl #3]
00fc  d280008b  mov       x11, #0x4
0100  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0104  cb0b002a  sub       x10, x1, x11
0108  d28000ab  mov       x11, #0x5
010c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0110  eb0b015f  cmp       x10, x11
0114  9a9f27ea  cset      x10, lo
0118  d280000b  mov       x11, #0x0
011c  eb0b015f  cmp       x10, x11
0120  540015e1  b.ne      +0x3dc
0124  d28000ca  mov       x10, #0x6
0128  d280008b  mov       x11, #0x4
012c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0130  d28000ac  mov       x12, #0x5
0134  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0138  8b0c016b  add       x11, x11, x12
013c  f82a78cb  str       x11, [x6, x10, lsl #3]
0140  d28000ea  mov       x10, #0x7
0144  d280002b  mov       x11, #0x1
0148  f86b78cb  ldr       x11, [x6, x11, lsl #3]
014c  9100056b  add       x11, x11, #0x1
0150  f82a78cb  str       x11, [x6, x10, lsl #3]
0154  d280010a  mov       x10, #0x8
0158  d28000cb  mov       x11, #0x6
015c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0160  f82a78cb  str       x11, [x6, x10, lsl #3]
0164  d280008a  mov       x10, #0x4
0168  f86a78ca  ldr       x10, [x6, x10, lsl #3]
016c  d28000eb  mov       x11, #0x7
0170  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0174  eb0b015f  cmp       x10, x11
0178  9a9f27ea  cset      x10, lo
017c  d280000b  mov       x11, #0x0
0180  eb0b015f  cmp       x10, x11
0184  9a9f17ea  cset      x10, eq
0188  d280000b  mov       x11, #0x0
018c  eb0b015f  cmp       x10, x11
0190  9a9f17ea  cset      x10, eq
0194  d280008b  mov       x11, #0x4
0198  f86b78cb  ldr       x11, [x6, x11, lsl #3]
019c  d28000cc  mov       x12, #0x6
01a0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
01a4  eb0c017f  cmp       x11, x12
01a8  9a9f17eb  cset      x11, eq
01ac  d280000c  mov       x12, #0x0
01b0  eb0c017f  cmp       x11, x12
01b4  9a9f17eb  cset      x11, eq
01b8  8b0b014a  add       x10, x10, x11
01bc  d280004b  mov       x11, #0x2
01c0  eb0b015f  cmp       x10, x11
01c4  9a9f17ea  cset      x10, eq
01c8  d280000b  mov       x11, #0x0
01cc  eb0b015f  cmp       x10, x11
01d0  54000081  b.ne      +0x1e0
01d4  d280010a  mov       x10, #0x8
01d8  d280000b  mov       x11, #0x0
01dc  f82a78cb  str       x11, [x6, x10, lsl #3]
01e0  d280012a  mov       x10, #0x9
01e4  d280010b  mov       x11, #0x8
01e8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01ec  f82a78cb  str       x11, [x6, x10, lsl #3]
01f0  d28000ea  mov       x10, #0x7
01f4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01f8  d280006b  mov       x11, #0x3
01fc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0200  eb0b015f  cmp       x10, x11
0204  9a9f27ea  cset      x10, lo
0208  d280000b  mov       x11, #0x0
020c  eb0b015f  cmp       x10, x11
0210  9a9f17ea  cset      x10, eq
0214  d280012c  mov       x12, #0x9
0218  f86c78cc  ldr       x12, [x6, x12, lsl #3]
021c  cb0c002b  sub       x11, x1, x12
0220  d28000ec  mov       x12, #0x7
0224  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0228  eb0c017f  cmp       x11, x12
022c  9a9f27eb  cset      x11, lo
0230  d280000c  mov       x12, #0x0
0234  eb0c017f  cmp       x11, x12
0238  9a9f17eb  cset      x11, eq
023c  8b0b014a  add       x10, x10, x11
0240  d280004b  mov       x11, #0x2
0244  eb0b015f  cmp       x10, x11
0248  54000c41  b.ne      +0x3d0
024c  d280014a  mov       x10, #0xa
0250  d280012b  mov       x11, #0x9
0254  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0258  d28000ec  mov       x12, #0x7
025c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0260  8b0c016b  add       x11, x11, x12
0264  f82a78cb  str       x11, [x6, x10, lsl #3]
0268  d280012a  mov       x10, #0x9
026c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0270  d280000b  mov       x11, #0x0
0274  eb0b015f  cmp       x10, x11
0278  9a9f17ea  cset      x10, eq
027c  d280000b  mov       x11, #0x0
0280  eb0b015f  cmp       x10, x11
0284  9a9f17ea  cset      x10, eq
0288  d280000b  mov       x11, #0x0
028c  d280006c  mov       x12, #0x3
0290  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0294  eb0c017f  cmp       x11, x12
0298  9a9f27eb  cset      x11, lo
029c  8b0b014a  add       x10, x10, x11
02a0  d280004b  mov       x11, #0x2
02a4  eb0b015f  cmp       x10, x11
02a8  9a9f17ea  cset      x10, eq
02ac  b400042a  cbz       x10, +0x330
02b0  d280000a  mov       x10, #0x0
02b4  d280006b  mov       x11, #0x3
02b8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02bc  8b0b014a  add       x10, x10, x11
02c0  d100014f  sub       x15, x10, #0x0
02c4  d2800002  mov       x2, #0x0
02c8  d280012b  mov       x11, #0x9
02cc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02d0  8b0b0003  add       x3, x0, x11
02d4  d280012a  mov       x10, #0x9
02d8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02dc  d280006b  mov       x11, #0x3
02e0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02e4  8b0b014a  add       x10, x10, x11
02e8  d280012b  mov       x11, #0x9
02ec  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02f0  cb0b0144  sub       x4, x10, x11
02f4  d280006a  mov       x10, #0x3
02f8  f86a78c7  ldr       x7, [x6, x10, lsl #3]
02fc  aa0003f3  mov       x19, x0
0300  aa0603f9  mov       x25, x6
0304  aa0f03e1  mov       x1, x15
0308  aa0203e5  mov       x5, x2
030c  aa0703e6  mov       x6, x7
0310  d63f03a0  blr       x29
0314  aa0003ea  mov       x10, x0
0318  aa1303e0  mov       x0, x19
031c  aa1903e6  mov       x6, x25
0320  aa0a03e2  mov       x2, x10
0324  d280016a  mov       x10, #0xb
0328  aa0203eb  mov       x11, x2
032c  f82a78c2  str       x2, [x6, x10, lsl #3]
0330  d280006a  mov       x10, #0x3
0334  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0338  d280014b  mov       x11, #0xa
033c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0340  d280012c  mov       x12, #0x9
0344  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0348  cb0c016b  sub       x11, x11, x12
034c  eb0b015f  cmp       x10, x11
0350  540002e2  b.hs      +0x3ac
0354  d280018a  mov       x10, #0xc
0358  d280004b  mov       x11, #0x2
035c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0360  f82a78cb  str       x11, [x6, x10, lsl #3]
0364  d280012a  mov       x10, #0x9
0368  f86a78ca  ldr       x10, [x6, x10, lsl #3]
036c  d280006b  mov       x11, #0x3
0370  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0374  8b0b014a  add       x10, x10, x11
0378  d280018b  mov       x11, #0xc
037c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0380  382a680b  strb      w11, [x0, x10]
0384  d280012a  mov       x10, #0x9
0388  f86a78ca  ldr       x10, [x6, x10, lsl #3]
038c  d280006b  mov       x11, #0x3
0390  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0394  9100056b  add       x11, x11, #0x1
0398  8b0b014a  add       x10, x10, x11
039c  d280012b  mov       x11, #0x9
03a0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03a4  cb0b0145  sub       x5, x10, x11
03a8  14000009  b         +0x3cc
03ac  d280012a  mov       x10, #0x9
03b0  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03b4  d280006b  mov       x11, #0x3
03b8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03bc  8b0b014a  add       x10, x10, x11
03c0  d280012b  mov       x11, #0x9
03c4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03c8  cb0b0145  sub       x5, x10, x11
03cc  14000003  b         +0x3d8
03d0  d280006a  mov       x10, #0x3
03d4  f86a78c5  ldr       x5, [x6, x10, lsl #3]
03d8  14000002  b         +0x3e0
03dc  d2800005  mov       x5, #0x0
03e0  14000002  b         +0x3e8
03e4  d2800005  mov       x5, #0x0
03e8  aa0503e0  mov       x0, x5
03ec  f94003f3  ldr       x19, [sp]
03f0  f94007f9  ldr       x25, [sp, #0x8]
03f4  f9400bfd  ldr       x29, [sp, #0x10]
03f8  f9400ffe  ldr       x30, [sp, #0x18]
03fc  910343ff  add       sp, sp, #0xd0
0400  d65f03c0  ret
0404  14000001  b         +0x408
0408  14000001  b         +0x40c
040c  d2800008  mov       x8, #0x0
0410  eb06011f  cmp       x8, x6
0414  540001e2  b.hs      +0x450
0418  8b0800aa  add       x10, x5, x8
041c  8b08004b  add       x11, x2, x8
0420  d280010c  mov       x12, #0x8
0424  cb0800cd  sub       x13, x6, x8
0428  eb0c01bf  cmp       x13, x12
042c  540000a3  b.lo      +0x440
0430  f86b680b  ldr       x11, [x0, x11]
0434  f82a686b  str       x11, [x3, x10]
0438  91002108  add       x8, x8, #0x8
043c  17fffff5  b         +0x410
0440  386b680b  ldrb      w11, [x0, x11]
0444  382a686b  strb      w11, [x3, x10]
0448  91000508  add       x8, x8, #0x1
044c  17fffff1  b         +0x410
0450  aa0603e0  mov       x0, x6
0454  d65f03c0  ret

vector_extend64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000019cc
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
0038  f90003f3  str       x19, [sp]
003c  f90007f9  str       x25, [sp, #0x8]
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  10001d9d  adr       x29, 0x100001d98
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
00d8  b400180a  cbz       x10, +0x3d8
00dc  d28000aa  mov       x10, #0x5
00e0  d280002b  mov       x11, #0x1
00e4  f82a78cb  str       x11, [x6, x10, lsl #3]
00e8  d280008b  mov       x11, #0x4
00ec  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f0  cb0b002a  sub       x10, x1, x11
00f4  d28000ab  mov       x11, #0x5
00f8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00fc  eb0b015f  cmp       x10, x11
0100  9a9f27ea  cset      x10, lo
0104  d280000b  mov       x11, #0x0
0108  eb0b015f  cmp       x10, x11
010c  54001621  b.ne      +0x3d0
0110  d28000ca  mov       x10, #0x6
0114  d280008b  mov       x11, #0x4
0118  f86b78cb  ldr       x11, [x6, x11, lsl #3]
011c  d28000ac  mov       x12, #0x5
0120  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0124  8b0c016b  add       x11, x11, x12
0128  f82a78cb  str       x11, [x6, x10, lsl #3]
012c  d28000ea  mov       x10, #0x7
0130  d280002b  mov       x11, #0x1
0134  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0138  9100056b  add       x11, x11, #0x1
013c  f82a78cb  str       x11, [x6, x10, lsl #3]
0140  d280010a  mov       x10, #0x8
0144  d28000cb  mov       x11, #0x6
0148  f86b78cb  ldr       x11, [x6, x11, lsl #3]
014c  f82a78cb  str       x11, [x6, x10, lsl #3]
0150  d280008a  mov       x10, #0x4
0154  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0158  d28000eb  mov       x11, #0x7
015c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0160  eb0b015f  cmp       x10, x11
0164  9a9f27ea  cset      x10, lo
0168  d280000b  mov       x11, #0x0
016c  eb0b015f  cmp       x10, x11
0170  9a9f17ea  cset      x10, eq
0174  d280000b  mov       x11, #0x0
0178  eb0b015f  cmp       x10, x11
017c  9a9f17ea  cset      x10, eq
0180  d280008b  mov       x11, #0x4
0184  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0188  d28000cc  mov       x12, #0x6
018c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0190  eb0c017f  cmp       x11, x12
0194  9a9f17eb  cset      x11, eq
0198  d280000c  mov       x12, #0x0
019c  eb0c017f  cmp       x11, x12
01a0  9a9f17eb  cset      x11, eq
01a4  8b0b014a  add       x10, x10, x11
01a8  d280004b  mov       x11, #0x2
01ac  eb0b015f  cmp       x10, x11
01b0  9a9f17ea  cset      x10, eq
01b4  d280000b  mov       x11, #0x0
01b8  eb0b015f  cmp       x10, x11
01bc  54000081  b.ne      +0x1cc
01c0  d280010a  mov       x10, #0x8
01c4  d280000b  mov       x11, #0x0
01c8  f82a78cb  str       x11, [x6, x10, lsl #3]
01cc  d280012a  mov       x10, #0x9
01d0  d280010b  mov       x11, #0x8
01d4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01d8  f82a78cb  str       x11, [x6, x10, lsl #3]
01dc  d28000ea  mov       x10, #0x7
01e0  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01e4  d280006b  mov       x11, #0x3
01e8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01ec  eb0b015f  cmp       x10, x11
01f0  9a9f27ea  cset      x10, lo
01f4  d280000b  mov       x11, #0x0
01f8  eb0b015f  cmp       x10, x11
01fc  9a9f17ea  cset      x10, eq
0200  d280012c  mov       x12, #0x9
0204  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0208  cb0c002b  sub       x11, x1, x12
020c  d28000ec  mov       x12, #0x7
0210  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0214  eb0c017f  cmp       x11, x12
0218  9a9f27eb  cset      x11, lo
021c  d280000c  mov       x12, #0x0
0220  eb0c017f  cmp       x11, x12
0224  9a9f17eb  cset      x11, eq
0228  8b0b014a  add       x10, x10, x11
022c  d280004b  mov       x11, #0x2
0230  eb0b015f  cmp       x10, x11
0234  54000c81  b.ne      +0x3c4
0238  d280014a  mov       x10, #0xa
023c  d280012b  mov       x11, #0x9
0240  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0244  d28000ec  mov       x12, #0x7
0248  f86c78cc  ldr       x12, [x6, x12, lsl #3]
024c  8b0c016b  add       x11, x11, x12
0250  f82a78cb  str       x11, [x6, x10, lsl #3]
0254  d280012a  mov       x10, #0x9
0258  f86a78ca  ldr       x10, [x6, x10, lsl #3]
025c  d280000b  mov       x11, #0x0
0260  eb0b015f  cmp       x10, x11
0264  9a9f17ea  cset      x10, eq
0268  d280000b  mov       x11, #0x0
026c  eb0b015f  cmp       x10, x11
0270  9a9f17ea  cset      x10, eq
0274  d280000b  mov       x11, #0x0
0278  d280006c  mov       x12, #0x3
027c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0280  eb0c017f  cmp       x11, x12
0284  9a9f27eb  cset      x11, lo
0288  8b0b014a  add       x10, x10, x11
028c  d280004b  mov       x11, #0x2
0290  eb0b015f  cmp       x10, x11
0294  9a9f17ea  cset      x10, eq
0298  b400046a  cbz       x10, +0x324
029c  d280000a  mov       x10, #0x0
02a0  d280006b  mov       x11, #0x3
02a4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02a8  8b0b014a  add       x10, x10, x11
02ac  d100014f  sub       x15, x10, #0x0
02b0  d2800002  mov       x2, #0x0
02b4  d280010b  mov       x11, #0x8
02b8  d280012c  mov       x12, #0x9
02bc  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02c0  9b0c7d6b  mul       x11, x11, x12
02c4  8b0b0003  add       x3, x0, x11
02c8  d280012a  mov       x10, #0x9
02cc  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02d0  d280006b  mov       x11, #0x3
02d4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02d8  8b0b014a  add       x10, x10, x11
02dc  d280012b  mov       x11, #0x9
02e0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02e4  cb0b0144  sub       x4, x10, x11
02e8  d280006a  mov       x10, #0x3
02ec  f86a78c7  ldr       x7, [x6, x10, lsl #3]
02f0  aa0003f3  mov       x19, x0
02f4  aa0603f9  mov       x25, x6
02f8  aa0f03e1  mov       x1, x15
02fc  aa0203e5  mov       x5, x2
0300  aa0703e6  mov       x6, x7
0304  d63f03a0  blr       x29
0308  aa0003ea  mov       x10, x0
030c  aa1303e0  mov       x0, x19
0310  aa1903e6  mov       x6, x25
0314  aa0a03e2  mov       x2, x10
0318  d280016a  mov       x10, #0xb
031c  aa0203eb  mov       x11, x2
0320  f82a78c2  str       x2, [x6, x10, lsl #3]
0324  d280006a  mov       x10, #0x3
0328  f86a78ca  ldr       x10, [x6, x10, lsl #3]
032c  d280014b  mov       x11, #0xa
0330  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0334  d280012c  mov       x12, #0x9
0338  f86c78cc  ldr       x12, [x6, x12, lsl #3]
033c  cb0c016b  sub       x11, x11, x12
0340  eb0b015f  cmp       x10, x11
0344  540002e2  b.hs      +0x3a0
0348  d280018a  mov       x10, #0xc
034c  d280004b  mov       x11, #0x2
0350  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0354  f82a78cb  str       x11, [x6, x10, lsl #3]
0358  d280012a  mov       x10, #0x9
035c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0360  d280006b  mov       x11, #0x3
0364  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0368  8b0b014a  add       x10, x10, x11
036c  d280018b  mov       x11, #0xc
0370  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0374  f82a780b  str       x11, [x0, x10, lsl #3]
0378  d280012a  mov       x10, #0x9
037c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0380  d280006b  mov       x11, #0x3
0384  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0388  9100056b  add       x11, x11, #0x1
038c  8b0b014a  add       x10, x10, x11
0390  d280012b  mov       x11, #0x9
0394  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0398  cb0b0145  sub       x5, x10, x11
039c  14000009  b         +0x3c0
03a0  d280012a  mov       x10, #0x9
03a4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03a8  d280006b  mov       x11, #0x3
03ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03b0  8b0b014a  add       x10, x10, x11
03b4  d280012b  mov       x11, #0x9
03b8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03bc  cb0b0145  sub       x5, x10, x11
03c0  14000003  b         +0x3cc
03c4  d280006a  mov       x10, #0x3
03c8  f86a78c5  ldr       x5, [x6, x10, lsl #3]
03cc  14000002  b         +0x3d4
03d0  d2800005  mov       x5, #0x0
03d4  14000002  b         +0x3dc
03d8  d2800005  mov       x5, #0x0
03dc  aa0503e0  mov       x0, x5
03e0  f94003f3  ldr       x19, [sp]
03e4  f94007f9  ldr       x25, [sp, #0x8]
03e8  f9400bfd  ldr       x29, [sp, #0x10]
03ec  f9400ffe  ldr       x30, [sp, #0x18]
03f0  910343ff  add       sp, sp, #0xd0
03f4  d65f03c0  ret
03f8  14000001  b         +0x3fc
03fc  14000001  b         +0x400
0400  d2800008  mov       x8, #0x0
0404  14000006  b         +0x41c
0408  8b0800aa  add       x10, x5, x8
040c  8b08004b  add       x11, x2, x8
0410  f86b780b  ldr       x11, [x0, x11, lsl #3]
0414  f82a786b  str       x11, [x3, x10, lsl #3]
0418  91000508  add       x8, x8, #0x1
041c  eb06011f  cmp       x8, x6
0420  54ffff43  b.lo      +0x408
0424  aa0603e0  mov       x0, x6
0428  d65f03c0  ret
