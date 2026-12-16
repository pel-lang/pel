bench_floor:
0000  d65f03c0  ret

arenas_take:
0000  aa0203e5  mov       x5, x2
0004  aa0103e4  mov       x4, x1
0008  d2800061  mov       x1, #0x3
000c  d2800002  mov       x2, #0x0
0010  f8627802  ldr       x2, [x0, x2, lsl #3]
0014  d2800043  mov       x3, #0x2
0018  f8637803  ldr       x3, [x0, x3, lsl #3]
001c  d10243ff  sub       sp, sp, #0x90
0020  f90003fd  str       x29, [sp]
0024  f90007fe  str       x30, [sp, #0x8]
0028  100007bd  adr       x29, 0x10000288c
002c  910183e7  add       x7, sp, #0x60
0030  d28000a8  mov       x8, #0x5
0034  d280000a  mov       x10, #0x0
0038  d280002b  mov       x11, #0x1
003c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0040  f82a78eb  str       x11, [x7, x10, lsl #3]
0044  d280002a  mov       x10, #0x1
0048  f82a78e4  str       x4, [x7, x10, lsl #3]
004c  d280004a  mov       x10, #0x2
0050  f82a78e5  str       x5, [x7, x10, lsl #3]
0054  d280006a  mov       x10, #0x3
0058  d280002b  mov       x11, #0x1
005c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0060  f82a78eb  str       x11, [x7, x10, lsl #3]
0064  d280004a  mov       x10, #0x2
0068  f86a78ea  ldr       x10, [x7, x10, lsl #3]
006c  d280002b  mov       x11, #0x1
0070  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0074  eb0b015f  cmp       x10, x11
0078  9a9f27ea  cset      x10, lo
007c  d280000b  mov       x11, #0x0
0080  eb0b015f  cmp       x10, x11
0084  9a9f17ea  cset      x10, eq
0088  d280004b  mov       x11, #0x2
008c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0090  d280006c  mov       x12, #0x3
0094  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0098  cb0c016b  sub       x11, x11, x12
009c  d280004c  mov       x12, #0x2
00a0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00a4  eb0c017f  cmp       x11, x12
00a8  9a9f27eb  cset      x11, lo
00ac  d280000c  mov       x12, #0x0
00b0  eb0c017f  cmp       x11, x12
00b4  9a9f17eb  cset      x11, eq
00b8  8b0b014a  add       x10, x10, x11
00bc  d280004b  mov       x11, #0x2
00c0  eb0b015f  cmp       x10, x11
00c4  54000201  b.ne      +0x104
00c8  d280008a  mov       x10, #0x4
00cc  d280006b  mov       x11, #0x3
00d0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00d4  d280004c  mov       x12, #0x2
00d8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00dc  8b0c016b  add       x11, x11, x12
00e0  f82a78eb  str       x11, [x7, x10, lsl #3]
00e4  d280002a  mov       x10, #0x1
00e8  d280008b  mov       x11, #0x4
00ec  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00f0  f82a780b  str       x11, [x0, x10, lsl #3]
00f4  d280002a  mov       x10, #0x1
00f8  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00fc  91000546  add       x6, x10, #0x1
0100  14000002  b         +0x108
0104  d2800006  mov       x6, #0x0
0108  aa0603e0  mov       x0, x6
010c  f94003fd  ldr       x29, [sp]
0110  f94007fe  ldr       x30, [sp, #0x8]
0114  910243ff  add       sp, sp, #0x90
0118  d65f03c0  ret

arenas_grow:
0000  aa0303e6  mov       x6, x3
0004  aa0203e5  mov       x5, x2
0008  aa0103e4  mov       x4, x1
000c  d2800061  mov       x1, #0x3
0010  d2800002  mov       x2, #0x0
0014  f8627802  ldr       x2, [x0, x2, lsl #3]
0018  d2800043  mov       x3, #0x2
001c  f8637803  ldr       x3, [x0, x3, lsl #3]
0020  d102c3ff  sub       sp, sp, #0xb0
0024  f90003fd  str       x29, [sp]
0028  f90007fe  str       x30, [sp, #0x8]
002c  10000e9d  adr       x29, 0x100001aac
0030  910183e8  add       x8, sp, #0x60
0034  d2800129  mov       x9, #0x9
0038  d280000a  mov       x10, #0x0
003c  f82a7904  str       x4, [x8, x10, lsl #3]
0040  d280002a  mov       x10, #0x1
0044  f82a7905  str       x5, [x8, x10, lsl #3]
0048  d280004a  mov       x10, #0x2
004c  d280002b  mov       x11, #0x1
0050  f86b780b  ldr       x11, [x0, x11, lsl #3]
0054  f82a790b  str       x11, [x8, x10, lsl #3]
0058  d280002a  mov       x10, #0x1
005c  f86a790a  ldr       x10, [x8, x10, lsl #3]
0060  d280000b  mov       x11, #0x0
0064  f86b790b  ldr       x11, [x8, x11, lsl #3]
0068  eb0b015f  cmp       x10, x11
006c  9a9f27ea  cset      x10, lo
0070  d280000b  mov       x11, #0x0
0074  eb0b015f  cmp       x10, x11
0078  9a9f17ea  cset      x10, eq
007c  d280004b  mov       x11, #0x2
0080  f86b780b  ldr       x11, [x0, x11, lsl #3]
0084  d280004c  mov       x12, #0x2
0088  f86c790c  ldr       x12, [x8, x12, lsl #3]
008c  cb0c016b  sub       x11, x11, x12
0090  d280002c  mov       x12, #0x1
0094  f86c790c  ldr       x12, [x8, x12, lsl #3]
0098  eb0c017f  cmp       x11, x12
009c  9a9f27eb  cset      x11, lo
00a0  d280000c  mov       x12, #0x0
00a4  eb0c017f  cmp       x11, x12
00a8  9a9f17eb  cset      x11, eq
00ac  8b0b014a  add       x10, x10, x11
00b0  d280004b  mov       x11, #0x2
00b4  eb0b015f  cmp       x10, x11
00b8  54000961  b.ne      +0x1e4
00bc  d280006a  mov       x10, #0x3
00c0  d280004b  mov       x11, #0x2
00c4  f86b790b  ldr       x11, [x8, x11, lsl #3]
00c8  d280002c  mov       x12, #0x1
00cc  f86c790c  ldr       x12, [x8, x12, lsl #3]
00d0  8b0c016b  add       x11, x11, x12
00d4  f82a790b  str       x11, [x8, x10, lsl #3]
00d8  d280002a  mov       x10, #0x1
00dc  d280006b  mov       x11, #0x3
00e0  f86b790b  ldr       x11, [x8, x11, lsl #3]
00e4  f82a780b  str       x11, [x0, x10, lsl #3]
00e8  d280008a  mov       x10, #0x4
00ec  d280000b  mov       x11, #0x0
00f0  f86b790b  ldr       x11, [x8, x11, lsl #3]
00f4  f82a790b  str       x11, [x8, x10, lsl #3]
00f8  d28000aa  mov       x10, #0x5
00fc  d280004b  mov       x11, #0x2
0100  f86b790b  ldr       x11, [x8, x11, lsl #3]
0104  f82a790b  str       x11, [x8, x10, lsl #3]
0108  d28000ca  mov       x10, #0x6
010c  d280006b  mov       x11, #0x3
0110  f86b790b  ldr       x11, [x8, x11, lsl #3]
0114  f82a790b  str       x11, [x8, x10, lsl #3]
0118  d28000ea  mov       x10, #0x7
011c  aa0603eb  mov       x11, x6
0120  f82a7906  str       x6, [x8, x10, lsl #3]
0124  d280004a  mov       x10, #0x2
0128  f86a780a  ldr       x10, [x0, x10, lsl #3]
012c  d28000ab  mov       x11, #0x5
0130  f86b790b  ldr       x11, [x8, x11, lsl #3]
0134  cb0b014a  sub       x10, x10, x11
0138  d28000eb  mov       x11, #0x7
013c  f86b790b  ldr       x11, [x8, x11, lsl #3]
0140  eb0b015f  cmp       x10, x11
0144  9a9f27ea  cset      x10, lo
0148  d280000b  mov       x11, #0x0
014c  eb0b015f  cmp       x10, x11
0150  540003e1  b.ne      +0x1cc
0154  d28000ca  mov       x10, #0x6
0158  f86a790a  ldr       x10, [x8, x10, lsl #3]
015c  d28000ab  mov       x11, #0x5
0160  f86b790b  ldr       x11, [x8, x11, lsl #3]
0164  cb0b014a  sub       x10, x10, x11
0168  d28000eb  mov       x11, #0x7
016c  f86b790b  ldr       x11, [x8, x11, lsl #3]
0170  eb0b015f  cmp       x10, x11
0174  54000202  b.hs      +0x1b4
0178  d280010a  mov       x10, #0x8
017c  d28000ab  mov       x11, #0x5
0180  f86b790b  ldr       x11, [x8, x11, lsl #3]
0184  d28000ec  mov       x12, #0x7
0188  f86c790c  ldr       x12, [x8, x12, lsl #3]
018c  8b0c016b  add       x11, x11, x12
0190  f82a790b  str       x11, [x8, x10, lsl #3]
0194  d28000ca  mov       x10, #0x6
0198  d280010b  mov       x11, #0x8
019c  f86b790b  ldr       x11, [x8, x11, lsl #3]
01a0  f82a790b  str       x11, [x8, x10, lsl #3]
01a4  d280002a  mov       x10, #0x1
01a8  d280010b  mov       x11, #0x8
01ac  f86b790b  ldr       x11, [x8, x11, lsl #3]
01b0  f82a780b  str       x11, [x0, x10, lsl #3]
01b4  d28000ca  mov       x10, #0x6
01b8  f86a790a  ldr       x10, [x8, x10, lsl #3]
01bc  d28000ab  mov       x11, #0x5
01c0  f86b790b  ldr       x11, [x8, x11, lsl #3]
01c4  cb0b0147  sub       x7, x10, x11
01c8  14000006  b         +0x1e0
01cc  d28000ca  mov       x10, #0x6
01d0  f86a790a  ldr       x10, [x8, x10, lsl #3]
01d4  d28000ab  mov       x11, #0x5
01d8  f86b790b  ldr       x11, [x8, x11, lsl #3]
01dc  cb0b0147  sub       x7, x10, x11
01e0  14000002  b         +0x1e8
01e4  d2800007  mov       x7, #0x0
01e8  aa0703e0  mov       x0, x7
01ec  f94003fd  ldr       x29, [sp]
01f0  f94007fe  ldr       x30, [sp, #0x8]
01f4  9102c3ff  add       sp, sp, #0xb0
01f8  d65f03c0  ret

arenas_release_pair:
0000  aa0103e4  mov       x4, x1
0004  d2800061  mov       x1, #0x3
0008  d2800002  mov       x2, #0x0
000c  f8627802  ldr       x2, [x0, x2, lsl #3]
0010  d2800043  mov       x3, #0x2
0014  f8637803  ldr       x3, [x0, x3, lsl #3]
0018  d102c3ff  sub       sp, sp, #0xb0
001c  f90003fd  str       x29, [sp]
0020  f90007fe  str       x30, [sp, #0x8]
0024  10000d9d  adr       x29, 0x100001c84
0028  910183e6  add       x6, sp, #0x60
002c  d2800127  mov       x7, #0x9
0030  d280000a  mov       x10, #0x0
0034  d280000b  mov       x11, #0x0
0038  f82a78cb  str       x11, [x6, x10, lsl #3]
003c  d280002a  mov       x10, #0x1
0040  f82a78c4  str       x4, [x6, x10, lsl #3]
0044  d280004a  mov       x10, #0x2
0048  d280002b  mov       x11, #0x1
004c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0050  f82a78cb  str       x11, [x6, x10, lsl #3]
0054  d280004a  mov       x10, #0x2
0058  f86a780a  ldr       x10, [x0, x10, lsl #3]
005c  d280004b  mov       x11, #0x2
0060  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0064  cb0b014a  sub       x10, x10, x11
0068  d280002b  mov       x11, #0x1
006c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0070  eb0b015f  cmp       x10, x11
0074  9a9f27ea  cset      x10, lo
0078  d280000b  mov       x11, #0x0
007c  eb0b015f  cmp       x10, x11
0080  540009e1  b.ne      +0x1bc
0084  d280006a  mov       x10, #0x3
0088  d280004b  mov       x11, #0x2
008c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0090  d280002c  mov       x12, #0x1
0094  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0098  8b0c016b  add       x11, x11, x12
009c  f82a78cb  str       x11, [x6, x10, lsl #3]
00a0  d280002a  mov       x10, #0x1
00a4  d280006b  mov       x11, #0x3
00a8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00ac  f82a780b  str       x11, [x0, x10, lsl #3]
00b0  d280008a  mov       x10, #0x4
00b4  d280002b  mov       x11, #0x1
00b8  f82a78cb  str       x11, [x6, x10, lsl #3]
00bc  d28000aa  mov       x10, #0x5
00c0  d280002b  mov       x11, #0x1
00c4  f82a78cb  str       x11, [x6, x10, lsl #3]
00c8  d28000ca  mov       x10, #0x6
00cc  d280002b  mov       x11, #0x1
00d0  f86b780b  ldr       x11, [x0, x11, lsl #3]
00d4  f82a78cb  str       x11, [x6, x10, lsl #3]
00d8  d280004a  mov       x10, #0x2
00dc  f86a780a  ldr       x10, [x0, x10, lsl #3]
00e0  d28000cb  mov       x11, #0x6
00e4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00e8  cb0b014a  sub       x10, x10, x11
00ec  d28000ab  mov       x11, #0x5
00f0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f4  eb0b015f  cmp       x10, x11
00f8  9a9f27ea  cset      x10, lo
00fc  d280000b  mov       x11, #0x0
0100  eb0b015f  cmp       x10, x11
0104  9a9f17ea  cset      x10, eq
0108  b40004ea  cbz       x10, +0x1a4
010c  d28000ea  mov       x10, #0x7
0110  d28000cb  mov       x11, #0x6
0114  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0118  d28000ac  mov       x12, #0x5
011c  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0120  8b0c016b  add       x11, x11, x12
0124  f82a78cb  str       x11, [x6, x10, lsl #3]
0128  d280002a  mov       x10, #0x1
012c  d28000eb  mov       x11, #0x7
0130  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0134  f82a780b  str       x11, [x0, x10, lsl #3]
0138  d280010a  mov       x10, #0x8
013c  d280006b  mov       x11, #0x3
0140  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0144  d280004c  mov       x12, #0x2
0148  f86c78cc  ldr       x12, [x6, x12, lsl #3]
014c  cb0c016b  sub       x11, x11, x12
0150  d28000cc  mov       x12, #0x6
0154  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0158  d280008d  mov       x13, #0x4
015c  f86d78cd  ldr       x13, [x6, x13, lsl #3]
0160  8b0d018c  add       x12, x12, x13
0164  d28000cd  mov       x13, #0x6
0168  f86d78cd  ldr       x13, [x6, x13, lsl #3]
016c  cb0d018c  sub       x12, x12, x13
0170  8b0c016b  add       x11, x11, x12
0174  f82a78cb  str       x11, [x6, x10, lsl #3]
0178  d280002a  mov       x10, #0x1
017c  d28000cb  mov       x11, #0x6
0180  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0184  f82a780b  str       x11, [x0, x10, lsl #3]
0188  d280002a  mov       x10, #0x1
018c  d280004b  mov       x11, #0x2
0190  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0194  f82a780b  str       x11, [x0, x10, lsl #3]
0198  d280010a  mov       x10, #0x8
019c  f86a78c5  ldr       x5, [x6, x10, lsl #3]
01a0  14000006  b         +0x1b8
01a4  d280002a  mov       x10, #0x1
01a8  d280004b  mov       x11, #0x2
01ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01b0  f82a780b  str       x11, [x0, x10, lsl #3]
01b4  d2800005  mov       x5, #0x0
01b8  14000002  b         +0x1c0
01bc  d2800005  mov       x5, #0x0
01c0  aa0503e0  mov       x0, x5
01c4  f94003fd  ldr       x29, [sp]
01c8  f94007fe  ldr       x30, [sp, #0x8]
01cc  9102c3ff  add       sp, sp, #0xb0
01d0  d65f03c0  ret

arenas_rollback:
0000  aa0103e4  mov       x4, x1
0004  d2800061  mov       x1, #0x3
0008  d2800002  mov       x2, #0x0
000c  f8627802  ldr       x2, [x0, x2, lsl #3]
0010  d2800043  mov       x3, #0x2
0014  f8637803  ldr       x3, [x0, x3, lsl #3]
0018  d10283ff  sub       sp, sp, #0xa0
001c  f90003fd  str       x29, [sp]
0020  f90007fe  str       x30, [sp, #0x8]
0024  100007fd  adr       x29, 0x100002770
0028  910183e6  add       x6, sp, #0x60
002c  d28000e7  mov       x7, #0x7
0030  d280000a  mov       x10, #0x0
0034  d280002b  mov       x11, #0x1
0038  f86b780b  ldr       x11, [x0, x11, lsl #3]
003c  f82a78cb  str       x11, [x6, x10, lsl #3]
0040  d280002a  mov       x10, #0x1
0044  d280000b  mov       x11, #0x0
0048  f82a78cb  str       x11, [x6, x10, lsl #3]
004c  d280004a  mov       x10, #0x2
0050  f82a78c4  str       x4, [x6, x10, lsl #3]
0054  d280006a  mov       x10, #0x3
0058  d280002b  mov       x11, #0x1
005c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0060  f82a78cb  str       x11, [x6, x10, lsl #3]
0064  d280004a  mov       x10, #0x2
0068  f86a780a  ldr       x10, [x0, x10, lsl #3]
006c  d280006b  mov       x11, #0x3
0070  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0074  cb0b014a  sub       x10, x10, x11
0078  d280004b  mov       x11, #0x2
007c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0080  eb0b015f  cmp       x10, x11
0084  9a9f27ea  cset      x10, lo
0088  d280000b  mov       x11, #0x0
008c  eb0b015f  cmp       x10, x11
0090  540003c1  b.ne      +0x108
0094  d280008a  mov       x10, #0x4
0098  d280006b  mov       x11, #0x3
009c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00a0  d280004c  mov       x12, #0x2
00a4  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00a8  8b0c016b  add       x11, x11, x12
00ac  f82a78cb  str       x11, [x6, x10, lsl #3]
00b0  d280002a  mov       x10, #0x1
00b4  d280008b  mov       x11, #0x4
00b8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00bc  f82a780b  str       x11, [x0, x10, lsl #3]
00c0  d28000aa  mov       x10, #0x5
00c4  d280008b  mov       x11, #0x4
00c8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00cc  d280006c  mov       x12, #0x3
00d0  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00d4  cb0c016b  sub       x11, x11, x12
00d8  f82a78cb  str       x11, [x6, x10, lsl #3]
00dc  d28000ca  mov       x10, #0x6
00e0  d280002b  mov       x11, #0x1
00e4  f86b780b  ldr       x11, [x0, x11, lsl #3]
00e8  f82a78cb  str       x11, [x6, x10, lsl #3]
00ec  d280002a  mov       x10, #0x1
00f0  d280000b  mov       x11, #0x0
00f4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f8  f82a780b  str       x11, [x0, x10, lsl #3]
00fc  d28000ca  mov       x10, #0x6
0100  f86a78c5  ldr       x5, [x6, x10, lsl #3]
0104  14000002  b         +0x10c
0108  d2800005  mov       x5, #0x0
010c  aa0503e0  mov       x0, x5
0110  f94003fd  ldr       x29, [sp]
0114  f94007fe  ldr       x30, [sp, #0x8]
0118  910283ff  add       sp, sp, #0xa0
011c  d65f03c0  ret

arenas_relocate:
0000  aa0203e5  mov       x5, x2
0004  aa0103e4  mov       x4, x1
0008  d2800061  mov       x1, #0x3
000c  d2800002  mov       x2, #0x0
0010  f8627802  ldr       x2, [x0, x2, lsl #3]
0014  d2800043  mov       x3, #0x2
0018  f8637803  ldr       x3, [x0, x3, lsl #3]
001c  d103c3ff  sub       sp, sp, #0xf0
0020  f90003f3  str       x19, [sp]
0024  f90007f4  str       x20, [sp, #0x8]
0028  f9000bfa  str       x26, [sp, #0x10]
002c  f9000ffd  str       x29, [sp, #0x18]
0030  f90013fe  str       x30, [sp, #0x20]
0034  1000229d  adr       x29, 0x100002114
0038  910183e7  add       x7, sp, #0x60
003c  d280000a  mov       x10, #0x0
0040  f82a78e4  str       x4, [x7, x10, lsl #3]
0044  d280002a  mov       x10, #0x1
0048  f82a78e5  str       x5, [x7, x10, lsl #3]
004c  d280004a  mov       x10, #0x2
0050  d280000b  mov       x11, #0x0
0054  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0058  f82a78eb  str       x11, [x7, x10, lsl #3]
005c  d280006a  mov       x10, #0x3
0060  d280000b  mov       x11, #0x0
0064  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0068  f82a78eb  str       x11, [x7, x10, lsl #3]
006c  d280008a  mov       x10, #0x4
0070  d280002b  mov       x11, #0x1
0074  f86b780b  ldr       x11, [x0, x11, lsl #3]
0078  f82a78eb  str       x11, [x7, x10, lsl #3]
007c  d280006a  mov       x10, #0x3
0080  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0084  d280004b  mov       x11, #0x2
0088  f86b78eb  ldr       x11, [x7, x11, lsl #3]
008c  eb0b015f  cmp       x10, x11
0090  9a9f27ea  cset      x10, lo
0094  d280000b  mov       x11, #0x0
0098  eb0b015f  cmp       x10, x11
009c  9a9f17ea  cset      x10, eq
00a0  d280004b  mov       x11, #0x2
00a4  f86b780b  ldr       x11, [x0, x11, lsl #3]
00a8  d280008c  mov       x12, #0x4
00ac  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00b0  cb0c016b  sub       x11, x11, x12
00b4  d280006c  mov       x12, #0x3
00b8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00bc  eb0c017f  cmp       x11, x12
00c0  9a9f27eb  cset      x11, lo
00c4  d280000c  mov       x12, #0x0
00c8  eb0c017f  cmp       x11, x12
00cc  9a9f17eb  cset      x11, eq
00d0  8b0b014a  add       x10, x10, x11
00d4  d280004b  mov       x11, #0x2
00d8  eb0b015f  cmp       x10, x11
00dc  54001c21  b.ne      +0x460
00e0  d28000aa  mov       x10, #0x5
00e4  d280008b  mov       x11, #0x4
00e8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00ec  d280006c  mov       x12, #0x3
00f0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00f4  8b0c016b  add       x11, x11, x12
00f8  f82a78eb  str       x11, [x7, x10, lsl #3]
00fc  d280002a  mov       x10, #0x1
0100  d28000ab  mov       x11, #0x5
0104  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0108  f82a780b  str       x11, [x0, x10, lsl #3]
010c  d28000ca  mov       x10, #0x6
0110  d280004b  mov       x11, #0x2
0114  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0118  f82a78eb  str       x11, [x7, x10, lsl #3]
011c  d28000ea  mov       x10, #0x7
0120  d280008b  mov       x11, #0x4
0124  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0128  f82a78eb  str       x11, [x7, x10, lsl #3]
012c  d280010a  mov       x10, #0x8
0130  d28000ab  mov       x11, #0x5
0134  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0138  f82a78eb  str       x11, [x7, x10, lsl #3]
013c  d280012a  mov       x10, #0x9
0140  d280002b  mov       x11, #0x1
0144  f82a78eb  str       x11, [x7, x10, lsl #3]
0148  d280014a  mov       x10, #0xa
014c  d280002b  mov       x11, #0x1
0150  f82a78eb  str       x11, [x7, x10, lsl #3]
0154  d280016a  mov       x10, #0xb
0158  d280002b  mov       x11, #0x1
015c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0160  f82a78eb  str       x11, [x7, x10, lsl #3]
0164  d280004a  mov       x10, #0x2
0168  f86a780a  ldr       x10, [x0, x10, lsl #3]
016c  d280016b  mov       x11, #0xb
0170  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0174  cb0b014a  sub       x10, x10, x11
0178  d280014b  mov       x11, #0xa
017c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0180  eb0b015f  cmp       x10, x11
0184  9a9f27ea  cset      x10, lo
0188  d280000b  mov       x11, #0x0
018c  eb0b015f  cmp       x10, x11
0190  9a9f17ea  cset      x10, eq
0194  b40015aa  cbz       x10, +0x448
0198  d280018a  mov       x10, #0xc
019c  d280016b  mov       x11, #0xb
01a0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01a4  d280014c  mov       x12, #0xa
01a8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
01ac  8b0c016b  add       x11, x11, x12
01b0  f82a78eb  str       x11, [x7, x10, lsl #3]
01b4  d280002a  mov       x10, #0x1
01b8  d280018b  mov       x11, #0xc
01bc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01c0  f82a780b  str       x11, [x0, x10, lsl #3]
01c4  d28001aa  mov       x10, #0xd
01c8  d280002b  mov       x11, #0x1
01cc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01d0  f82a78eb  str       x11, [x7, x10, lsl #3]
01d4  d28001ca  mov       x10, #0xe
01d8  d280002b  mov       x11, #0x1
01dc  f86b780b  ldr       x11, [x0, x11, lsl #3]
01e0  f82a78eb  str       x11, [x7, x10, lsl #3]
01e4  d280010a  mov       x10, #0x8
01e8  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01ec  d280002b  mov       x11, #0x1
01f0  f86b780b  ldr       x11, [x0, x11, lsl #3]
01f4  eb0b015f  cmp       x10, x11
01f8  540000a1  b.ne      +0x20c
01fc  d28001ca  mov       x10, #0xe
0200  d28000eb  mov       x11, #0x7
0204  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0208  f82a78eb  str       x11, [x7, x10, lsl #3]
020c  d28001ea  mov       x10, #0xf
0210  d28001cb  mov       x11, #0xe
0214  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0218  f82a78eb  str       x11, [x7, x10, lsl #3]
021c  d280010a  mov       x10, #0x8
0220  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0224  d28000eb  mov       x11, #0x7
0228  f86b78eb  ldr       x11, [x7, x11, lsl #3]
022c  cb0b014a  sub       x10, x10, x11
0230  d28001ab  mov       x11, #0xd
0234  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0238  eb0b015f  cmp       x10, x11
023c  9a9f27ea  cset      x10, lo
0240  d280000b  mov       x11, #0x0
0244  eb0b015f  cmp       x10, x11
0248  9a9f17ea  cset      x10, eq
024c  d280000b  mov       x11, #0x0
0250  eb0b015f  cmp       x10, x11
0254  9a9f17ea  cset      x10, eq
0258  d280004b  mov       x11, #0x2
025c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0260  d28001ec  mov       x12, #0xf
0264  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0268  cb0c016b  sub       x11, x11, x12
026c  d28001ac  mov       x12, #0xd
0270  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0274  eb0c017f  cmp       x11, x12
0278  9a9f27eb  cset      x11, lo
027c  d280000c  mov       x12, #0x0
0280  eb0c017f  cmp       x11, x12
0284  9a9f17eb  cset      x11, eq
0288  d280000c  mov       x12, #0x0
028c  eb0c017f  cmp       x11, x12
0290  9a9f17eb  cset      x11, eq
0294  8b0b014a  add       x10, x10, x11
0298  d280004b  mov       x11, #0x2
029c  eb0b015f  cmp       x10, x11
02a0  9a9f17ea  cset      x10, eq
02a4  d280000b  mov       x11, #0x0
02a8  eb0b015f  cmp       x10, x11
02ac  54000c21  b.ne      +0x430
02b0  d280010a  mov       x10, #0x8
02b4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02b8  d28000eb  mov       x11, #0x7
02bc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02c0  cb0b014a  sub       x10, x10, x11
02c4  d28001ab  mov       x11, #0xd
02c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02cc  eb0b015f  cmp       x10, x11
02d0  54000a42  b.hs      +0x418
02d4  d280020a  mov       x10, #0x10
02d8  d28001eb  mov       x11, #0xf
02dc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02e0  d28001ac  mov       x12, #0xd
02e4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02e8  8b0c016b  add       x11, x11, x12
02ec  f82a78eb  str       x11, [x7, x10, lsl #3]
02f0  d28001ea  mov       x10, #0xf
02f4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02f8  d28000eb  mov       x11, #0x7
02fc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0300  eb0b015f  cmp       x10, x11
0304  9a9f17ea  cset      x10, eq
0308  d280000b  mov       x11, #0x0
030c  eb0b015f  cmp       x10, x11
0310  9a9f17ea  cset      x10, eq
0314  d280000b  mov       x11, #0x0
0318  d28000cc  mov       x12, #0x6
031c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0320  eb0c017f  cmp       x11, x12
0324  9a9f27eb  cset      x11, lo
0328  8b0b014a  add       x10, x10, x11
032c  d280004b  mov       x11, #0x2
0330  eb0b015f  cmp       x10, x11
0334  9a9f17ea  cset      x10, eq
0338  b400058a  cbz       x10, +0x3e8
033c  d28000eb  mov       x11, #0x7
0340  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0344  8b0b004d  add       x13, x2, x11
0348  d28000ea  mov       x10, #0x7
034c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0350  d28000cb  mov       x11, #0x6
0354  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0358  8b0b014a  add       x10, x10, x11
035c  d28000eb  mov       x11, #0x7
0360  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0364  cb0b014e  sub       x14, x10, x11
0368  d280000f  mov       x15, #0x0
036c  d28001eb  mov       x11, #0xf
0370  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0374  8b0b0044  add       x4, x2, x11
0378  d28001ea  mov       x10, #0xf
037c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0380  d28000cb  mov       x11, #0x6
0384  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0388  8b0b014a  add       x10, x10, x11
038c  d28001eb  mov       x11, #0xf
0390  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0394  cb0b0145  sub       x5, x10, x11
0398  d28000ca  mov       x10, #0x6
039c  f86a78e8  ldr       x8, [x7, x10, lsl #3]
03a0  aa0003f3  mov       x19, x0
03a4  aa0103f4  mov       x20, x1
03a8  aa0703fa  mov       x26, x7
03ac  aa0d03e0  mov       x0, x13
03b0  aa0e03e1  mov       x1, x14
03b4  aa0f03e2  mov       x2, x15
03b8  aa0403e3  mov       x3, x4
03bc  aa0503e4  mov       x4, x5
03c0  aa0f03e5  mov       x5, x15
03c4  aa0803e6  mov       x6, x8
03c8  d63f03a0  blr       x29
03cc  aa0003ea  mov       x10, x0
03d0  aa1303e0  mov       x0, x19
03d4  aa1403e1  mov       x1, x20
03d8  aa1a03e7  mov       x7, x26
03dc  aa0a03e4  mov       x4, x10
03e0  d280022a  mov       x10, #0x11
03e4  f82a78e4  str       x4, [x7, x10, lsl #3]
03e8  d28000ea  mov       x10, #0x7
03ec  d28001eb  mov       x11, #0xf
03f0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03f4  f82a78eb  str       x11, [x7, x10, lsl #3]
03f8  d280010a  mov       x10, #0x8
03fc  d280020b  mov       x11, #0x10
0400  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0404  f82a78eb  str       x11, [x7, x10, lsl #3]
0408  d280002a  mov       x10, #0x1
040c  d280020b  mov       x11, #0x10
0410  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0414  f82a780b  str       x11, [x0, x10, lsl #3]
0418  d280010a  mov       x10, #0x8
041c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0420  d28000eb  mov       x11, #0x7
0424  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0428  cb0b0146  sub       x6, x10, x11
042c  14000006  b         +0x444
0430  d280010a  mov       x10, #0x8
0434  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0438  d28000eb  mov       x11, #0x7
043c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0440  cb0b0146  sub       x6, x10, x11
0444  14000006  b         +0x45c
0448  d280002a  mov       x10, #0x1
044c  d28000eb  mov       x11, #0x7
0450  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0454  f82a780b  str       x11, [x0, x10, lsl #3]
0458  d2800006  mov       x6, #0x0
045c  14000002  b         +0x464
0460  d2800006  mov       x6, #0x0
0464  aa0603e0  mov       x0, x6
0468  f94003f3  ldr       x19, [sp]
046c  f94007f4  ldr       x20, [sp, #0x8]
0470  f9400bfa  ldr       x26, [sp, #0x10]
0474  f9400ffd  ldr       x29, [sp, #0x18]
0478  f94013fe  ldr       x30, [sp, #0x20]
047c  9103c3ff  add       sp, sp, #0xf0
0480  d65f03c0  ret
0484  14000001  b         +0x488
0488  14000001  b         +0x48c
048c  d10183ff  sub       sp, sp, #0x60
0490  f90003fd  str       x29, [sp]
0494  f90007fe  str       x30, [sp, #0x8]
0498  1000021d  adr       x29, 0x100002168
049c  d2800008  mov       x8, #0x0
04a0  eb06011f  cmp       x8, x6
04a4  540000e2  b.hs      +0x4c0
04a8  8b0800aa  add       x10, x5, x8
04ac  8b08004b  add       x11, x2, x8
04b0  386b680b  ldrb      w11, [x0, x11]
04b4  382a686b  strb      w11, [x3, x10]
04b8  91000508  add       x8, x8, #0x1
04bc  17fffff9  b         +0x4a0
04c0  aa0603e7  mov       x7, x6
04c4  aa0703e0  mov       x0, x7
04c8  f94003fd  ldr       x29, [sp]
04cc  f94007fe  ldr       x30, [sp, #0x8]
04d0  910183ff  add       sp, sp, #0x60
04d4  d65f03c0  ret

arenas_relocate_words:
0000  aa0203e5  mov       x5, x2
0004  aa0103e4  mov       x4, x1
0008  d2800061  mov       x1, #0x3
000c  d2800002  mov       x2, #0x0
0010  f8627802  ldr       x2, [x0, x2, lsl #3]
0014  d2800043  mov       x3, #0x2
0018  f8637803  ldr       x3, [x0, x3, lsl #3]
001c  d103c3ff  sub       sp, sp, #0xf0
0020  f90003f3  str       x19, [sp]
0024  f90007f4  str       x20, [sp, #0x8]
0028  f9000bfa  str       x26, [sp, #0x10]
002c  f9000ffd  str       x29, [sp, #0x18]
0030  f90013fe  str       x30, [sp, #0x20]
0034  100022dd  adr       x29, 0x1000025fc
0038  910183e7  add       x7, sp, #0x60
003c  d280000a  mov       x10, #0x0
0040  f82a78e4  str       x4, [x7, x10, lsl #3]
0044  d280002a  mov       x10, #0x1
0048  f82a78e5  str       x5, [x7, x10, lsl #3]
004c  d280004a  mov       x10, #0x2
0050  d280000b  mov       x11, #0x0
0054  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0058  f82a78eb  str       x11, [x7, x10, lsl #3]
005c  d280006a  mov       x10, #0x3
0060  d280000b  mov       x11, #0x0
0064  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0068  f82a78eb  str       x11, [x7, x10, lsl #3]
006c  d280008a  mov       x10, #0x4
0070  d280002b  mov       x11, #0x1
0074  f86b780b  ldr       x11, [x0, x11, lsl #3]
0078  f82a78eb  str       x11, [x7, x10, lsl #3]
007c  d280006a  mov       x10, #0x3
0080  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0084  d280004b  mov       x11, #0x2
0088  f86b78eb  ldr       x11, [x7, x11, lsl #3]
008c  eb0b015f  cmp       x10, x11
0090  9a9f27ea  cset      x10, lo
0094  d280000b  mov       x11, #0x0
0098  eb0b015f  cmp       x10, x11
009c  9a9f17ea  cset      x10, eq
00a0  d280004b  mov       x11, #0x2
00a4  f86b780b  ldr       x11, [x0, x11, lsl #3]
00a8  d280008c  mov       x12, #0x4
00ac  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00b0  cb0c016b  sub       x11, x11, x12
00b4  d280006c  mov       x12, #0x3
00b8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00bc  eb0c017f  cmp       x11, x12
00c0  9a9f27eb  cset      x11, lo
00c4  d280000c  mov       x12, #0x0
00c8  eb0c017f  cmp       x11, x12
00cc  9a9f17eb  cset      x11, eq
00d0  8b0b014a  add       x10, x10, x11
00d4  d280004b  mov       x11, #0x2
00d8  eb0b015f  cmp       x10, x11
00dc  54001c61  b.ne      +0x468
00e0  d28000aa  mov       x10, #0x5
00e4  d280008b  mov       x11, #0x4
00e8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00ec  d280006c  mov       x12, #0x3
00f0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00f4  8b0c016b  add       x11, x11, x12
00f8  f82a78eb  str       x11, [x7, x10, lsl #3]
00fc  d280002a  mov       x10, #0x1
0100  d28000ab  mov       x11, #0x5
0104  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0108  f82a780b  str       x11, [x0, x10, lsl #3]
010c  d28000ca  mov       x10, #0x6
0110  d280004b  mov       x11, #0x2
0114  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0118  f82a78eb  str       x11, [x7, x10, lsl #3]
011c  d28000ea  mov       x10, #0x7
0120  d280008b  mov       x11, #0x4
0124  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0128  f82a78eb  str       x11, [x7, x10, lsl #3]
012c  d280010a  mov       x10, #0x8
0130  d28000ab  mov       x11, #0x5
0134  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0138  f82a78eb  str       x11, [x7, x10, lsl #3]
013c  d280012a  mov       x10, #0x9
0140  d280002b  mov       x11, #0x1
0144  f82a78eb  str       x11, [x7, x10, lsl #3]
0148  d280014a  mov       x10, #0xa
014c  d280002b  mov       x11, #0x1
0150  f82a78eb  str       x11, [x7, x10, lsl #3]
0154  d280016a  mov       x10, #0xb
0158  d280002b  mov       x11, #0x1
015c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0160  f82a78eb  str       x11, [x7, x10, lsl #3]
0164  d280004a  mov       x10, #0x2
0168  f86a780a  ldr       x10, [x0, x10, lsl #3]
016c  d280016b  mov       x11, #0xb
0170  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0174  cb0b014a  sub       x10, x10, x11
0178  d280014b  mov       x11, #0xa
017c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0180  eb0b015f  cmp       x10, x11
0184  9a9f27ea  cset      x10, lo
0188  d280000b  mov       x11, #0x0
018c  eb0b015f  cmp       x10, x11
0190  9a9f17ea  cset      x10, eq
0194  b40015ea  cbz       x10, +0x450
0198  d280018a  mov       x10, #0xc
019c  d280016b  mov       x11, #0xb
01a0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01a4  d280014c  mov       x12, #0xa
01a8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
01ac  8b0c016b  add       x11, x11, x12
01b0  f82a78eb  str       x11, [x7, x10, lsl #3]
01b4  d280002a  mov       x10, #0x1
01b8  d280018b  mov       x11, #0xc
01bc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01c0  f82a780b  str       x11, [x0, x10, lsl #3]
01c4  d28001aa  mov       x10, #0xd
01c8  d280002b  mov       x11, #0x1
01cc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01d0  f82a78eb  str       x11, [x7, x10, lsl #3]
01d4  d28001ca  mov       x10, #0xe
01d8  d280002b  mov       x11, #0x1
01dc  f86b780b  ldr       x11, [x0, x11, lsl #3]
01e0  f82a78eb  str       x11, [x7, x10, lsl #3]
01e4  d280010a  mov       x10, #0x8
01e8  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01ec  d280002b  mov       x11, #0x1
01f0  f86b780b  ldr       x11, [x0, x11, lsl #3]
01f4  eb0b015f  cmp       x10, x11
01f8  540000a1  b.ne      +0x20c
01fc  d28001ca  mov       x10, #0xe
0200  d28000eb  mov       x11, #0x7
0204  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0208  f82a78eb  str       x11, [x7, x10, lsl #3]
020c  d28001ea  mov       x10, #0xf
0210  d28001cb  mov       x11, #0xe
0214  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0218  f82a78eb  str       x11, [x7, x10, lsl #3]
021c  d280010a  mov       x10, #0x8
0220  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0224  d28000eb  mov       x11, #0x7
0228  f86b78eb  ldr       x11, [x7, x11, lsl #3]
022c  cb0b014a  sub       x10, x10, x11
0230  d28001ab  mov       x11, #0xd
0234  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0238  eb0b015f  cmp       x10, x11
023c  9a9f27ea  cset      x10, lo
0240  d280000b  mov       x11, #0x0
0244  eb0b015f  cmp       x10, x11
0248  9a9f17ea  cset      x10, eq
024c  d280000b  mov       x11, #0x0
0250  eb0b015f  cmp       x10, x11
0254  9a9f17ea  cset      x10, eq
0258  d280004b  mov       x11, #0x2
025c  f86b780b  ldr       x11, [x0, x11, lsl #3]
0260  d28001ec  mov       x12, #0xf
0264  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0268  cb0c016b  sub       x11, x11, x12
026c  d28001ac  mov       x12, #0xd
0270  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0274  eb0c017f  cmp       x11, x12
0278  9a9f27eb  cset      x11, lo
027c  d280000c  mov       x12, #0x0
0280  eb0c017f  cmp       x11, x12
0284  9a9f17eb  cset      x11, eq
0288  d280000c  mov       x12, #0x0
028c  eb0c017f  cmp       x11, x12
0290  9a9f17eb  cset      x11, eq
0294  8b0b014a  add       x10, x10, x11
0298  d280004b  mov       x11, #0x2
029c  eb0b015f  cmp       x10, x11
02a0  9a9f17ea  cset      x10, eq
02a4  d280000b  mov       x11, #0x0
02a8  eb0b015f  cmp       x10, x11
02ac  54000c61  b.ne      +0x438
02b0  d280010a  mov       x10, #0x8
02b4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02b8  d28000eb  mov       x11, #0x7
02bc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02c0  cb0b014a  sub       x10, x10, x11
02c4  d28001ab  mov       x11, #0xd
02c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02cc  eb0b015f  cmp       x10, x11
02d0  54000a82  b.hs      +0x420
02d4  d280020a  mov       x10, #0x10
02d8  d28001eb  mov       x11, #0xf
02dc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02e0  d28001ac  mov       x12, #0xd
02e4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02e8  8b0c016b  add       x11, x11, x12
02ec  f82a78eb  str       x11, [x7, x10, lsl #3]
02f0  d28001ea  mov       x10, #0xf
02f4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02f8  d28000eb  mov       x11, #0x7
02fc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0300  eb0b015f  cmp       x10, x11
0304  9a9f17ea  cset      x10, eq
0308  d280000b  mov       x11, #0x0
030c  eb0b015f  cmp       x10, x11
0310  9a9f17ea  cset      x10, eq
0314  d280000b  mov       x11, #0x0
0318  d28000cc  mov       x12, #0x6
031c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0320  eb0c017f  cmp       x11, x12
0324  9a9f27eb  cset      x11, lo
0328  8b0b014a  add       x10, x10, x11
032c  d280004b  mov       x11, #0x2
0330  eb0b015f  cmp       x10, x11
0334  9a9f17ea  cset      x10, eq
0338  b40005ca  cbz       x10, +0x3f0
033c  d28000ec  mov       x12, #0x7
0340  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0344  d37df18b  lsl       x11, x12, #3
0348  8b0b004d  add       x13, x2, x11
034c  d28000ea  mov       x10, #0x7
0350  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0354  d28000cb  mov       x11, #0x6
0358  f86b78eb  ldr       x11, [x7, x11, lsl #3]
035c  8b0b014a  add       x10, x10, x11
0360  d28000eb  mov       x11, #0x7
0364  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0368  cb0b014e  sub       x14, x10, x11
036c  d280000f  mov       x15, #0x0
0370  d28001ec  mov       x12, #0xf
0374  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0378  d37df18b  lsl       x11, x12, #3
037c  8b0b0044  add       x4, x2, x11
0380  d28001ea  mov       x10, #0xf
0384  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0388  d28000cb  mov       x11, #0x6
038c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0390  8b0b014a  add       x10, x10, x11
0394  d28001eb  mov       x11, #0xf
0398  f86b78eb  ldr       x11, [x7, x11, lsl #3]
039c  cb0b0145  sub       x5, x10, x11
03a0  d28000ca  mov       x10, #0x6
03a4  f86a78e8  ldr       x8, [x7, x10, lsl #3]
03a8  aa0003f3  mov       x19, x0
03ac  aa0103f4  mov       x20, x1
03b0  aa0703fa  mov       x26, x7
03b4  aa0d03e0  mov       x0, x13
03b8  aa0e03e1  mov       x1, x14
03bc  aa0f03e2  mov       x2, x15
03c0  aa0403e3  mov       x3, x4
03c4  aa0503e4  mov       x4, x5
03c8  aa0f03e5  mov       x5, x15
03cc  aa0803e6  mov       x6, x8
03d0  d63f03a0  blr       x29
03d4  aa0003ea  mov       x10, x0
03d8  aa1303e0  mov       x0, x19
03dc  aa1403e1  mov       x1, x20
03e0  aa1a03e7  mov       x7, x26
03e4  aa0a03e4  mov       x4, x10
03e8  d280022a  mov       x10, #0x11
03ec  f82a78e4  str       x4, [x7, x10, lsl #3]
03f0  d28000ea  mov       x10, #0x7
03f4  d28001eb  mov       x11, #0xf
03f8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03fc  f82a78eb  str       x11, [x7, x10, lsl #3]
0400  d280010a  mov       x10, #0x8
0404  d280020b  mov       x11, #0x10
0408  f86b78eb  ldr       x11, [x7, x11, lsl #3]
040c  f82a78eb  str       x11, [x7, x10, lsl #3]
0410  d280002a  mov       x10, #0x1
0414  d280020b  mov       x11, #0x10
0418  f86b78eb  ldr       x11, [x7, x11, lsl #3]
041c  f82a780b  str       x11, [x0, x10, lsl #3]
0420  d280010a  mov       x10, #0x8
0424  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0428  d28000eb  mov       x11, #0x7
042c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0430  cb0b0146  sub       x6, x10, x11
0434  14000006  b         +0x44c
0438  d280010a  mov       x10, #0x8
043c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0440  d28000eb  mov       x11, #0x7
0444  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0448  cb0b0146  sub       x6, x10, x11
044c  14000006  b         +0x464
0450  d280002a  mov       x10, #0x1
0454  d28000eb  mov       x11, #0x7
0458  f86b78eb  ldr       x11, [x7, x11, lsl #3]
045c  f82a780b  str       x11, [x0, x10, lsl #3]
0460  d2800006  mov       x6, #0x0
0464  14000002  b         +0x46c
0468  d2800006  mov       x6, #0x0
046c  aa0603e0  mov       x0, x6
0470  f94003f3  ldr       x19, [sp]
0474  f94007f4  ldr       x20, [sp, #0x8]
0478  f9400bfa  ldr       x26, [sp, #0x10]
047c  f9400ffd  ldr       x29, [sp, #0x18]
0480  f94013fe  ldr       x30, [sp, #0x20]
0484  9103c3ff  add       sp, sp, #0xf0
0488  d65f03c0  ret
048c  14000001  b         +0x490
0490  14000001  b         +0x494
0494  d10183ff  sub       sp, sp, #0x60
0498  f90003fd  str       x29, [sp]
049c  f90007fe  str       x30, [sp, #0x8]
04a0  1000021d  adr       x29, 0x100002650
04a4  d2800008  mov       x8, #0x0
04a8  eb06011f  cmp       x8, x6
04ac  540000e2  b.hs      +0x4c8
04b0  8b0800aa  add       x10, x5, x8
04b4  8b08004b  add       x11, x2, x8
04b8  f86b780b  ldr       x11, [x0, x11, lsl #3]
04bc  f82a786b  str       x11, [x3, x10, lsl #3]
04c0  91000508  add       x8, x8, #0x1
04c4  17fffff9  b         +0x4a8
04c8  aa0603e7  mov       x7, x6
04cc  aa0703e0  mov       x0, x7
04d0  f94003fd  ldr       x29, [sp]
04d4  f94007fe  ldr       x30, [sp, #0x8]
04d8  910183ff  add       sp, sp, #0x60
04dc  d65f03c0  ret
