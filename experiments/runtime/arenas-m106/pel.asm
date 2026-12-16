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
001c  d10183ff  sub       sp, sp, #0x60
0020  f90003fd  str       x29, [sp]
0024  f90007fe  str       x30, [sp, #0x8]
0028  1000043d  adr       x29, 0x10000253c
002c  d280002a  mov       x10, #0x1
0030  f86a7807  ldr       x7, [x0, x10, lsl #3]
0034  d280002a  mov       x10, #0x1
0038  f86a7808  ldr       x8, [x0, x10, lsl #3]
003c  eb0400bf  cmp       x5, x4
0040  9a9f27ea  cset      x10, lo
0044  d280000b  mov       x11, #0x0
0048  eb0b015f  cmp       x10, x11
004c  9a9f17ea  cset      x10, eq
0050  d280004b  mov       x11, #0x2
0054  f86b780b  ldr       x11, [x0, x11, lsl #3]
0058  cb08016b  sub       x11, x11, x8
005c  eb05017f  cmp       x11, x5
0060  9a9f27eb  cset      x11, lo
0064  d280000c  mov       x12, #0x0
0068  eb0c017f  cmp       x11, x12
006c  9a9f17eb  cset      x11, eq
0070  8b0b014a  add       x10, x10, x11
0074  d280004b  mov       x11, #0x2
0078  eb0b015f  cmp       x10, x11
007c  540000c1  b.ne      +0x94
0080  8b050109  add       x9, x8, x5
0084  d280002a  mov       x10, #0x1
0088  f82a7809  str       x9, [x0, x10, lsl #3]
008c  91000486  add       x6, x4, #0x1
0090  14000002  b         +0x98
0094  d2800006  mov       x6, #0x0
0098  aa0603e0  mov       x0, x6
009c  f94003fd  ldr       x29, [sp]
00a0  f94007fe  ldr       x30, [sp, #0x8]
00a4  910183ff  add       sp, sp, #0x60
00a8  d65f03c0  ret

arenas_grow:
0000  aa0303e6  mov       x6, x3
0004  aa0203e5  mov       x5, x2
0008  aa0103e4  mov       x4, x1
000c  d2800061  mov       x1, #0x3
0010  d2800002  mov       x2, #0x0
0014  f8627802  ldr       x2, [x0, x2, lsl #3]
0018  d2800043  mov       x3, #0x2
001c  f8637803  ldr       x3, [x0, x3, lsl #3]
0020  d10183ff  sub       sp, sp, #0x60
0024  f90003f3  str       x19, [sp]
0028  f90007f4  str       x20, [sp, #0x8]
002c  f9000bf5  str       x21, [sp, #0x10]
0030  f9000ff6  str       x22, [sp, #0x18]
0034  f90013fd  str       x29, [sp, #0x20]
0038  f90017fe  str       x30, [sp, #0x28]
003c  1000069d  adr       x29, 0x1000019bc
0040  d280002a  mov       x10, #0x1
0044  f86a7808  ldr       x8, [x0, x10, lsl #3]
0048  eb0400bf  cmp       x5, x4
004c  9a9f27ea  cset      x10, lo
0050  d280000b  mov       x11, #0x0
0054  eb0b015f  cmp       x10, x11
0058  9a9f17ea  cset      x10, eq
005c  d280004b  mov       x11, #0x2
0060  f86b780b  ldr       x11, [x0, x11, lsl #3]
0064  cb08016b  sub       x11, x11, x8
0068  eb05017f  cmp       x11, x5
006c  9a9f27eb  cset      x11, lo
0070  d280000c  mov       x12, #0x0
0074  eb0c017f  cmp       x11, x12
0078  9a9f17eb  cset      x11, eq
007c  8b0b014a  add       x10, x10, x11
0080  d280004b  mov       x11, #0x2
0084  eb0b015f  cmp       x10, x11
0088  540002e1  b.ne      +0xe4
008c  8b050109  add       x9, x8, x5
0090  d280002a  mov       x10, #0x1
0094  f82a7809  str       x9, [x0, x10, lsl #3]
0098  aa0403f3  mov       x19, x4
009c  aa0803f4  mov       x20, x8
00a0  aa0903f5  mov       x21, x9
00a4  d280004a  mov       x10, #0x2
00a8  f86a780a  ldr       x10, [x0, x10, lsl #3]
00ac  cb14014a  sub       x10, x10, x20
00b0  eb06015f  cmp       x10, x6
00b4  54000143  b.lo      +0xdc
00b8  cb1402aa  sub       x10, x21, x20
00bc  eb06015f  cmp       x10, x6
00c0  540000a2  b.hs      +0xd4
00c4  8b060296  add       x22, x20, x6
00c8  aa1603f5  mov       x21, x22
00cc  d280002a  mov       x10, #0x1
00d0  f82a7816  str       x22, [x0, x10, lsl #3]
00d4  cb1402a7  sub       x7, x21, x20
00d8  14000002  b         +0xe0
00dc  cb1402a7  sub       x7, x21, x20
00e0  14000002  b         +0xe8
00e4  d2800007  mov       x7, #0x0
00e8  aa0703e0  mov       x0, x7
00ec  f94003f3  ldr       x19, [sp]
00f0  f94007f4  ldr       x20, [sp, #0x8]
00f4  f9400bf5  ldr       x21, [sp, #0x10]
00f8  f9400ff6  ldr       x22, [sp, #0x18]
00fc  f94013fd  ldr       x29, [sp, #0x20]
0100  f94017fe  ldr       x30, [sp, #0x28]
0104  910183ff  add       sp, sp, #0x60
0108  d65f03c0  ret

arenas_release_pair:
0000  aa0103e4  mov       x4, x1
0004  d2800061  mov       x1, #0x3
0008  d2800002  mov       x2, #0x0
000c  f8627802  ldr       x2, [x0, x2, lsl #3]
0010  d2800043  mov       x3, #0x2
0014  f8637803  ldr       x3, [x0, x3, lsl #3]
0018  d10183ff  sub       sp, sp, #0x60
001c  f90003f3  str       x19, [sp]
0020  f90007fd  str       x29, [sp, #0x8]
0024  f9000bfe  str       x30, [sp, #0x10]
0028  1000057d  adr       x29, 0x100001a94
002c  d280002a  mov       x10, #0x1
0030  f86a7806  ldr       x6, [x0, x10, lsl #3]
0034  d280004a  mov       x10, #0x2
0038  f86a780a  ldr       x10, [x0, x10, lsl #3]
003c  cb06014a  sub       x10, x10, x6
0040  eb04015f  cmp       x10, x4
0044  540003a3  b.lo      +0xb8
0048  8b0400c7  add       x7, x6, x4
004c  d280002a  mov       x10, #0x1
0050  f82a7807  str       x7, [x0, x10, lsl #3]
0054  d280002a  mov       x10, #0x1
0058  f86a7808  ldr       x8, [x0, x10, lsl #3]
005c  d280004a  mov       x10, #0x2
0060  f86a780a  ldr       x10, [x0, x10, lsl #3]
0064  cb08014a  sub       x10, x10, x8
0068  d280002b  mov       x11, #0x1
006c  eb0b015f  cmp       x10, x11
0070  540001c3  b.lo      +0xa8
0074  91000509  add       x9, x8, #0x1
0078  d280002a  mov       x10, #0x1
007c  f82a7809  str       x9, [x0, x10, lsl #3]
0080  cb0600ea  sub       x10, x7, x6
0084  9100050b  add       x11, x8, #0x1
0088  cb08016b  sub       x11, x11, x8
008c  8b0b0153  add       x19, x10, x11
0090  d280002a  mov       x10, #0x1
0094  f82a7808  str       x8, [x0, x10, lsl #3]
0098  d280002a  mov       x10, #0x1
009c  f82a7806  str       x6, [x0, x10, lsl #3]
00a0  aa1303e5  mov       x5, x19
00a4  14000004  b         +0xb4
00a8  d280002a  mov       x10, #0x1
00ac  f82a7806  str       x6, [x0, x10, lsl #3]
00b0  d2800005  mov       x5, #0x0
00b4  14000002  b         +0xbc
00b8  d2800005  mov       x5, #0x0
00bc  aa0503e0  mov       x0, x5
00c0  f94003f3  ldr       x19, [sp]
00c4  f94007fd  ldr       x29, [sp, #0x8]
00c8  f9400bfe  ldr       x30, [sp, #0x10]
00cc  910183ff  add       sp, sp, #0x60
00d0  d65f03c0  ret

arenas_rollback:
0000  aa0103e4  mov       x4, x1
0004  d2800061  mov       x1, #0x3
0008  d2800002  mov       x2, #0x0
000c  f8627802  ldr       x2, [x0, x2, lsl #3]
0010  d2800043  mov       x3, #0x2
0014  f8637803  ldr       x3, [x0, x3, lsl #3]
0018  d10183ff  sub       sp, sp, #0x60
001c  f90003f3  str       x19, [sp]
0020  f90007fd  str       x29, [sp, #0x8]
0024  f9000bfe  str       x30, [sp, #0x10]
0028  1000037d  adr       x29, 0x100002484
002c  d280002a  mov       x10, #0x1
0030  f86a7806  ldr       x6, [x0, x10, lsl #3]
0034  d280002a  mov       x10, #0x1
0038  f86a7807  ldr       x7, [x0, x10, lsl #3]
003c  d280004a  mov       x10, #0x2
0040  f86a780a  ldr       x10, [x0, x10, lsl #3]
0044  cb07014a  sub       x10, x10, x7
0048  eb04015f  cmp       x10, x4
004c  54000163  b.lo      +0x78
0050  8b0400e8  add       x8, x7, x4
0054  d280002a  mov       x10, #0x1
0058  f82a7808  str       x8, [x0, x10, lsl #3]
005c  cb070109  sub       x9, x8, x7
0060  d280002a  mov       x10, #0x1
0064  f86a7813  ldr       x19, [x0, x10, lsl #3]
0068  d280002a  mov       x10, #0x1
006c  f82a7806  str       x6, [x0, x10, lsl #3]
0070  aa1303e5  mov       x5, x19
0074  14000002  b         +0x7c
0078  d2800005  mov       x5, #0x0
007c  aa0503e0  mov       x0, x5
0080  f94003f3  ldr       x19, [sp]
0084  f94007fd  ldr       x29, [sp, #0x8]
0088  f9400bfe  ldr       x30, [sp, #0x10]
008c  910183ff  add       sp, sp, #0x60
0090  d65f03c0  ret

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
0034  100020dd  adr       x29, 0x100001eec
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
00dc  54001a61  b.ne      +0x428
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
0144  f86b780b  ldr       x11, [x0, x11, lsl #3]
0148  f82a78eb  str       x11, [x7, x10, lsl #3]
014c  d280004a  mov       x10, #0x2
0150  f86a780a  ldr       x10, [x0, x10, lsl #3]
0154  d280012b  mov       x11, #0x9
0158  f86b78eb  ldr       x11, [x7, x11, lsl #3]
015c  cb0b014a  sub       x10, x10, x11
0160  d280002b  mov       x11, #0x1
0164  eb0b015f  cmp       x10, x11
0168  54001543  b.lo      +0x410
016c  d280014a  mov       x10, #0xa
0170  d280012b  mov       x11, #0x9
0174  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0178  9100056b  add       x11, x11, #0x1
017c  f82a78eb  str       x11, [x7, x10, lsl #3]
0180  d280002a  mov       x10, #0x1
0184  d280014b  mov       x11, #0xa
0188  f86b78eb  ldr       x11, [x7, x11, lsl #3]
018c  f82a780b  str       x11, [x0, x10, lsl #3]
0190  d280016a  mov       x10, #0xb
0194  d280002b  mov       x11, #0x1
0198  f86b78eb  ldr       x11, [x7, x11, lsl #3]
019c  f82a78eb  str       x11, [x7, x10, lsl #3]
01a0  d280018a  mov       x10, #0xc
01a4  d280002b  mov       x11, #0x1
01a8  f86b780b  ldr       x11, [x0, x11, lsl #3]
01ac  f82a78eb  str       x11, [x7, x10, lsl #3]
01b0  d280010a  mov       x10, #0x8
01b4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01b8  d280002b  mov       x11, #0x1
01bc  f86b780b  ldr       x11, [x0, x11, lsl #3]
01c0  eb0b015f  cmp       x10, x11
01c4  540000a1  b.ne      +0x1d8
01c8  d280018a  mov       x10, #0xc
01cc  d28000eb  mov       x11, #0x7
01d0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01d4  f82a78eb  str       x11, [x7, x10, lsl #3]
01d8  d28001aa  mov       x10, #0xd
01dc  d280018b  mov       x11, #0xc
01e0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01e4  f82a78eb  str       x11, [x7, x10, lsl #3]
01e8  d280010a  mov       x10, #0x8
01ec  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01f0  d28000eb  mov       x11, #0x7
01f4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01f8  cb0b014a  sub       x10, x10, x11
01fc  d280016b  mov       x11, #0xb
0200  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0204  eb0b015f  cmp       x10, x11
0208  9a9f27ea  cset      x10, lo
020c  d280000b  mov       x11, #0x0
0210  eb0b015f  cmp       x10, x11
0214  9a9f17ea  cset      x10, eq
0218  d280000b  mov       x11, #0x0
021c  eb0b015f  cmp       x10, x11
0220  9a9f17ea  cset      x10, eq
0224  d280004b  mov       x11, #0x2
0228  f86b780b  ldr       x11, [x0, x11, lsl #3]
022c  d28001ac  mov       x12, #0xd
0230  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0234  cb0c016b  sub       x11, x11, x12
0238  d280016c  mov       x12, #0xb
023c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0240  eb0c017f  cmp       x11, x12
0244  9a9f27eb  cset      x11, lo
0248  d280000c  mov       x12, #0x0
024c  eb0c017f  cmp       x11, x12
0250  9a9f17eb  cset      x11, eq
0254  d280000c  mov       x12, #0x0
0258  eb0c017f  cmp       x11, x12
025c  9a9f17eb  cset      x11, eq
0260  8b0b014a  add       x10, x10, x11
0264  d280004b  mov       x11, #0x2
0268  eb0b015f  cmp       x10, x11
026c  9a9f17ea  cset      x10, eq
0270  d280000b  mov       x11, #0x0
0274  eb0b015f  cmp       x10, x11
0278  54000c01  b.ne      +0x3f8
027c  d280010a  mov       x10, #0x8
0280  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0284  d28000eb  mov       x11, #0x7
0288  f86b78eb  ldr       x11, [x7, x11, lsl #3]
028c  cb0b014a  sub       x10, x10, x11
0290  d280016b  mov       x11, #0xb
0294  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0298  eb0b015f  cmp       x10, x11
029c  54000a22  b.hs      +0x3e0
02a0  d28001ca  mov       x10, #0xe
02a4  d28001ab  mov       x11, #0xd
02a8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02ac  d280016c  mov       x12, #0xb
02b0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02b4  8b0c016b  add       x11, x11, x12
02b8  f82a78eb  str       x11, [x7, x10, lsl #3]
02bc  d28001aa  mov       x10, #0xd
02c0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02c4  d28000eb  mov       x11, #0x7
02c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02cc  eb0b015f  cmp       x10, x11
02d0  9a9f17ea  cset      x10, eq
02d4  d280000b  mov       x11, #0x0
02d8  eb0b015f  cmp       x10, x11
02dc  9a9f17ea  cset      x10, eq
02e0  d280000b  mov       x11, #0x0
02e4  d28000cc  mov       x12, #0x6
02e8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02ec  eb0c017f  cmp       x11, x12
02f0  9a9f27eb  cset      x11, lo
02f4  8b0b014a  add       x10, x10, x11
02f8  d280004b  mov       x11, #0x2
02fc  eb0b015f  cmp       x10, x11
0300  54000581  b.ne      +0x3b0
0304  d28000eb  mov       x11, #0x7
0308  f86b78eb  ldr       x11, [x7, x11, lsl #3]
030c  8b0b004d  add       x13, x2, x11
0310  d28000ea  mov       x10, #0x7
0314  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0318  d28000cb  mov       x11, #0x6
031c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0320  8b0b014a  add       x10, x10, x11
0324  d28000eb  mov       x11, #0x7
0328  f86b78eb  ldr       x11, [x7, x11, lsl #3]
032c  cb0b014e  sub       x14, x10, x11
0330  d280000f  mov       x15, #0x0
0334  d28001ab  mov       x11, #0xd
0338  f86b78eb  ldr       x11, [x7, x11, lsl #3]
033c  8b0b0044  add       x4, x2, x11
0340  d28001aa  mov       x10, #0xd
0344  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0348  d28000cb  mov       x11, #0x6
034c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0350  8b0b014a  add       x10, x10, x11
0354  d28001ab  mov       x11, #0xd
0358  f86b78eb  ldr       x11, [x7, x11, lsl #3]
035c  cb0b0145  sub       x5, x10, x11
0360  d28000ca  mov       x10, #0x6
0364  f86a78e8  ldr       x8, [x7, x10, lsl #3]
0368  aa0003f3  mov       x19, x0
036c  aa0103f4  mov       x20, x1
0370  aa0703fa  mov       x26, x7
0374  aa0d03e0  mov       x0, x13
0378  aa0e03e1  mov       x1, x14
037c  aa0f03e2  mov       x2, x15
0380  aa0403e3  mov       x3, x4
0384  aa0503e4  mov       x4, x5
0388  aa0f03e5  mov       x5, x15
038c  aa0803e6  mov       x6, x8
0390  d63f03a0  blr       x29
0394  aa0003ea  mov       x10, x0
0398  aa1303e0  mov       x0, x19
039c  aa1403e1  mov       x1, x20
03a0  aa1a03e7  mov       x7, x26
03a4  aa0a03e4  mov       x4, x10
03a8  d28001ea  mov       x10, #0xf
03ac  f82a78e4  str       x4, [x7, x10, lsl #3]
03b0  d28000ea  mov       x10, #0x7
03b4  d28001ab  mov       x11, #0xd
03b8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03bc  f82a78eb  str       x11, [x7, x10, lsl #3]
03c0  d280010a  mov       x10, #0x8
03c4  d28001cb  mov       x11, #0xe
03c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03cc  f82a78eb  str       x11, [x7, x10, lsl #3]
03d0  d280002a  mov       x10, #0x1
03d4  d28001cb  mov       x11, #0xe
03d8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03dc  f82a780b  str       x11, [x0, x10, lsl #3]
03e0  d280010a  mov       x10, #0x8
03e4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
03e8  d28000eb  mov       x11, #0x7
03ec  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03f0  cb0b0146  sub       x6, x10, x11
03f4  14000006  b         +0x40c
03f8  d280010a  mov       x10, #0x8
03fc  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0400  d28000eb  mov       x11, #0x7
0404  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0408  cb0b0146  sub       x6, x10, x11
040c  14000006  b         +0x424
0410  d280002a  mov       x10, #0x1
0414  d28000eb  mov       x11, #0x7
0418  f86b78eb  ldr       x11, [x7, x11, lsl #3]
041c  f82a780b  str       x11, [x0, x10, lsl #3]
0420  d2800006  mov       x6, #0x0
0424  14000002  b         +0x42c
0428  d2800006  mov       x6, #0x0
042c  aa0603e0  mov       x0, x6
0430  f94003f3  ldr       x19, [sp]
0434  f94007f4  ldr       x20, [sp, #0x8]
0438  f9400bfa  ldr       x26, [sp, #0x10]
043c  f9400ffd  ldr       x29, [sp, #0x18]
0440  f94013fe  ldr       x30, [sp, #0x20]
0444  9103c3ff  add       sp, sp, #0xf0
0448  d65f03c0  ret
044c  14000001  b         +0x450
0450  14000001  b         +0x454
0454  d2800008  mov       x8, #0x0
0458  eb06011f  cmp       x8, x6
045c  540001e2  b.hs      +0x498
0460  8b0800aa  add       x10, x5, x8
0464  8b08004b  add       x11, x2, x8
0468  d280010c  mov       x12, #0x8
046c  cb0800cd  sub       x13, x6, x8
0470  eb0c01bf  cmp       x13, x12
0474  540000a3  b.lo      +0x488
0478  f86b680b  ldr       x11, [x0, x11]
047c  f82a686b  str       x11, [x3, x10]
0480  91002108  add       x8, x8, #0x8
0484  17fffff5  b         +0x458
0488  386b680b  ldrb      w11, [x0, x11]
048c  382a686b  strb      w11, [x3, x10]
0490  91000508  add       x8, x8, #0x1
0494  17fffff1  b         +0x458
0498  aa0603e0  mov       x0, x6
049c  d65f03c0  ret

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
0034  1000211d  adr       x29, 0x100002394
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
00dc  54001aa1  b.ne      +0x430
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
0144  f86b780b  ldr       x11, [x0, x11, lsl #3]
0148  f82a78eb  str       x11, [x7, x10, lsl #3]
014c  d280004a  mov       x10, #0x2
0150  f86a780a  ldr       x10, [x0, x10, lsl #3]
0154  d280012b  mov       x11, #0x9
0158  f86b78eb  ldr       x11, [x7, x11, lsl #3]
015c  cb0b014a  sub       x10, x10, x11
0160  d280002b  mov       x11, #0x1
0164  eb0b015f  cmp       x10, x11
0168  54001583  b.lo      +0x418
016c  d280014a  mov       x10, #0xa
0170  d280012b  mov       x11, #0x9
0174  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0178  9100056b  add       x11, x11, #0x1
017c  f82a78eb  str       x11, [x7, x10, lsl #3]
0180  d280002a  mov       x10, #0x1
0184  d280014b  mov       x11, #0xa
0188  f86b78eb  ldr       x11, [x7, x11, lsl #3]
018c  f82a780b  str       x11, [x0, x10, lsl #3]
0190  d280016a  mov       x10, #0xb
0194  d280002b  mov       x11, #0x1
0198  f86b78eb  ldr       x11, [x7, x11, lsl #3]
019c  f82a78eb  str       x11, [x7, x10, lsl #3]
01a0  d280018a  mov       x10, #0xc
01a4  d280002b  mov       x11, #0x1
01a8  f86b780b  ldr       x11, [x0, x11, lsl #3]
01ac  f82a78eb  str       x11, [x7, x10, lsl #3]
01b0  d280010a  mov       x10, #0x8
01b4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01b8  d280002b  mov       x11, #0x1
01bc  f86b780b  ldr       x11, [x0, x11, lsl #3]
01c0  eb0b015f  cmp       x10, x11
01c4  540000a1  b.ne      +0x1d8
01c8  d280018a  mov       x10, #0xc
01cc  d28000eb  mov       x11, #0x7
01d0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01d4  f82a78eb  str       x11, [x7, x10, lsl #3]
01d8  d28001aa  mov       x10, #0xd
01dc  d280018b  mov       x11, #0xc
01e0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01e4  f82a78eb  str       x11, [x7, x10, lsl #3]
01e8  d280010a  mov       x10, #0x8
01ec  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01f0  d28000eb  mov       x11, #0x7
01f4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01f8  cb0b014a  sub       x10, x10, x11
01fc  d280016b  mov       x11, #0xb
0200  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0204  eb0b015f  cmp       x10, x11
0208  9a9f27ea  cset      x10, lo
020c  d280000b  mov       x11, #0x0
0210  eb0b015f  cmp       x10, x11
0214  9a9f17ea  cset      x10, eq
0218  d280000b  mov       x11, #0x0
021c  eb0b015f  cmp       x10, x11
0220  9a9f17ea  cset      x10, eq
0224  d280004b  mov       x11, #0x2
0228  f86b780b  ldr       x11, [x0, x11, lsl #3]
022c  d28001ac  mov       x12, #0xd
0230  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0234  cb0c016b  sub       x11, x11, x12
0238  d280016c  mov       x12, #0xb
023c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0240  eb0c017f  cmp       x11, x12
0244  9a9f27eb  cset      x11, lo
0248  d280000c  mov       x12, #0x0
024c  eb0c017f  cmp       x11, x12
0250  9a9f17eb  cset      x11, eq
0254  d280000c  mov       x12, #0x0
0258  eb0c017f  cmp       x11, x12
025c  9a9f17eb  cset      x11, eq
0260  8b0b014a  add       x10, x10, x11
0264  d280004b  mov       x11, #0x2
0268  eb0b015f  cmp       x10, x11
026c  9a9f17ea  cset      x10, eq
0270  d280000b  mov       x11, #0x0
0274  eb0b015f  cmp       x10, x11
0278  54000c41  b.ne      +0x400
027c  d280010a  mov       x10, #0x8
0280  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0284  d28000eb  mov       x11, #0x7
0288  f86b78eb  ldr       x11, [x7, x11, lsl #3]
028c  cb0b014a  sub       x10, x10, x11
0290  d280016b  mov       x11, #0xb
0294  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0298  eb0b015f  cmp       x10, x11
029c  54000a62  b.hs      +0x3e8
02a0  d28001ca  mov       x10, #0xe
02a4  d28001ab  mov       x11, #0xd
02a8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02ac  d280016c  mov       x12, #0xb
02b0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02b4  8b0c016b  add       x11, x11, x12
02b8  f82a78eb  str       x11, [x7, x10, lsl #3]
02bc  d28001aa  mov       x10, #0xd
02c0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02c4  d28000eb  mov       x11, #0x7
02c8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02cc  eb0b015f  cmp       x10, x11
02d0  9a9f17ea  cset      x10, eq
02d4  d280000b  mov       x11, #0x0
02d8  eb0b015f  cmp       x10, x11
02dc  9a9f17ea  cset      x10, eq
02e0  d280000b  mov       x11, #0x0
02e4  d28000cc  mov       x12, #0x6
02e8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02ec  eb0c017f  cmp       x11, x12
02f0  9a9f27eb  cset      x11, lo
02f4  8b0b014a  add       x10, x10, x11
02f8  d280004b  mov       x11, #0x2
02fc  eb0b015f  cmp       x10, x11
0300  540005c1  b.ne      +0x3b8
0304  d28000ec  mov       x12, #0x7
0308  f86c78ec  ldr       x12, [x7, x12, lsl #3]
030c  d37df18b  lsl       x11, x12, #3
0310  8b0b004d  add       x13, x2, x11
0314  d28000ea  mov       x10, #0x7
0318  f86a78ea  ldr       x10, [x7, x10, lsl #3]
031c  d28000cb  mov       x11, #0x6
0320  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0324  8b0b014a  add       x10, x10, x11
0328  d28000eb  mov       x11, #0x7
032c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0330  cb0b014e  sub       x14, x10, x11
0334  d280000f  mov       x15, #0x0
0338  d28001ac  mov       x12, #0xd
033c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0340  d37df18b  lsl       x11, x12, #3
0344  8b0b0044  add       x4, x2, x11
0348  d28001aa  mov       x10, #0xd
034c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0350  d28000cb  mov       x11, #0x6
0354  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0358  8b0b014a  add       x10, x10, x11
035c  d28001ab  mov       x11, #0xd
0360  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0364  cb0b0145  sub       x5, x10, x11
0368  d28000ca  mov       x10, #0x6
036c  f86a78e8  ldr       x8, [x7, x10, lsl #3]
0370  aa0003f3  mov       x19, x0
0374  aa0103f4  mov       x20, x1
0378  aa0703fa  mov       x26, x7
037c  aa0d03e0  mov       x0, x13
0380  aa0e03e1  mov       x1, x14
0384  aa0f03e2  mov       x2, x15
0388  aa0403e3  mov       x3, x4
038c  aa0503e4  mov       x4, x5
0390  aa0f03e5  mov       x5, x15
0394  aa0803e6  mov       x6, x8
0398  d63f03a0  blr       x29
039c  aa0003ea  mov       x10, x0
03a0  aa1303e0  mov       x0, x19
03a4  aa1403e1  mov       x1, x20
03a8  aa1a03e7  mov       x7, x26
03ac  aa0a03e4  mov       x4, x10
03b0  d28001ea  mov       x10, #0xf
03b4  f82a78e4  str       x4, [x7, x10, lsl #3]
03b8  d28000ea  mov       x10, #0x7
03bc  d28001ab  mov       x11, #0xd
03c0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03c4  f82a78eb  str       x11, [x7, x10, lsl #3]
03c8  d280010a  mov       x10, #0x8
03cc  d28001cb  mov       x11, #0xe
03d0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03d4  f82a78eb  str       x11, [x7, x10, lsl #3]
03d8  d280002a  mov       x10, #0x1
03dc  d28001cb  mov       x11, #0xe
03e0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03e4  f82a780b  str       x11, [x0, x10, lsl #3]
03e8  d280010a  mov       x10, #0x8
03ec  f86a78ea  ldr       x10, [x7, x10, lsl #3]
03f0  d28000eb  mov       x11, #0x7
03f4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03f8  cb0b0146  sub       x6, x10, x11
03fc  14000006  b         +0x414
0400  d280010a  mov       x10, #0x8
0404  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0408  d28000eb  mov       x11, #0x7
040c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0410  cb0b0146  sub       x6, x10, x11
0414  14000006  b         +0x42c
0418  d280002a  mov       x10, #0x1
041c  d28000eb  mov       x11, #0x7
0420  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0424  f82a780b  str       x11, [x0, x10, lsl #3]
0428  d2800006  mov       x6, #0x0
042c  14000002  b         +0x434
0430  d2800006  mov       x6, #0x0
0434  aa0603e0  mov       x0, x6
0438  f94003f3  ldr       x19, [sp]
043c  f94007f4  ldr       x20, [sp, #0x8]
0440  f9400bfa  ldr       x26, [sp, #0x10]
0444  f9400ffd  ldr       x29, [sp, #0x18]
0448  f94013fe  ldr       x30, [sp, #0x20]
044c  9103c3ff  add       sp, sp, #0xf0
0450  d65f03c0  ret
0454  14000001  b         +0x458
0458  14000001  b         +0x45c
045c  d2800008  mov       x8, #0x0
0460  eb06011f  cmp       x8, x6
0464  54000222  b.hs      +0x4a8
0468  8b0800aa  add       x10, x5, x8
046c  8b08004b  add       x11, x2, x8
0470  d280004c  mov       x12, #0x2
0474  cb0800cd  sub       x13, x6, x8
0478  eb0c01bf  cmp       x13, x12
047c  540000e3  b.lo      +0x498
0480  8b0b0c0c  add       x12, x0, x11, lsl #3
0484  a940358b  ldp       x11, x13, [x12]
0488  8b0a0c6c  add       x12, x3, x10, lsl #3
048c  a900358b  stp       x11, x13, [x12]
0490  91000908  add       x8, x8, #0x2
0494  17fffff3  b         +0x460
0498  f86b780b  ldr       x11, [x0, x11, lsl #3]
049c  f82a786b  str       x11, [x3, x10, lsl #3]
04a0  91000508  add       x8, x8, #0x1
04a4  17ffffef  b         +0x460
04a8  aa0603e0  mov       x0, x6
04ac  d65f03c0  ret
