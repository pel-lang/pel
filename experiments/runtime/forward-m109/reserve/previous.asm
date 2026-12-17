bench_floor:
0000  d65f03c0  ret

reserve_append8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001adc
0010  d63f03a0  blr       x29
0014  aa0003e6  mov       x6, x0
0018  aa0603e0  mov       x0, x6
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10183ff  sub       sp, sp, #0x60
0038  f90003f3  str       x19, [sp]
003c  f90007f4  str       x20, [sp, #0x8]
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  1000075d  adr       x29, 0x100001be0
004c  eb02007f  cmp       x3, x2
0050  9a9f27ea  cset      x10, lo
0054  d280000b  mov       x11, #0x0
0058  eb0b015f  cmp       x10, x11
005c  9a9f17ea  cset      x10, eq
0060  eb03003f  cmp       x1, x3
0064  9a9f27eb  cset      x11, lo
0068  d280000c  mov       x12, #0x0
006c  eb0c017f  cmp       x11, x12
0070  9a9f17eb  cset      x11, eq
0074  8b0b014a  add       x10, x10, x11
0078  d280004b  mov       x11, #0x2
007c  eb0b015f  cmp       x10, x11
0080  54000481  b.ne      +0x110
0084  aa0203e7  mov       x7, x2
0088  aa0303e8  mov       x8, x3
008c  d2800009  mov       x9, #0x0
0090  d280000b  mov       x11, #0x0
0094  eb0b013f  cmp       x9, x11
0098  9a9f17ea  cset      x10, eq
009c  cb0200eb  sub       x11, x7, x2
00a0  eb05017f  cmp       x11, x5
00a4  9a9f27eb  cset      x11, lo
00a8  8b0b014a  add       x10, x10, x11
00ac  d280004b  mov       x11, #0x2
00b0  eb0b015f  cmp       x10, x11
00b4  540002a1  b.ne      +0x108
00b8  eb0100ff  cmp       x7, x1
00bc  54000061  b.ne      +0xc8
00c0  d2800029  mov       x9, #0x1
00c4  14000010  b         +0x104
00c8  910004f3  add       x19, x7, #0x1
00cc  eb13003f  cmp       x1, x19
00d0  540001a3  b.lo      +0x104
00d4  eb13011f  cmp       x8, x19
00d8  54000042  b.hs      +0xe0
00dc  aa1303e8  mov       x8, x19
00e0  eb0800ff  cmp       x7, x8
00e4  540000e2  b.hs      +0x100
00e8  cb0200ea  sub       x10, x7, x2
00ec  386a6894  ldrb      w20, [x4, x10]
00f0  910004e7  add       x7, x7, #0x1
00f4  d10004ea  sub       x10, x7, #0x1
00f8  382a6814  strb      w20, [x0, x10]
00fc  14000001  b         +0x100
0100  14000001  b         +0x104
0104  17ffffe3  b         +0x90
0108  aa0703e6  mov       x6, x7
010c  14000002  b         +0x114
0110  d2800006  mov       x6, #0x0
0114  aa0603e0  mov       x0, x6
0118  f94003f3  ldr       x19, [sp]
011c  f94007f4  ldr       x20, [sp, #0x8]
0120  f9400bfd  ldr       x29, [sp, #0x10]
0124  f9400ffe  ldr       x30, [sp, #0x18]
0128  910183ff  add       sp, sp, #0x60
012c  d65f03c0  ret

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
0034  d10183ff  sub       sp, sp, #0x60
0038  f90003f3  str       x19, [sp]
003c  f90007f4  str       x20, [sp, #0x8]
0040  f9000bfd  str       x29, [sp, #0x10]
0044  f9000ffe  str       x30, [sp, #0x18]
0048  1000075d  adr       x29, 0x100001ab0
004c  eb02007f  cmp       x3, x2
0050  9a9f27ea  cset      x10, lo
0054  d280000b  mov       x11, #0x0
0058  eb0b015f  cmp       x10, x11
005c  9a9f17ea  cset      x10, eq
0060  eb03003f  cmp       x1, x3
0064  9a9f27eb  cset      x11, lo
0068  d280000c  mov       x12, #0x0
006c  eb0c017f  cmp       x11, x12
0070  9a9f17eb  cset      x11, eq
0074  8b0b014a  add       x10, x10, x11
0078  d280004b  mov       x11, #0x2
007c  eb0b015f  cmp       x10, x11
0080  54000481  b.ne      +0x110
0084  aa0203e7  mov       x7, x2
0088  aa0303e8  mov       x8, x3
008c  d2800009  mov       x9, #0x0
0090  d280000b  mov       x11, #0x0
0094  eb0b013f  cmp       x9, x11
0098  9a9f17ea  cset      x10, eq
009c  cb0200eb  sub       x11, x7, x2
00a0  eb05017f  cmp       x11, x5
00a4  9a9f27eb  cset      x11, lo
00a8  8b0b014a  add       x10, x10, x11
00ac  d280004b  mov       x11, #0x2
00b0  eb0b015f  cmp       x10, x11
00b4  540002a1  b.ne      +0x108
00b8  eb0100ff  cmp       x7, x1
00bc  54000061  b.ne      +0xc8
00c0  d2800029  mov       x9, #0x1
00c4  14000010  b         +0x104
00c8  910004f3  add       x19, x7, #0x1
00cc  eb13003f  cmp       x1, x19
00d0  540001a3  b.lo      +0x104
00d4  eb13011f  cmp       x8, x19
00d8  54000042  b.hs      +0xe0
00dc  aa1303e8  mov       x8, x19
00e0  eb0800ff  cmp       x7, x8
00e4  540000e2  b.hs      +0x100
00e8  cb0200ea  sub       x10, x7, x2
00ec  f86a7894  ldr       x20, [x4, x10, lsl #3]
00f0  910004e7  add       x7, x7, #0x1
00f4  d10004ea  sub       x10, x7, #0x1
00f8  f82a7814  str       x20, [x0, x10, lsl #3]
00fc  14000001  b         +0x100
0100  14000001  b         +0x104
0104  17ffffe3  b         +0x90
0108  aa0703e6  mov       x6, x7
010c  14000002  b         +0x114
0110  d2800006  mov       x6, #0x0
0114  aa0603e0  mov       x0, x6
0118  f94003f3  ldr       x19, [sp]
011c  f94007f4  ldr       x20, [sp, #0x8]
0120  f9400bfd  ldr       x29, [sp, #0x10]
0124  f9400ffe  ldr       x30, [sp, #0x18]
0128  910183ff  add       sp, sp, #0x60
012c  d65f03c0  ret

reserve_extend8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000015d  adr       x29, 0x100001d04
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
003c  d10183ff  sub       sp, sp, #0x60
0040  f90003fd  str       x29, [sp]
0044  f90007fe  str       x30, [sp, #0x8]
0048  1000053d  adr       x29, 0x100001dbc
004c  eb02007f  cmp       x3, x2
0050  9a9f27ea  cset      x10, lo
0054  d280000b  mov       x11, #0x0
0058  eb0b015f  cmp       x10, x11
005c  9a9f17ea  cset      x10, eq
0060  eb03003f  cmp       x1, x3
0064  9a9f27eb  cset      x11, lo
0068  d280000c  mov       x12, #0x0
006c  eb0c017f  cmp       x11, x12
0070  9a9f17eb  cset      x11, eq
0074  8b0b014a  add       x10, x10, x11
0078  d280004b  mov       x11, #0x2
007c  eb0b015f  cmp       x10, x11
0080  540002a1  b.ne      +0xd4
0084  aa0203e7  mov       x7, x2
0088  aa0303e8  mov       x8, x3
008c  eb0400ff  cmp       x7, x4
0090  540001e2  b.hs      +0xcc
0094  910004e9  add       x9, x7, #0x1
0098  eb09003f  cmp       x1, x9
009c  54000163  b.lo      +0xc8
00a0  eb09011f  cmp       x8, x9
00a4  54000042  b.hs      +0xac
00a8  aa0903e8  mov       x8, x9
00ac  eb0800ff  cmp       x7, x8
00b0  540000a2  b.hs      +0xc4
00b4  910004e7  add       x7, x7, #0x1
00b8  d10004ea  sub       x10, x7, #0x1
00bc  382a6805  strb      w5, [x0, x10]
00c0  14000001  b         +0xc4
00c4  14000001  b         +0xc8
00c8  17fffff1  b         +0x8c
00cc  aa0703e6  mov       x6, x7
00d0  14000002  b         +0xd8
00d4  d2800006  mov       x6, #0x0
00d8  aa0603e0  mov       x0, x6
00dc  f94003fd  ldr       x29, [sp]
00e0  f94007fe  ldr       x30, [sp, #0x8]
00e4  910183ff  add       sp, sp, #0x60
00e8  d65f03c0  ret

reserve_extend64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001c0c
0010  d63f03a0  blr       x29
0014  aa0003e6  mov       x6, x0
0018  aa0603e0  mov       x0, x6
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10183ff  sub       sp, sp, #0x60
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  1000053d  adr       x29, 0x100001cc4
0044  eb02007f  cmp       x3, x2
0048  9a9f27ea  cset      x10, lo
004c  d280000b  mov       x11, #0x0
0050  eb0b015f  cmp       x10, x11
0054  9a9f17ea  cset      x10, eq
0058  eb03003f  cmp       x1, x3
005c  9a9f27eb  cset      x11, lo
0060  d280000c  mov       x12, #0x0
0064  eb0c017f  cmp       x11, x12
0068  9a9f17eb  cset      x11, eq
006c  8b0b014a  add       x10, x10, x11
0070  d280004b  mov       x11, #0x2
0074  eb0b015f  cmp       x10, x11
0078  540002a1  b.ne      +0xcc
007c  aa0203e7  mov       x7, x2
0080  aa0303e8  mov       x8, x3
0084  eb0400ff  cmp       x7, x4
0088  540001e2  b.hs      +0xc4
008c  910004e9  add       x9, x7, #0x1
0090  eb09003f  cmp       x1, x9
0094  54000163  b.lo      +0xc0
0098  eb09011f  cmp       x8, x9
009c  54000042  b.hs      +0xa4
00a0  aa0903e8  mov       x8, x9
00a4  eb0800ff  cmp       x7, x8
00a8  540000a2  b.hs      +0xbc
00ac  910004e7  add       x7, x7, #0x1
00b0  d10004ea  sub       x10, x7, #0x1
00b4  f82a7805  str       x5, [x0, x10, lsl #3]
00b8  14000001  b         +0xbc
00bc  14000001  b         +0xc0
00c0  17fffff1  b         +0x84
00c4  aa0703e6  mov       x6, x7
00c8  14000002  b         +0xd0
00cc  d2800006  mov       x6, #0x0
00d0  aa0603e0  mov       x0, x6
00d4  f94003fd  ldr       x29, [sp]
00d8  f94007fe  ldr       x30, [sp, #0x8]
00dc  910183ff  add       sp, sp, #0x60
00e0  d65f03c0  ret

reserve_insert8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000015d  adr       x29, 0x1000022f4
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
0044  f90007f5  str       x21, [sp, #0x8]
0048  f9000bf6  str       x22, [sp, #0x10]
004c  f9000ff7  str       x23, [sp, #0x18]
0050  f90013fa  str       x26, [sp, #0x20]
0054  f90017fd  str       x29, [sp, #0x28]
0058  f9001bfe  str       x30, [sp, #0x30]
005c  100021fd  adr       x29, 0x100002758
0060  910183e7  add       x7, sp, #0x60
0064  d280000a  mov       x10, #0x0
0068  f82a78e2  str       x2, [x7, x10, lsl #3]
006c  d280002a  mov       x10, #0x1
0070  f82a78e3  str       x3, [x7, x10, lsl #3]
0074  d280004a  mov       x10, #0x2
0078  f82a78e4  str       x4, [x7, x10, lsl #3]
007c  d280006a  mov       x10, #0x3
0080  f82a78e5  str       x5, [x7, x10, lsl #3]
0084  d280008a  mov       x10, #0x4
0088  d280000b  mov       x11, #0x0
008c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0090  f82a78eb  str       x11, [x7, x10, lsl #3]
0094  d28000aa  mov       x10, #0x5
0098  d280002b  mov       x11, #0x1
009c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00a0  f82a78eb  str       x11, [x7, x10, lsl #3]
00a4  d28000aa  mov       x10, #0x5
00a8  f86a78ea  ldr       x10, [x7, x10, lsl #3]
00ac  d280008b  mov       x11, #0x4
00b0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00b4  eb0b015f  cmp       x10, x11
00b8  9a9f27ea  cset      x10, lo
00bc  d280000b  mov       x11, #0x0
00c0  eb0b015f  cmp       x10, x11
00c4  9a9f17ea  cset      x10, eq
00c8  d28000ac  mov       x12, #0x5
00cc  f86c78ec  ldr       x12, [x7, x12, lsl #3]
00d0  eb0c003f  cmp       x1, x12
00d4  9a9f27eb  cset      x11, lo
00d8  d280000c  mov       x12, #0x0
00dc  eb0c017f  cmp       x11, x12
00e0  9a9f17eb  cset      x11, eq
00e4  8b0b014a  add       x10, x10, x11
00e8  d280004b  mov       x11, #0x2
00ec  eb0b015f  cmp       x10, x11
00f0  54001be1  b.ne      +0x46c
00f4  d28000ca  mov       x10, #0x6
00f8  d280008b  mov       x11, #0x4
00fc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0100  f82a78eb  str       x11, [x7, x10, lsl #3]
0104  d28000ea  mov       x10, #0x7
0108  d280000b  mov       x11, #0x0
010c  f82a78eb  str       x11, [x7, x10, lsl #3]
0110  d280010a  mov       x10, #0x8
0114  d28000ab  mov       x11, #0x5
0118  f86b78eb  ldr       x11, [x7, x11, lsl #3]
011c  f82a78eb  str       x11, [x7, x10, lsl #3]
0120  d280012a  mov       x10, #0x9
0124  d280010b  mov       x11, #0x8
0128  f86b78eb  ldr       x11, [x7, x11, lsl #3]
012c  f82a78eb  str       x11, [x7, x10, lsl #3]
0130  d280012b  mov       x11, #0x9
0134  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0138  cb0b002a  sub       x10, x1, x11
013c  d280002b  mov       x11, #0x1
0140  eb0b015f  cmp       x10, x11
0144  54001903  b.lo      +0x464
0148  d280014a  mov       x10, #0xa
014c  d280012b  mov       x11, #0x9
0150  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0154  9100056b  add       x11, x11, #0x1
0158  f82a78eb  str       x11, [x7, x10, lsl #3]
015c  d280016a  mov       x10, #0xb
0160  d280004b  mov       x11, #0x2
0164  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0168  f82a78eb  str       x11, [x7, x10, lsl #3]
016c  d280018a  mov       x10, #0xc
0170  d280014b  mov       x11, #0xa
0174  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0178  f82a78eb  str       x11, [x7, x10, lsl #3]
017c  d280012a  mov       x10, #0x9
0180  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0184  d280016b  mov       x11, #0xb
0188  f86b78eb  ldr       x11, [x7, x11, lsl #3]
018c  eb0b015f  cmp       x10, x11
0190  9a9f27ea  cset      x10, lo
0194  d280000b  mov       x11, #0x0
0198  eb0b015f  cmp       x10, x11
019c  9a9f17ea  cset      x10, eq
01a0  d280000b  mov       x11, #0x0
01a4  eb0b015f  cmp       x10, x11
01a8  9a9f17ea  cset      x10, eq
01ac  d280012b  mov       x11, #0x9
01b0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01b4  d280014c  mov       x12, #0xa
01b8  f86c78ec  ldr       x12, [x7, x12, lsl #3]
01bc  eb0c017f  cmp       x11, x12
01c0  9a9f17eb  cset      x11, eq
01c4  d280000c  mov       x12, #0x0
01c8  eb0c017f  cmp       x11, x12
01cc  9a9f17eb  cset      x11, eq
01d0  8b0b014a  add       x10, x10, x11
01d4  d280004b  mov       x11, #0x2
01d8  eb0b015f  cmp       x10, x11
01dc  9a9f17ea  cset      x10, eq
01e0  d280000b  mov       x11, #0x0
01e4  eb0b015f  cmp       x10, x11
01e8  54000081  b.ne      +0x1f8
01ec  d280018a  mov       x10, #0xc
01f0  d280000b  mov       x11, #0x0
01f4  f82a78eb  str       x11, [x7, x10, lsl #3]
01f8  d28001aa  mov       x10, #0xd
01fc  d280018b  mov       x11, #0xc
0200  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0204  f82a78eb  str       x11, [x7, x10, lsl #3]
0208  d280010a  mov       x10, #0x8
020c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0210  d280016b  mov       x11, #0xb
0214  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0218  eb0b015f  cmp       x10, x11
021c  9a9f27ea  cset      x10, lo
0220  d280000b  mov       x11, #0x0
0224  eb0b015f  cmp       x10, x11
0228  9a9f17ea  cset      x10, eq
022c  d280000b  mov       x11, #0x0
0230  eb0b015f  cmp       x10, x11
0234  9a9f17ea  cset      x10, eq
0238  d28001ac  mov       x12, #0xd
023c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0240  cb0c002b  sub       x11, x1, x12
0244  d280016c  mov       x12, #0xb
0248  f86c78ec  ldr       x12, [x7, x12, lsl #3]
024c  eb0c017f  cmp       x11, x12
0250  9a9f27eb  cset      x11, lo
0254  d280000c  mov       x12, #0x0
0258  eb0c017f  cmp       x11, x12
025c  9a9f17eb  cset      x11, eq
0260  d280000c  mov       x12, #0x0
0264  eb0c017f  cmp       x11, x12
0268  9a9f17eb  cset      x11, eq
026c  8b0b014a  add       x10, x10, x11
0270  d280004b  mov       x11, #0x2
0274  eb0b015f  cmp       x10, x11
0278  9a9f17ea  cset      x10, eq
027c  d280000b  mov       x11, #0x0
0280  eb0b015f  cmp       x10, x11
0284  54000e01  b.ne      +0x444
0288  d280010a  mov       x10, #0x8
028c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0290  d28000eb  mov       x11, #0x7
0294  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0298  cb0b014a  sub       x10, x10, x11
029c  d280016b  mov       x11, #0xb
02a0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02a4  eb0b015f  cmp       x10, x11
02a8  540009a2  b.hs      +0x3dc
02ac  d28001ca  mov       x10, #0xe
02b0  d28001ab  mov       x11, #0xd
02b4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02b8  d280016c  mov       x12, #0xb
02bc  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02c0  8b0c016b  add       x11, x11, x12
02c4  f82a78eb  str       x11, [x7, x10, lsl #3]
02c8  d28001aa  mov       x10, #0xd
02cc  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02d0  d280000b  mov       x11, #0x0
02d4  eb0b015f  cmp       x10, x11
02d8  9a9f17ea  cset      x10, eq
02dc  d280000b  mov       x11, #0x0
02e0  eb0b015f  cmp       x10, x11
02e4  9a9f17ea  cset      x10, eq
02e8  d280000b  mov       x11, #0x0
02ec  d28000cc  mov       x12, #0x6
02f0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02f4  eb0c017f  cmp       x11, x12
02f8  9a9f27eb  cset      x11, lo
02fc  8b0b014a  add       x10, x10, x11
0300  d280004b  mov       x11, #0x2
0304  eb0b015f  cmp       x10, x11
0308  540005a1  b.ne      +0x3bc
030c  d28000eb  mov       x11, #0x7
0310  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0314  8b0b000d  add       x13, x0, x11
0318  d28000ea  mov       x10, #0x7
031c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0320  d28000cb  mov       x11, #0x6
0324  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0328  8b0b014a  add       x10, x10, x11
032c  d28000eb  mov       x11, #0x7
0330  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0334  cb0b014e  sub       x14, x10, x11
0338  d280000f  mov       x15, #0x0
033c  d28001ab  mov       x11, #0xd
0340  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0344  8b0b0002  add       x2, x0, x11
0348  d28001aa  mov       x10, #0xd
034c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0350  d28000cb  mov       x11, #0x6
0354  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0358  8b0b014a  add       x10, x10, x11
035c  d28001ab  mov       x11, #0xd
0360  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0364  cb0b0143  sub       x3, x10, x11
0368  d28000ca  mov       x10, #0x6
036c  f86a78e4  ldr       x4, [x7, x10, lsl #3]
0370  aa0003f3  mov       x19, x0
0374  aa0203f5  mov       x21, x2
0378  aa0303f6  mov       x22, x3
037c  aa0403f7  mov       x23, x4
0380  aa0703fa  mov       x26, x7
0384  aa0d03e0  mov       x0, x13
0388  aa0e03e1  mov       x1, x14
038c  aa0f03e2  mov       x2, x15
0390  aa1503e3  mov       x3, x21
0394  aa1603e4  mov       x4, x22
0398  aa0f03e5  mov       x5, x15
039c  aa1703e6  mov       x6, x23
03a0  d63f03a0  blr       x29
03a4  aa0003ea  mov       x10, x0
03a8  aa1303e0  mov       x0, x19
03ac  aa1a03e7  mov       x7, x26
03b0  aa0a03e2  mov       x2, x10
03b4  d28001ea  mov       x10, #0xf
03b8  f82a78e2  str       x2, [x7, x10, lsl #3]
03bc  d28000ea  mov       x10, #0x7
03c0  d28001ab  mov       x11, #0xd
03c4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03c8  f82a78eb  str       x11, [x7, x10, lsl #3]
03cc  d280010a  mov       x10, #0x8
03d0  d28001cb  mov       x11, #0xe
03d4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03d8  f82a78eb  str       x11, [x7, x10, lsl #3]
03dc  d28000ca  mov       x10, #0x6
03e0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
03e4  d280010b  mov       x11, #0x8
03e8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03ec  d28000ec  mov       x12, #0x7
03f0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
03f4  cb0c016b  sub       x11, x11, x12
03f8  eb0b015f  cmp       x10, x11
03fc  54000242  b.hs      +0x444
0400  d280020a  mov       x10, #0x10
0404  d280006b  mov       x11, #0x3
0408  f86b78eb  ldr       x11, [x7, x11, lsl #3]
040c  f82a78eb  str       x11, [x7, x10, lsl #3]
0410  d28000ca  mov       x10, #0x6
0414  f86a78eb  ldr       x11, [x7, x10, lsl #3]
0418  9100056b  add       x11, x11, #0x1
041c  f82a78eb  str       x11, [x7, x10, lsl #3]
0420  d28000ea  mov       x10, #0x7
0424  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0428  d28000cb  mov       x11, #0x6
042c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0430  d100056b  sub       x11, x11, #0x1
0434  8b0b014a  add       x10, x10, x11
0438  d280020b  mov       x11, #0x10
043c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0440  382a680b  strb      w11, [x0, x10]
0444  d28000ea  mov       x10, #0x7
0448  f86a78eb  ldr       x11, [x7, x10, lsl #3]
044c  d28000cc  mov       x12, #0x6
0450  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0454  8b0c016b  add       x11, x11, x12
0458  f86a78ea  ldr       x10, [x7, x10, lsl #3]
045c  cb0a0166  sub       x6, x11, x10
0460  14000002  b         +0x468
0464  d2800006  mov       x6, #0x0
0468  14000002  b         +0x470
046c  d2800006  mov       x6, #0x0
0470  aa0603e0  mov       x0, x6
0474  f94003f3  ldr       x19, [sp]
0478  f94007f5  ldr       x21, [sp, #0x8]
047c  f9400bf6  ldr       x22, [sp, #0x10]
0480  f9400ff7  ldr       x23, [sp, #0x18]
0484  f94013fa  ldr       x26, [sp, #0x20]
0488  f94017fd  ldr       x29, [sp, #0x28]
048c  f9401bfe  ldr       x30, [sp, #0x30]
0490  9103c3ff  add       sp, sp, #0xf0
0494  d65f03c0  ret
0498  14000001  b         +0x49c
049c  14000001  b         +0x4a0
04a0  d2800008  mov       x8, #0x0
04a4  eb06011f  cmp       x8, x6
04a8  540001e2  b.hs      +0x4e4
04ac  8b0800aa  add       x10, x5, x8
04b0  8b08004b  add       x11, x2, x8
04b4  d280010c  mov       x12, #0x8
04b8  cb0800cd  sub       x13, x6, x8
04bc  eb0c01bf  cmp       x13, x12
04c0  540000a3  b.lo      +0x4d4
04c4  f86b680b  ldr       x11, [x0, x11]
04c8  f82a686b  str       x11, [x3, x10]
04cc  91002108  add       x8, x8, #0x8
04d0  17fffff5  b         +0x4a4
04d4  386b680b  ldrb      w11, [x0, x11]
04d8  382a686b  strb      w11, [x3, x10]
04dc  91000508  add       x8, x8, #0x1
04e0  17fffff1  b         +0x4a4
04e4  aa0603e0  mov       x0, x6
04e8  d65f03c0  ret

reserve_insert64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100001dec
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
003c  f90007f5  str       x21, [sp, #0x8]
0040  f9000bf6  str       x22, [sp, #0x10]
0044  f9000ff7  str       x23, [sp, #0x18]
0048  f90013fa  str       x26, [sp, #0x20]
004c  f90017fd  str       x29, [sp, #0x28]
0050  f9001bfe  str       x30, [sp, #0x30]
0054  1000223d  adr       x29, 0x100002258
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
00e8  54001c21  b.ne      +0x46c
00ec  d28000ca  mov       x10, #0x6
00f0  d280008b  mov       x11, #0x4
00f4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00f8  f82a78eb  str       x11, [x7, x10, lsl #3]
00fc  d28000ea  mov       x10, #0x7
0100  d280000b  mov       x11, #0x0
0104  f82a78eb  str       x11, [x7, x10, lsl #3]
0108  d280010a  mov       x10, #0x8
010c  d28000ab  mov       x11, #0x5
0110  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0114  f82a78eb  str       x11, [x7, x10, lsl #3]
0118  d280012a  mov       x10, #0x9
011c  d280010b  mov       x11, #0x8
0120  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0124  f82a78eb  str       x11, [x7, x10, lsl #3]
0128  d280012b  mov       x11, #0x9
012c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0130  cb0b002a  sub       x10, x1, x11
0134  d280002b  mov       x11, #0x1
0138  eb0b015f  cmp       x10, x11
013c  54001943  b.lo      +0x464
0140  d280014a  mov       x10, #0xa
0144  d280012b  mov       x11, #0x9
0148  f86b78eb  ldr       x11, [x7, x11, lsl #3]
014c  9100056b  add       x11, x11, #0x1
0150  f82a78eb  str       x11, [x7, x10, lsl #3]
0154  d280016a  mov       x10, #0xb
0158  d280004b  mov       x11, #0x2
015c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0160  f82a78eb  str       x11, [x7, x10, lsl #3]
0164  d280018a  mov       x10, #0xc
0168  d280014b  mov       x11, #0xa
016c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0170  f82a78eb  str       x11, [x7, x10, lsl #3]
0174  d280012a  mov       x10, #0x9
0178  f86a78ea  ldr       x10, [x7, x10, lsl #3]
017c  d280016b  mov       x11, #0xb
0180  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0184  eb0b015f  cmp       x10, x11
0188  9a9f27ea  cset      x10, lo
018c  d280000b  mov       x11, #0x0
0190  eb0b015f  cmp       x10, x11
0194  9a9f17ea  cset      x10, eq
0198  d280000b  mov       x11, #0x0
019c  eb0b015f  cmp       x10, x11
01a0  9a9f17ea  cset      x10, eq
01a4  d280012b  mov       x11, #0x9
01a8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01ac  d280014c  mov       x12, #0xa
01b0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
01b4  eb0c017f  cmp       x11, x12
01b8  9a9f17eb  cset      x11, eq
01bc  d280000c  mov       x12, #0x0
01c0  eb0c017f  cmp       x11, x12
01c4  9a9f17eb  cset      x11, eq
01c8  8b0b014a  add       x10, x10, x11
01cc  d280004b  mov       x11, #0x2
01d0  eb0b015f  cmp       x10, x11
01d4  9a9f17ea  cset      x10, eq
01d8  d280000b  mov       x11, #0x0
01dc  eb0b015f  cmp       x10, x11
01e0  54000081  b.ne      +0x1f0
01e4  d280018a  mov       x10, #0xc
01e8  d280000b  mov       x11, #0x0
01ec  f82a78eb  str       x11, [x7, x10, lsl #3]
01f0  d28001aa  mov       x10, #0xd
01f4  d280018b  mov       x11, #0xc
01f8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01fc  f82a78eb  str       x11, [x7, x10, lsl #3]
0200  d280010a  mov       x10, #0x8
0204  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0208  d280016b  mov       x11, #0xb
020c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0210  eb0b015f  cmp       x10, x11
0214  9a9f27ea  cset      x10, lo
0218  d280000b  mov       x11, #0x0
021c  eb0b015f  cmp       x10, x11
0220  9a9f17ea  cset      x10, eq
0224  d280000b  mov       x11, #0x0
0228  eb0b015f  cmp       x10, x11
022c  9a9f17ea  cset      x10, eq
0230  d28001ac  mov       x12, #0xd
0234  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0238  cb0c002b  sub       x11, x1, x12
023c  d280016c  mov       x12, #0xb
0240  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0244  eb0c017f  cmp       x11, x12
0248  9a9f27eb  cset      x11, lo
024c  d280000c  mov       x12, #0x0
0250  eb0c017f  cmp       x11, x12
0254  9a9f17eb  cset      x11, eq
0258  d280000c  mov       x12, #0x0
025c  eb0c017f  cmp       x11, x12
0260  9a9f17eb  cset      x11, eq
0264  8b0b014a  add       x10, x10, x11
0268  d280004b  mov       x11, #0x2
026c  eb0b015f  cmp       x10, x11
0270  9a9f17ea  cset      x10, eq
0274  d280000b  mov       x11, #0x0
0278  eb0b015f  cmp       x10, x11
027c  54000e41  b.ne      +0x444
0280  d280010a  mov       x10, #0x8
0284  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0288  d28000eb  mov       x11, #0x7
028c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0290  cb0b014a  sub       x10, x10, x11
0294  d280016b  mov       x11, #0xb
0298  f86b78eb  ldr       x11, [x7, x11, lsl #3]
029c  eb0b015f  cmp       x10, x11
02a0  540009e2  b.hs      +0x3dc
02a4  d28001ca  mov       x10, #0xe
02a8  d28001ab  mov       x11, #0xd
02ac  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02b0  d280016c  mov       x12, #0xb
02b4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02b8  8b0c016b  add       x11, x11, x12
02bc  f82a78eb  str       x11, [x7, x10, lsl #3]
02c0  d28001aa  mov       x10, #0xd
02c4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02c8  d280000b  mov       x11, #0x0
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
0300  540005e1  b.ne      +0x3bc
0304  d28000ec  mov       x12, #0x7
0308  f86c78ec  ldr       x12, [x7, x12, lsl #3]
030c  d37df18b  lsl       x11, x12, #3
0310  8b0b000d  add       x13, x0, x11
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
0344  8b0b0002  add       x2, x0, x11
0348  d28001aa  mov       x10, #0xd
034c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0350  d28000cb  mov       x11, #0x6
0354  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0358  8b0b014a  add       x10, x10, x11
035c  d28001ab  mov       x11, #0xd
0360  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0364  cb0b0143  sub       x3, x10, x11
0368  d28000ca  mov       x10, #0x6
036c  f86a78e4  ldr       x4, [x7, x10, lsl #3]
0370  aa0003f3  mov       x19, x0
0374  aa0203f5  mov       x21, x2
0378  aa0303f6  mov       x22, x3
037c  aa0403f7  mov       x23, x4
0380  aa0703fa  mov       x26, x7
0384  aa0d03e0  mov       x0, x13
0388  aa0e03e1  mov       x1, x14
038c  aa0f03e2  mov       x2, x15
0390  aa1503e3  mov       x3, x21
0394  aa1603e4  mov       x4, x22
0398  aa0f03e5  mov       x5, x15
039c  aa1703e6  mov       x6, x23
03a0  d63f03a0  blr       x29
03a4  aa0003ea  mov       x10, x0
03a8  aa1303e0  mov       x0, x19
03ac  aa1a03e7  mov       x7, x26
03b0  aa0a03e2  mov       x2, x10
03b4  d28001ea  mov       x10, #0xf
03b8  f82a78e2  str       x2, [x7, x10, lsl #3]
03bc  d28000ea  mov       x10, #0x7
03c0  d28001ab  mov       x11, #0xd
03c4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03c8  f82a78eb  str       x11, [x7, x10, lsl #3]
03cc  d280010a  mov       x10, #0x8
03d0  d28001cb  mov       x11, #0xe
03d4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03d8  f82a78eb  str       x11, [x7, x10, lsl #3]
03dc  d28000ca  mov       x10, #0x6
03e0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
03e4  d280010b  mov       x11, #0x8
03e8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03ec  d28000ec  mov       x12, #0x7
03f0  f86c78ec  ldr       x12, [x7, x12, lsl #3]
03f4  cb0c016b  sub       x11, x11, x12
03f8  eb0b015f  cmp       x10, x11
03fc  54000242  b.hs      +0x444
0400  d280020a  mov       x10, #0x10
0404  d280006b  mov       x11, #0x3
0408  f86b78eb  ldr       x11, [x7, x11, lsl #3]
040c  f82a78eb  str       x11, [x7, x10, lsl #3]
0410  d28000ca  mov       x10, #0x6
0414  f86a78eb  ldr       x11, [x7, x10, lsl #3]
0418  9100056b  add       x11, x11, #0x1
041c  f82a78eb  str       x11, [x7, x10, lsl #3]
0420  d28000ea  mov       x10, #0x7
0424  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0428  d28000cb  mov       x11, #0x6
042c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0430  d100056b  sub       x11, x11, #0x1
0434  8b0b014a  add       x10, x10, x11
0438  d280020b  mov       x11, #0x10
043c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0440  f82a780b  str       x11, [x0, x10, lsl #3]
0444  d28000ea  mov       x10, #0x7
0448  f86a78eb  ldr       x11, [x7, x10, lsl #3]
044c  d28000cc  mov       x12, #0x6
0450  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0454  8b0c016b  add       x11, x11, x12
0458  f86a78ea  ldr       x10, [x7, x10, lsl #3]
045c  cb0a0166  sub       x6, x11, x10
0460  14000002  b         +0x468
0464  d2800006  mov       x6, #0x0
0468  14000002  b         +0x470
046c  d2800006  mov       x6, #0x0
0470  aa0603e0  mov       x0, x6
0474  f94003f3  ldr       x19, [sp]
0478  f94007f5  ldr       x21, [sp, #0x8]
047c  f9400bf6  ldr       x22, [sp, #0x10]
0480  f9400ff7  ldr       x23, [sp, #0x18]
0484  f94013fa  ldr       x26, [sp, #0x20]
0488  f94017fd  ldr       x29, [sp, #0x28]
048c  f9401bfe  ldr       x30, [sp, #0x30]
0490  9103c3ff  add       sp, sp, #0xf0
0494  d65f03c0  ret
0498  14000001  b         +0x49c
049c  14000001  b         +0x4a0
04a0  d2800008  mov       x8, #0x0
04a4  eb06011f  cmp       x8, x6
04a8  54000222  b.hs      +0x4ec
04ac  8b0800aa  add       x10, x5, x8
04b0  8b08004b  add       x11, x2, x8
04b4  d280004c  mov       x12, #0x2
04b8  cb0800cd  sub       x13, x6, x8
04bc  eb0c01bf  cmp       x13, x12
04c0  540000e3  b.lo      +0x4dc
04c4  8b0b0c0c  add       x12, x0, x11, lsl #3
04c8  a940358b  ldp       x11, x13, [x12]
04cc  8b0a0c6c  add       x12, x3, x10, lsl #3
04d0  a900358b  stp       x11, x13, [x12]
04d4  91000908  add       x8, x8, #0x2
04d8  17fffff3  b         +0x4a4
04dc  f86b780b  ldr       x11, [x0, x11, lsl #3]
04e0  f82a786b  str       x11, [x3, x10, lsl #3]
04e4  91000508  add       x8, x8, #0x1
04e8  17ffffef  b         +0x4a4
04ec  aa0603e0  mov       x0, x6
04f0  d65f03c0  ret

reserve_reserve8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x100002c5c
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
0038  f90003f5  str       x21, [sp]
003c  f90007f6  str       x22, [sp, #0x8]
0040  f9000bf7  str       x23, [sp, #0x10]
0044  f9000ff9  str       x25, [sp, #0x18]
0048  f90013fd  str       x29, [sp, #0x20]
004c  f90017fe  str       x30, [sp, #0x28]
0050  10001e7d  adr       x29, 0x10000304c
0054  910183e6  add       x6, sp, #0x60
0058  d280000a  mov       x10, #0x0
005c  f82a78c2  str       x2, [x6, x10, lsl #3]
0060  d280002a  mov       x10, #0x1
0064  f82a78c3  str       x3, [x6, x10, lsl #3]
0068  d280004a  mov       x10, #0x2
006c  f82a78c4  str       x4, [x6, x10, lsl #3]
0070  d280006a  mov       x10, #0x3
0074  d280000b  mov       x11, #0x0
0078  f86b78cb  ldr       x11, [x6, x11, lsl #3]
007c  f82a78cb  str       x11, [x6, x10, lsl #3]
0080  d280008a  mov       x10, #0x4
0084  d280002b  mov       x11, #0x1
0088  f86b78cb  ldr       x11, [x6, x11, lsl #3]
008c  f82a78cb  str       x11, [x6, x10, lsl #3]
0090  d280008a  mov       x10, #0x4
0094  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0098  d280006b  mov       x11, #0x3
009c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00a0  eb0b015f  cmp       x10, x11
00a4  9a9f27ea  cset      x10, lo
00a8  d280000b  mov       x11, #0x0
00ac  eb0b015f  cmp       x10, x11
00b0  9a9f17ea  cset      x10, eq
00b4  d280008c  mov       x12, #0x4
00b8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00bc  eb0c003f  cmp       x1, x12
00c0  9a9f27eb  cset      x11, lo
00c4  d280000c  mov       x12, #0x0
00c8  eb0c017f  cmp       x11, x12
00cc  9a9f17eb  cset      x11, eq
00d0  8b0b014a  add       x10, x10, x11
00d4  d280004b  mov       x11, #0x2
00d8  eb0b015f  cmp       x10, x11
00dc  540018c1  b.ne      +0x3f4
00e0  d28000aa  mov       x10, #0x5
00e4  d280006b  mov       x11, #0x3
00e8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00ec  f82a78cb  str       x11, [x6, x10, lsl #3]
00f0  d28000ca  mov       x10, #0x6
00f4  d280000b  mov       x11, #0x0
00f8  f82a78cb  str       x11, [x6, x10, lsl #3]
00fc  d28000ea  mov       x10, #0x7
0100  d280008b  mov       x11, #0x4
0104  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0108  f82a78cb  str       x11, [x6, x10, lsl #3]
010c  d280010a  mov       x10, #0x8
0110  d28000eb  mov       x11, #0x7
0114  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0118  f82a78cb  str       x11, [x6, x10, lsl #3]
011c  d280010b  mov       x11, #0x8
0120  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0124  cb0b002a  sub       x10, x1, x11
0128  d280002b  mov       x11, #0x1
012c  eb0b015f  cmp       x10, x11
0130  540015e3  b.lo      +0x3ec
0134  d280012a  mov       x10, #0x9
0138  d280010b  mov       x11, #0x8
013c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0140  9100056b  add       x11, x11, #0x1
0144  f82a78cb  str       x11, [x6, x10, lsl #3]
0148  d280014a  mov       x10, #0xa
014c  d280004b  mov       x11, #0x2
0150  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0154  f82a78cb  str       x11, [x6, x10, lsl #3]
0158  d280016a  mov       x10, #0xb
015c  d280012b  mov       x11, #0x9
0160  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0164  f82a78cb  str       x11, [x6, x10, lsl #3]
0168  d280010a  mov       x10, #0x8
016c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0170  d280014b  mov       x11, #0xa
0174  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0178  eb0b015f  cmp       x10, x11
017c  9a9f27ea  cset      x10, lo
0180  d280000b  mov       x11, #0x0
0184  eb0b015f  cmp       x10, x11
0188  9a9f17ea  cset      x10, eq
018c  d280000b  mov       x11, #0x0
0190  eb0b015f  cmp       x10, x11
0194  9a9f17ea  cset      x10, eq
0198  d280010b  mov       x11, #0x8
019c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01a0  d280012c  mov       x12, #0x9
01a4  f86c78cc  ldr       x12, [x6, x12, lsl #3]
01a8  eb0c017f  cmp       x11, x12
01ac  9a9f17eb  cset      x11, eq
01b0  d280000c  mov       x12, #0x0
01b4  eb0c017f  cmp       x11, x12
01b8  9a9f17eb  cset      x11, eq
01bc  8b0b014a  add       x10, x10, x11
01c0  d280004b  mov       x11, #0x2
01c4  eb0b015f  cmp       x10, x11
01c8  9a9f17ea  cset      x10, eq
01cc  d280000b  mov       x11, #0x0
01d0  eb0b015f  cmp       x10, x11
01d4  54000081  b.ne      +0x1e4
01d8  d280016a  mov       x10, #0xb
01dc  d280000b  mov       x11, #0x0
01e0  f82a78cb  str       x11, [x6, x10, lsl #3]
01e4  d280018a  mov       x10, #0xc
01e8  d280016b  mov       x11, #0xb
01ec  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01f0  f82a78cb  str       x11, [x6, x10, lsl #3]
01f4  d28000ea  mov       x10, #0x7
01f8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01fc  d280014b  mov       x11, #0xa
0200  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0204  eb0b015f  cmp       x10, x11
0208  9a9f27ea  cset      x10, lo
020c  d280000b  mov       x11, #0x0
0210  eb0b015f  cmp       x10, x11
0214  9a9f17ea  cset      x10, eq
0218  d280000b  mov       x11, #0x0
021c  eb0b015f  cmp       x10, x11
0220  9a9f17ea  cset      x10, eq
0224  d280018c  mov       x12, #0xc
0228  f86c78cc  ldr       x12, [x6, x12, lsl #3]
022c  cb0c002b  sub       x11, x1, x12
0230  d280014c  mov       x12, #0xa
0234  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0238  eb0c017f  cmp       x11, x12
023c  9a9f27eb  cset      x11, lo
0240  d280000c  mov       x12, #0x0
0244  eb0c017f  cmp       x11, x12
0248  9a9f17eb  cset      x11, eq
024c  d280000c  mov       x12, #0x0
0250  eb0c017f  cmp       x11, x12
0254  9a9f17eb  cset      x11, eq
0258  8b0b014a  add       x10, x10, x11
025c  d280004b  mov       x11, #0x2
0260  eb0b015f  cmp       x10, x11
0264  9a9f17ea  cset      x10, eq
0268  d280000b  mov       x11, #0x0
026c  eb0b015f  cmp       x10, x11
0270  54000b21  b.ne      +0x3d4
0274  d28000ea  mov       x10, #0x7
0278  f86a78ca  ldr       x10, [x6, x10, lsl #3]
027c  d28000cb  mov       x11, #0x6
0280  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0284  cb0b014a  sub       x10, x10, x11
0288  d280014b  mov       x11, #0xa
028c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0290  eb0b015f  cmp       x10, x11
0294  54000942  b.hs      +0x3bc
0298  d28001aa  mov       x10, #0xd
029c  d280018b  mov       x11, #0xc
02a0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02a4  d280014c  mov       x12, #0xa
02a8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02ac  8b0c016b  add       x11, x11, x12
02b0  f82a78cb  str       x11, [x6, x10, lsl #3]
02b4  d280018a  mov       x10, #0xc
02b8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02bc  d280000b  mov       x11, #0x0
02c0  eb0b015f  cmp       x10, x11
02c4  9a9f17ea  cset      x10, eq
02c8  d280000b  mov       x11, #0x0
02cc  eb0b015f  cmp       x10, x11
02d0  9a9f17ea  cset      x10, eq
02d4  d280000b  mov       x11, #0x0
02d8  d28000ac  mov       x12, #0x5
02dc  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02e0  eb0c017f  cmp       x11, x12
02e4  9a9f27eb  cset      x11, lo
02e8  8b0b014a  add       x10, x10, x11
02ec  d280004b  mov       x11, #0x2
02f0  eb0b015f  cmp       x10, x11
02f4  54000541  b.ne      +0x39c
02f8  d28000cb  mov       x11, #0x6
02fc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0300  8b0b000d  add       x13, x0, x11
0304  d28000ca  mov       x10, #0x6
0308  f86a78ca  ldr       x10, [x6, x10, lsl #3]
030c  d28000ab  mov       x11, #0x5
0310  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0314  8b0b014a  add       x10, x10, x11
0318  d28000cb  mov       x11, #0x6
031c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0320  cb0b014e  sub       x14, x10, x11
0324  d280000f  mov       x15, #0x0
0328  d280018b  mov       x11, #0xc
032c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0330  8b0b0002  add       x2, x0, x11
0334  d280018a  mov       x10, #0xc
0338  f86a78ca  ldr       x10, [x6, x10, lsl #3]
033c  d28000ab  mov       x11, #0x5
0340  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0344  8b0b014a  add       x10, x10, x11
0348  d280018b  mov       x11, #0xc
034c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0350  cb0b0143  sub       x3, x10, x11
0354  d28000aa  mov       x10, #0x5
0358  f86a78c4  ldr       x4, [x6, x10, lsl #3]
035c  aa0203f5  mov       x21, x2
0360  aa0303f6  mov       x22, x3
0364  aa0403f7  mov       x23, x4
0368  aa0603f9  mov       x25, x6
036c  aa0d03e0  mov       x0, x13
0370  aa0e03e1  mov       x1, x14
0374  aa0f03e2  mov       x2, x15
0378  aa1503e3  mov       x3, x21
037c  aa1603e4  mov       x4, x22
0380  aa0f03e5  mov       x5, x15
0384  aa1703e6  mov       x6, x23
0388  d63f03a0  blr       x29
038c  aa1903e6  mov       x6, x25
0390  aa0003e2  mov       x2, x0
0394  d28001ca  mov       x10, #0xe
0398  f82a78c2  str       x2, [x6, x10, lsl #3]
039c  d28000ca  mov       x10, #0x6
03a0  d280018b  mov       x11, #0xc
03a4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03a8  f82a78cb  str       x11, [x6, x10, lsl #3]
03ac  d28000ea  mov       x10, #0x7
03b0  d28001ab  mov       x11, #0xd
03b4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03b8  f82a78cb  str       x11, [x6, x10, lsl #3]
03bc  d28000ea  mov       x10, #0x7
03c0  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03c4  d28000cb  mov       x11, #0x6
03c8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03cc  cb0b0145  sub       x5, x10, x11
03d0  14000006  b         +0x3e8
03d4  d28000ea  mov       x10, #0x7
03d8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03dc  d28000cb  mov       x11, #0x6
03e0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03e4  cb0b0145  sub       x5, x10, x11
03e8  14000002  b         +0x3f0
03ec  d2800005  mov       x5, #0x0
03f0  14000002  b         +0x3f8
03f4  d2800005  mov       x5, #0x0
03f8  aa0503e0  mov       x0, x5
03fc  f94003f5  ldr       x21, [sp]
0400  f94007f6  ldr       x22, [sp, #0x8]
0404  f9400bf7  ldr       x23, [sp, #0x10]
0408  f9400ff9  ldr       x25, [sp, #0x18]
040c  f94013fd  ldr       x29, [sp, #0x20]
0410  f94017fe  ldr       x30, [sp, #0x28]
0414  910383ff  add       sp, sp, #0xe0
0418  d65f03c0  ret
041c  14000001  b         +0x420
0420  14000001  b         +0x424
0424  d2800008  mov       x8, #0x0
0428  eb06011f  cmp       x8, x6
042c  540001e2  b.hs      +0x468
0430  8b0800aa  add       x10, x5, x8
0434  8b08004b  add       x11, x2, x8
0438  d280010c  mov       x12, #0x8
043c  cb0800cd  sub       x13, x6, x8
0440  eb0c01bf  cmp       x13, x12
0444  540000a3  b.lo      +0x458
0448  f86b680b  ldr       x11, [x0, x11]
044c  f82a686b  str       x11, [x3, x10]
0450  91002108  add       x8, x8, #0x8
0454  17fffff5  b         +0x428
0458  386b680b  ldrb      w11, [x0, x11]
045c  382a686b  strb      w11, [x3, x10]
0460  91000508  add       x8, x8, #0x1
0464  17fffff1  b         +0x428
0468  aa0603e0  mov       x0, x6
046c  d65f03c0  ret

reserve_reserve64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000027dc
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
0038  f90003f5  str       x21, [sp]
003c  f90007f6  str       x22, [sp, #0x8]
0040  f9000bf7  str       x23, [sp, #0x10]
0044  f9000ff9  str       x25, [sp, #0x18]
0048  f90013fd  str       x29, [sp, #0x20]
004c  f90017fe  str       x30, [sp, #0x28]
0050  10001ebd  adr       x29, 0x100002bd4
0054  910183e6  add       x6, sp, #0x60
0058  d280000a  mov       x10, #0x0
005c  f82a78c2  str       x2, [x6, x10, lsl #3]
0060  d280002a  mov       x10, #0x1
0064  f82a78c3  str       x3, [x6, x10, lsl #3]
0068  d280004a  mov       x10, #0x2
006c  f82a78c4  str       x4, [x6, x10, lsl #3]
0070  d280006a  mov       x10, #0x3
0074  d280000b  mov       x11, #0x0
0078  f86b78cb  ldr       x11, [x6, x11, lsl #3]
007c  f82a78cb  str       x11, [x6, x10, lsl #3]
0080  d280008a  mov       x10, #0x4
0084  d280002b  mov       x11, #0x1
0088  f86b78cb  ldr       x11, [x6, x11, lsl #3]
008c  f82a78cb  str       x11, [x6, x10, lsl #3]
0090  d280008a  mov       x10, #0x4
0094  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0098  d280006b  mov       x11, #0x3
009c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00a0  eb0b015f  cmp       x10, x11
00a4  9a9f27ea  cset      x10, lo
00a8  d280000b  mov       x11, #0x0
00ac  eb0b015f  cmp       x10, x11
00b0  9a9f17ea  cset      x10, eq
00b4  d280008c  mov       x12, #0x4
00b8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
00bc  eb0c003f  cmp       x1, x12
00c0  9a9f27eb  cset      x11, lo
00c4  d280000c  mov       x12, #0x0
00c8  eb0c017f  cmp       x11, x12
00cc  9a9f17eb  cset      x11, eq
00d0  8b0b014a  add       x10, x10, x11
00d4  d280004b  mov       x11, #0x2
00d8  eb0b015f  cmp       x10, x11
00dc  54001901  b.ne      +0x3fc
00e0  d28000aa  mov       x10, #0x5
00e4  d280006b  mov       x11, #0x3
00e8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00ec  f82a78cb  str       x11, [x6, x10, lsl #3]
00f0  d28000ca  mov       x10, #0x6
00f4  d280000b  mov       x11, #0x0
00f8  f82a78cb  str       x11, [x6, x10, lsl #3]
00fc  d28000ea  mov       x10, #0x7
0100  d280008b  mov       x11, #0x4
0104  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0108  f82a78cb  str       x11, [x6, x10, lsl #3]
010c  d280010a  mov       x10, #0x8
0110  d28000eb  mov       x11, #0x7
0114  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0118  f82a78cb  str       x11, [x6, x10, lsl #3]
011c  d280010b  mov       x11, #0x8
0120  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0124  cb0b002a  sub       x10, x1, x11
0128  d280002b  mov       x11, #0x1
012c  eb0b015f  cmp       x10, x11
0130  54001623  b.lo      +0x3f4
0134  d280012a  mov       x10, #0x9
0138  d280010b  mov       x11, #0x8
013c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0140  9100056b  add       x11, x11, #0x1
0144  f82a78cb  str       x11, [x6, x10, lsl #3]
0148  d280014a  mov       x10, #0xa
014c  d280004b  mov       x11, #0x2
0150  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0154  f82a78cb  str       x11, [x6, x10, lsl #3]
0158  d280016a  mov       x10, #0xb
015c  d280012b  mov       x11, #0x9
0160  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0164  f82a78cb  str       x11, [x6, x10, lsl #3]
0168  d280010a  mov       x10, #0x8
016c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0170  d280014b  mov       x11, #0xa
0174  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0178  eb0b015f  cmp       x10, x11
017c  9a9f27ea  cset      x10, lo
0180  d280000b  mov       x11, #0x0
0184  eb0b015f  cmp       x10, x11
0188  9a9f17ea  cset      x10, eq
018c  d280000b  mov       x11, #0x0
0190  eb0b015f  cmp       x10, x11
0194  9a9f17ea  cset      x10, eq
0198  d280010b  mov       x11, #0x8
019c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01a0  d280012c  mov       x12, #0x9
01a4  f86c78cc  ldr       x12, [x6, x12, lsl #3]
01a8  eb0c017f  cmp       x11, x12
01ac  9a9f17eb  cset      x11, eq
01b0  d280000c  mov       x12, #0x0
01b4  eb0c017f  cmp       x11, x12
01b8  9a9f17eb  cset      x11, eq
01bc  8b0b014a  add       x10, x10, x11
01c0  d280004b  mov       x11, #0x2
01c4  eb0b015f  cmp       x10, x11
01c8  9a9f17ea  cset      x10, eq
01cc  d280000b  mov       x11, #0x0
01d0  eb0b015f  cmp       x10, x11
01d4  54000081  b.ne      +0x1e4
01d8  d280016a  mov       x10, #0xb
01dc  d280000b  mov       x11, #0x0
01e0  f82a78cb  str       x11, [x6, x10, lsl #3]
01e4  d280018a  mov       x10, #0xc
01e8  d280016b  mov       x11, #0xb
01ec  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01f0  f82a78cb  str       x11, [x6, x10, lsl #3]
01f4  d28000ea  mov       x10, #0x7
01f8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01fc  d280014b  mov       x11, #0xa
0200  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0204  eb0b015f  cmp       x10, x11
0208  9a9f27ea  cset      x10, lo
020c  d280000b  mov       x11, #0x0
0210  eb0b015f  cmp       x10, x11
0214  9a9f17ea  cset      x10, eq
0218  d280000b  mov       x11, #0x0
021c  eb0b015f  cmp       x10, x11
0220  9a9f17ea  cset      x10, eq
0224  d280018c  mov       x12, #0xc
0228  f86c78cc  ldr       x12, [x6, x12, lsl #3]
022c  cb0c002b  sub       x11, x1, x12
0230  d280014c  mov       x12, #0xa
0234  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0238  eb0c017f  cmp       x11, x12
023c  9a9f27eb  cset      x11, lo
0240  d280000c  mov       x12, #0x0
0244  eb0c017f  cmp       x11, x12
0248  9a9f17eb  cset      x11, eq
024c  d280000c  mov       x12, #0x0
0250  eb0c017f  cmp       x11, x12
0254  9a9f17eb  cset      x11, eq
0258  8b0b014a  add       x10, x10, x11
025c  d280004b  mov       x11, #0x2
0260  eb0b015f  cmp       x10, x11
0264  9a9f17ea  cset      x10, eq
0268  d280000b  mov       x11, #0x0
026c  eb0b015f  cmp       x10, x11
0270  54000b61  b.ne      +0x3dc
0274  d28000ea  mov       x10, #0x7
0278  f86a78ca  ldr       x10, [x6, x10, lsl #3]
027c  d28000cb  mov       x11, #0x6
0280  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0284  cb0b014a  sub       x10, x10, x11
0288  d280014b  mov       x11, #0xa
028c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0290  eb0b015f  cmp       x10, x11
0294  54000982  b.hs      +0x3c4
0298  d28001aa  mov       x10, #0xd
029c  d280018b  mov       x11, #0xc
02a0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02a4  d280014c  mov       x12, #0xa
02a8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02ac  8b0c016b  add       x11, x11, x12
02b0  f82a78cb  str       x11, [x6, x10, lsl #3]
02b4  d280018a  mov       x10, #0xc
02b8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02bc  d280000b  mov       x11, #0x0
02c0  eb0b015f  cmp       x10, x11
02c4  9a9f17ea  cset      x10, eq
02c8  d280000b  mov       x11, #0x0
02cc  eb0b015f  cmp       x10, x11
02d0  9a9f17ea  cset      x10, eq
02d4  d280000b  mov       x11, #0x0
02d8  d28000ac  mov       x12, #0x5
02dc  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02e0  eb0c017f  cmp       x11, x12
02e4  9a9f27eb  cset      x11, lo
02e8  8b0b014a  add       x10, x10, x11
02ec  d280004b  mov       x11, #0x2
02f0  eb0b015f  cmp       x10, x11
02f4  54000581  b.ne      +0x3a4
02f8  d28000cc  mov       x12, #0x6
02fc  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0300  d37df18b  lsl       x11, x12, #3
0304  8b0b000d  add       x13, x0, x11
0308  d28000ca  mov       x10, #0x6
030c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0310  d28000ab  mov       x11, #0x5
0314  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0318  8b0b014a  add       x10, x10, x11
031c  d28000cb  mov       x11, #0x6
0320  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0324  cb0b014e  sub       x14, x10, x11
0328  d280000f  mov       x15, #0x0
032c  d280018c  mov       x12, #0xc
0330  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0334  d37df18b  lsl       x11, x12, #3
0338  8b0b0002  add       x2, x0, x11
033c  d280018a  mov       x10, #0xc
0340  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0344  d28000ab  mov       x11, #0x5
0348  f86b78cb  ldr       x11, [x6, x11, lsl #3]
034c  8b0b014a  add       x10, x10, x11
0350  d280018b  mov       x11, #0xc
0354  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0358  cb0b0143  sub       x3, x10, x11
035c  d28000aa  mov       x10, #0x5
0360  f86a78c4  ldr       x4, [x6, x10, lsl #3]
0364  aa0203f5  mov       x21, x2
0368  aa0303f6  mov       x22, x3
036c  aa0403f7  mov       x23, x4
0370  aa0603f9  mov       x25, x6
0374  aa0d03e0  mov       x0, x13
0378  aa0e03e1  mov       x1, x14
037c  aa0f03e2  mov       x2, x15
0380  aa1503e3  mov       x3, x21
0384  aa1603e4  mov       x4, x22
0388  aa0f03e5  mov       x5, x15
038c  aa1703e6  mov       x6, x23
0390  d63f03a0  blr       x29
0394  aa1903e6  mov       x6, x25
0398  aa0003e2  mov       x2, x0
039c  d28001ca  mov       x10, #0xe
03a0  f82a78c2  str       x2, [x6, x10, lsl #3]
03a4  d28000ca  mov       x10, #0x6
03a8  d280018b  mov       x11, #0xc
03ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03b0  f82a78cb  str       x11, [x6, x10, lsl #3]
03b4  d28000ea  mov       x10, #0x7
03b8  d28001ab  mov       x11, #0xd
03bc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03c0  f82a78cb  str       x11, [x6, x10, lsl #3]
03c4  d28000ea  mov       x10, #0x7
03c8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03cc  d28000cb  mov       x11, #0x6
03d0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03d4  cb0b0145  sub       x5, x10, x11
03d8  14000006  b         +0x3f0
03dc  d28000ea  mov       x10, #0x7
03e0  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03e4  d28000cb  mov       x11, #0x6
03e8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03ec  cb0b0145  sub       x5, x10, x11
03f0  14000002  b         +0x3f8
03f4  d2800005  mov       x5, #0x0
03f8  14000002  b         +0x400
03fc  d2800005  mov       x5, #0x0
0400  aa0503e0  mov       x0, x5
0404  f94003f5  ldr       x21, [sp]
0408  f94007f6  ldr       x22, [sp, #0x8]
040c  f9400bf7  ldr       x23, [sp, #0x10]
0410  f9400ff9  ldr       x25, [sp, #0x18]
0414  f94013fd  ldr       x29, [sp, #0x20]
0418  f94017fe  ldr       x30, [sp, #0x28]
041c  910383ff  add       sp, sp, #0xe0
0420  d65f03c0  ret
0424  14000001  b         +0x428
0428  14000001  b         +0x42c
042c  d2800008  mov       x8, #0x0
0430  eb06011f  cmp       x8, x6
0434  54000222  b.hs      +0x478
0438  8b0800aa  add       x10, x5, x8
043c  8b08004b  add       x11, x2, x8
0440  d280004c  mov       x12, #0x2
0444  cb0800cd  sub       x13, x6, x8
0448  eb0c01bf  cmp       x13, x12
044c  540000e3  b.lo      +0x468
0450  8b0b0c0c  add       x12, x0, x11, lsl #3
0454  a940358b  ldp       x11, x13, [x12]
0458  8b0a0c6c  add       x12, x3, x10, lsl #3
045c  a900358b  stp       x11, x13, [x12]
0460  91000908  add       x8, x8, #0x2
0464  17fffff3  b         +0x430
0468  f86b780b  ldr       x11, [x0, x11, lsl #3]
046c  f82a786b  str       x11, [x3, x10, lsl #3]
0470  91000508  add       x8, x8, #0x1
0474  17ffffef  b         +0x430
0478  aa0603e0  mov       x0, x6
047c  d65f03c0  ret
