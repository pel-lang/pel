bench_floor:
0000  d65f03c0  ret

reserve_append8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007f4  str       x20, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  1000075d  adr       x29, 0x100001b7c
0018  eb02007f  cmp       x3, x2
001c  9a9f27ea  cset      x10, lo
0020  d280000b  mov       x11, #0x0
0024  eb0b015f  cmp       x10, x11
0028  9a9f17ea  cset      x10, eq
002c  eb03003f  cmp       x1, x3
0030  9a9f27eb  cset      x11, lo
0034  d280000c  mov       x12, #0x0
0038  eb0c017f  cmp       x11, x12
003c  9a9f17eb  cset      x11, eq
0040  8b0b014a  add       x10, x10, x11
0044  d280004b  mov       x11, #0x2
0048  eb0b015f  cmp       x10, x11
004c  54000481  b.ne      +0xdc
0050  aa0203e7  mov       x7, x2
0054  aa0303e8  mov       x8, x3
0058  d2800009  mov       x9, #0x0
005c  d280000b  mov       x11, #0x0
0060  eb0b013f  cmp       x9, x11
0064  9a9f17ea  cset      x10, eq
0068  cb0200eb  sub       x11, x7, x2
006c  eb05017f  cmp       x11, x5
0070  9a9f27eb  cset      x11, lo
0074  8b0b014a  add       x10, x10, x11
0078  d280004b  mov       x11, #0x2
007c  eb0b015f  cmp       x10, x11
0080  540002a1  b.ne      +0xd4
0084  eb0100ff  cmp       x7, x1
0088  54000061  b.ne      +0x94
008c  d2800029  mov       x9, #0x1
0090  14000010  b         +0xd0
0094  910004f3  add       x19, x7, #0x1
0098  eb13003f  cmp       x1, x19
009c  540001a3  b.lo      +0xd0
00a0  eb13011f  cmp       x8, x19
00a4  54000042  b.hs      +0xac
00a8  aa1303e8  mov       x8, x19
00ac  eb0800ff  cmp       x7, x8
00b0  540000e2  b.hs      +0xcc
00b4  cb0200ea  sub       x10, x7, x2
00b8  386a6894  ldrb      w20, [x4, x10]
00bc  910004e7  add       x7, x7, #0x1
00c0  d10004ea  sub       x10, x7, #0x1
00c4  382a6814  strb      w20, [x0, x10]
00c8  14000001  b         +0xcc
00cc  14000001  b         +0xd0
00d0  17ffffe3  b         +0x5c
00d4  aa0703e6  mov       x6, x7
00d8  14000002  b         +0xe0
00dc  d2800006  mov       x6, #0x0
00e0  aa0603e0  mov       x0, x6
00e4  f94003f3  ldr       x19, [sp]
00e8  f94007f4  ldr       x20, [sp, #0x8]
00ec  f9400bfd  ldr       x29, [sp, #0x10]
00f0  f9400ffe  ldr       x30, [sp, #0x18]
00f4  910183ff  add       sp, sp, #0x60
00f8  d65f03c0  ret

reserve_append64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007f4  str       x20, [sp, #0x8]
000c  f9000bfd  str       x29, [sp, #0x10]
0010  f9000ffe  str       x30, [sp, #0x18]
0014  1000075d  adr       x29, 0x100001a7c
0018  eb02007f  cmp       x3, x2
001c  9a9f27ea  cset      x10, lo
0020  d280000b  mov       x11, #0x0
0024  eb0b015f  cmp       x10, x11
0028  9a9f17ea  cset      x10, eq
002c  eb03003f  cmp       x1, x3
0030  9a9f27eb  cset      x11, lo
0034  d280000c  mov       x12, #0x0
0038  eb0c017f  cmp       x11, x12
003c  9a9f17eb  cset      x11, eq
0040  8b0b014a  add       x10, x10, x11
0044  d280004b  mov       x11, #0x2
0048  eb0b015f  cmp       x10, x11
004c  54000481  b.ne      +0xdc
0050  aa0203e7  mov       x7, x2
0054  aa0303e8  mov       x8, x3
0058  d2800009  mov       x9, #0x0
005c  d280000b  mov       x11, #0x0
0060  eb0b013f  cmp       x9, x11
0064  9a9f17ea  cset      x10, eq
0068  cb0200eb  sub       x11, x7, x2
006c  eb05017f  cmp       x11, x5
0070  9a9f27eb  cset      x11, lo
0074  8b0b014a  add       x10, x10, x11
0078  d280004b  mov       x11, #0x2
007c  eb0b015f  cmp       x10, x11
0080  540002a1  b.ne      +0xd4
0084  eb0100ff  cmp       x7, x1
0088  54000061  b.ne      +0x94
008c  d2800029  mov       x9, #0x1
0090  14000010  b         +0xd0
0094  910004f3  add       x19, x7, #0x1
0098  eb13003f  cmp       x1, x19
009c  540001a3  b.lo      +0xd0
00a0  eb13011f  cmp       x8, x19
00a4  54000042  b.hs      +0xac
00a8  aa1303e8  mov       x8, x19
00ac  eb0800ff  cmp       x7, x8
00b0  540000e2  b.hs      +0xcc
00b4  cb0200ea  sub       x10, x7, x2
00b8  f86a7894  ldr       x20, [x4, x10, lsl #3]
00bc  910004e7  add       x7, x7, #0x1
00c0  d10004ea  sub       x10, x7, #0x1
00c4  f82a7814  str       x20, [x0, x10, lsl #3]
00c8  14000001  b         +0xcc
00cc  14000001  b         +0xd0
00d0  17ffffe3  b         +0x5c
00d4  aa0703e6  mov       x6, x7
00d8  14000002  b         +0xe0
00dc  d2800006  mov       x6, #0x0
00e0  aa0603e0  mov       x0, x6
00e4  f94003f3  ldr       x19, [sp]
00e8  f94007f4  ldr       x20, [sp, #0x8]
00ec  f9400bfd  ldr       x29, [sp, #0x10]
00f0  f9400ffe  ldr       x30, [sp, #0x18]
00f4  910183ff  add       sp, sp, #0x60
00f8  d65f03c0  ret

reserve_extend8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000053d  adr       x29, 0x100001ce0
0010  eb02007f  cmp       x3, x2
0014  9a9f27ea  cset      x10, lo
0018  d280000b  mov       x11, #0x0
001c  eb0b015f  cmp       x10, x11
0020  9a9f17ea  cset      x10, eq
0024  eb03003f  cmp       x1, x3
0028  9a9f27eb  cset      x11, lo
002c  d280000c  mov       x12, #0x0
0030  eb0c017f  cmp       x11, x12
0034  9a9f17eb  cset      x11, eq
0038  8b0b014a  add       x10, x10, x11
003c  d280004b  mov       x11, #0x2
0040  eb0b015f  cmp       x10, x11
0044  540002a1  b.ne      +0x98
0048  aa0203e7  mov       x7, x2
004c  aa0303e8  mov       x8, x3
0050  eb0400ff  cmp       x7, x4
0054  540001e2  b.hs      +0x90
0058  910004e9  add       x9, x7, #0x1
005c  eb09003f  cmp       x1, x9
0060  54000163  b.lo      +0x8c
0064  eb09011f  cmp       x8, x9
0068  54000042  b.hs      +0x70
006c  aa0903e8  mov       x8, x9
0070  eb0800ff  cmp       x7, x8
0074  540000a2  b.hs      +0x88
0078  910004e7  add       x7, x7, #0x1
007c  d10004ea  sub       x10, x7, #0x1
0080  382a6805  strb      w5, [x0, x10]
0084  14000001  b         +0x88
0088  14000001  b         +0x8c
008c  17fffff1  b         +0x50
0090  aa0703e6  mov       x6, x7
0094  14000002  b         +0x9c
0098  d2800006  mov       x6, #0x0
009c  aa0603e0  mov       x0, x6
00a0  f94003fd  ldr       x29, [sp]
00a4  f94007fe  ldr       x30, [sp, #0x8]
00a8  910183ff  add       sp, sp, #0x60
00ac  d65f03c0  ret

reserve_extend64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000053d  adr       x29, 0x100001c30
0010  eb02007f  cmp       x3, x2
0014  9a9f27ea  cset      x10, lo
0018  d280000b  mov       x11, #0x0
001c  eb0b015f  cmp       x10, x11
0020  9a9f17ea  cset      x10, eq
0024  eb03003f  cmp       x1, x3
0028  9a9f27eb  cset      x11, lo
002c  d280000c  mov       x12, #0x0
0030  eb0c017f  cmp       x11, x12
0034  9a9f17eb  cset      x11, eq
0038  8b0b014a  add       x10, x10, x11
003c  d280004b  mov       x11, #0x2
0040  eb0b015f  cmp       x10, x11
0044  540002a1  b.ne      +0x98
0048  aa0203e7  mov       x7, x2
004c  aa0303e8  mov       x8, x3
0050  eb0400ff  cmp       x7, x4
0054  540001e2  b.hs      +0x90
0058  910004e9  add       x9, x7, #0x1
005c  eb09003f  cmp       x1, x9
0060  54000163  b.lo      +0x8c
0064  eb09011f  cmp       x8, x9
0068  54000042  b.hs      +0x70
006c  aa0903e8  mov       x8, x9
0070  eb0800ff  cmp       x7, x8
0074  540000a2  b.hs      +0x88
0078  910004e7  add       x7, x7, #0x1
007c  d10004ea  sub       x10, x7, #0x1
0080  f82a7805  str       x5, [x0, x10, lsl #3]
0084  14000001  b         +0x88
0088  14000001  b         +0x8c
008c  17fffff1  b         +0x50
0090  aa0703e6  mov       x6, x7
0094  14000002  b         +0x9c
0098  d2800006  mov       x6, #0x0
009c  aa0603e0  mov       x0, x6
00a0  f94003fd  ldr       x29, [sp]
00a4  f94007fe  ldr       x30, [sp, #0x8]
00a8  910183ff  add       sp, sp, #0x60
00ac  d65f03c0  ret

reserve_insert8:
0000  d103c3ff  sub       sp, sp, #0xf0
0004  f90003f3  str       x19, [sp]
0008  f90007f5  str       x21, [sp, #0x8]
000c  f9000bf6  str       x22, [sp, #0x10]
0010  f9000ff7  str       x23, [sp, #0x18]
0014  f90013fa  str       x26, [sp, #0x20]
0018  f90017fd  str       x29, [sp, #0x28]
001c  f9001bfe  str       x30, [sp, #0x30]
0020  100021fd  adr       x29, 0x1000025fc
0024  910183e7  add       x7, sp, #0x60
0028  d280000a  mov       x10, #0x0
002c  f82a78e2  str       x2, [x7, x10, lsl #3]
0030  d280002a  mov       x10, #0x1
0034  f82a78e3  str       x3, [x7, x10, lsl #3]
0038  d280004a  mov       x10, #0x2
003c  f82a78e4  str       x4, [x7, x10, lsl #3]
0040  d280006a  mov       x10, #0x3
0044  f82a78e5  str       x5, [x7, x10, lsl #3]
0048  d280008a  mov       x10, #0x4
004c  d280000b  mov       x11, #0x0
0050  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0054  f82a78eb  str       x11, [x7, x10, lsl #3]
0058  d28000aa  mov       x10, #0x5
005c  d280002b  mov       x11, #0x1
0060  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0064  f82a78eb  str       x11, [x7, x10, lsl #3]
0068  d28000aa  mov       x10, #0x5
006c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0070  d280008b  mov       x11, #0x4
0074  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0078  eb0b015f  cmp       x10, x11
007c  9a9f27ea  cset      x10, lo
0080  d280000b  mov       x11, #0x0
0084  eb0b015f  cmp       x10, x11
0088  9a9f17ea  cset      x10, eq
008c  d28000ac  mov       x12, #0x5
0090  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0094  eb0c003f  cmp       x1, x12
0098  9a9f27eb  cset      x11, lo
009c  d280000c  mov       x12, #0x0
00a0  eb0c017f  cmp       x11, x12
00a4  9a9f17eb  cset      x11, eq
00a8  8b0b014a  add       x10, x10, x11
00ac  d280004b  mov       x11, #0x2
00b0  eb0b015f  cmp       x10, x11
00b4  54001be1  b.ne      +0x430
00b8  d28000ca  mov       x10, #0x6
00bc  d280008b  mov       x11, #0x4
00c0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00c4  f82a78eb  str       x11, [x7, x10, lsl #3]
00c8  d28000ea  mov       x10, #0x7
00cc  d280000b  mov       x11, #0x0
00d0  f82a78eb  str       x11, [x7, x10, lsl #3]
00d4  d280010a  mov       x10, #0x8
00d8  d28000ab  mov       x11, #0x5
00dc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00e0  f82a78eb  str       x11, [x7, x10, lsl #3]
00e4  d280012a  mov       x10, #0x9
00e8  d280010b  mov       x11, #0x8
00ec  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00f0  f82a78eb  str       x11, [x7, x10, lsl #3]
00f4  d280012b  mov       x11, #0x9
00f8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00fc  cb0b002a  sub       x10, x1, x11
0100  d280002b  mov       x11, #0x1
0104  eb0b015f  cmp       x10, x11
0108  54001903  b.lo      +0x428
010c  d280014a  mov       x10, #0xa
0110  d280012b  mov       x11, #0x9
0114  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0118  9100056b  add       x11, x11, #0x1
011c  f82a78eb  str       x11, [x7, x10, lsl #3]
0120  d280016a  mov       x10, #0xb
0124  d280004b  mov       x11, #0x2
0128  f86b78eb  ldr       x11, [x7, x11, lsl #3]
012c  f82a78eb  str       x11, [x7, x10, lsl #3]
0130  d280018a  mov       x10, #0xc
0134  d280014b  mov       x11, #0xa
0138  f86b78eb  ldr       x11, [x7, x11, lsl #3]
013c  f82a78eb  str       x11, [x7, x10, lsl #3]
0140  d280012a  mov       x10, #0x9
0144  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0148  d280016b  mov       x11, #0xb
014c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0150  eb0b015f  cmp       x10, x11
0154  9a9f27ea  cset      x10, lo
0158  d280000b  mov       x11, #0x0
015c  eb0b015f  cmp       x10, x11
0160  9a9f17ea  cset      x10, eq
0164  d280000b  mov       x11, #0x0
0168  eb0b015f  cmp       x10, x11
016c  9a9f17ea  cset      x10, eq
0170  d280012b  mov       x11, #0x9
0174  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0178  d280014c  mov       x12, #0xa
017c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0180  eb0c017f  cmp       x11, x12
0184  9a9f17eb  cset      x11, eq
0188  d280000c  mov       x12, #0x0
018c  eb0c017f  cmp       x11, x12
0190  9a9f17eb  cset      x11, eq
0194  8b0b014a  add       x10, x10, x11
0198  d280004b  mov       x11, #0x2
019c  eb0b015f  cmp       x10, x11
01a0  9a9f17ea  cset      x10, eq
01a4  d280000b  mov       x11, #0x0
01a8  eb0b015f  cmp       x10, x11
01ac  54000081  b.ne      +0x1bc
01b0  d280018a  mov       x10, #0xc
01b4  d280000b  mov       x11, #0x0
01b8  f82a78eb  str       x11, [x7, x10, lsl #3]
01bc  d28001aa  mov       x10, #0xd
01c0  d280018b  mov       x11, #0xc
01c4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01c8  f82a78eb  str       x11, [x7, x10, lsl #3]
01cc  d280010a  mov       x10, #0x8
01d0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01d4  d280016b  mov       x11, #0xb
01d8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01dc  eb0b015f  cmp       x10, x11
01e0  9a9f27ea  cset      x10, lo
01e4  d280000b  mov       x11, #0x0
01e8  eb0b015f  cmp       x10, x11
01ec  9a9f17ea  cset      x10, eq
01f0  d280000b  mov       x11, #0x0
01f4  eb0b015f  cmp       x10, x11
01f8  9a9f17ea  cset      x10, eq
01fc  d28001ac  mov       x12, #0xd
0200  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0204  cb0c002b  sub       x11, x1, x12
0208  d280016c  mov       x12, #0xb
020c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0210  eb0c017f  cmp       x11, x12
0214  9a9f27eb  cset      x11, lo
0218  d280000c  mov       x12, #0x0
021c  eb0c017f  cmp       x11, x12
0220  9a9f17eb  cset      x11, eq
0224  d280000c  mov       x12, #0x0
0228  eb0c017f  cmp       x11, x12
022c  9a9f17eb  cset      x11, eq
0230  8b0b014a  add       x10, x10, x11
0234  d280004b  mov       x11, #0x2
0238  eb0b015f  cmp       x10, x11
023c  9a9f17ea  cset      x10, eq
0240  d280000b  mov       x11, #0x0
0244  eb0b015f  cmp       x10, x11
0248  54000e01  b.ne      +0x408
024c  d280010a  mov       x10, #0x8
0250  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0254  d28000eb  mov       x11, #0x7
0258  f86b78eb  ldr       x11, [x7, x11, lsl #3]
025c  cb0b014a  sub       x10, x10, x11
0260  d280016b  mov       x11, #0xb
0264  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0268  eb0b015f  cmp       x10, x11
026c  540009a2  b.hs      +0x3a0
0270  d28001ca  mov       x10, #0xe
0274  d28001ab  mov       x11, #0xd
0278  f86b78eb  ldr       x11, [x7, x11, lsl #3]
027c  d280016c  mov       x12, #0xb
0280  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0284  8b0c016b  add       x11, x11, x12
0288  f82a78eb  str       x11, [x7, x10, lsl #3]
028c  d28001aa  mov       x10, #0xd
0290  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0294  d280000b  mov       x11, #0x0
0298  eb0b015f  cmp       x10, x11
029c  9a9f17ea  cset      x10, eq
02a0  d280000b  mov       x11, #0x0
02a4  eb0b015f  cmp       x10, x11
02a8  9a9f17ea  cset      x10, eq
02ac  d280000b  mov       x11, #0x0
02b0  d28000cc  mov       x12, #0x6
02b4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02b8  eb0c017f  cmp       x11, x12
02bc  9a9f27eb  cset      x11, lo
02c0  8b0b014a  add       x10, x10, x11
02c4  d280004b  mov       x11, #0x2
02c8  eb0b015f  cmp       x10, x11
02cc  540005a1  b.ne      +0x380
02d0  d28000eb  mov       x11, #0x7
02d4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02d8  8b0b000d  add       x13, x0, x11
02dc  d28000ea  mov       x10, #0x7
02e0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02e4  d28000cb  mov       x11, #0x6
02e8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02ec  8b0b014a  add       x10, x10, x11
02f0  d28000eb  mov       x11, #0x7
02f4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02f8  cb0b014e  sub       x14, x10, x11
02fc  d280000f  mov       x15, #0x0
0300  d28001ab  mov       x11, #0xd
0304  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0308  8b0b0002  add       x2, x0, x11
030c  d28001aa  mov       x10, #0xd
0310  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0314  d28000cb  mov       x11, #0x6
0318  f86b78eb  ldr       x11, [x7, x11, lsl #3]
031c  8b0b014a  add       x10, x10, x11
0320  d28001ab  mov       x11, #0xd
0324  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0328  cb0b0143  sub       x3, x10, x11
032c  d28000ca  mov       x10, #0x6
0330  f86a78e4  ldr       x4, [x7, x10, lsl #3]
0334  aa0003f3  mov       x19, x0
0338  aa0203f5  mov       x21, x2
033c  aa0303f6  mov       x22, x3
0340  aa0403f7  mov       x23, x4
0344  aa0703fa  mov       x26, x7
0348  aa0d03e0  mov       x0, x13
034c  aa0e03e1  mov       x1, x14
0350  aa0f03e2  mov       x2, x15
0354  aa1503e3  mov       x3, x21
0358  aa1603e4  mov       x4, x22
035c  aa0f03e5  mov       x5, x15
0360  aa1703e6  mov       x6, x23
0364  d63f03a0  blr       x29
0368  aa0003ea  mov       x10, x0
036c  aa1303e0  mov       x0, x19
0370  aa1a03e7  mov       x7, x26
0374  aa0a03e2  mov       x2, x10
0378  d28001ea  mov       x10, #0xf
037c  f82a78e2  str       x2, [x7, x10, lsl #3]
0380  d28000ea  mov       x10, #0x7
0384  d28001ab  mov       x11, #0xd
0388  f86b78eb  ldr       x11, [x7, x11, lsl #3]
038c  f82a78eb  str       x11, [x7, x10, lsl #3]
0390  d280010a  mov       x10, #0x8
0394  d28001cb  mov       x11, #0xe
0398  f86b78eb  ldr       x11, [x7, x11, lsl #3]
039c  f82a78eb  str       x11, [x7, x10, lsl #3]
03a0  d28000ca  mov       x10, #0x6
03a4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
03a8  d280010b  mov       x11, #0x8
03ac  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03b0  d28000ec  mov       x12, #0x7
03b4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
03b8  cb0c016b  sub       x11, x11, x12
03bc  eb0b015f  cmp       x10, x11
03c0  54000242  b.hs      +0x408
03c4  d280020a  mov       x10, #0x10
03c8  d280006b  mov       x11, #0x3
03cc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03d0  f82a78eb  str       x11, [x7, x10, lsl #3]
03d4  d28000ca  mov       x10, #0x6
03d8  f86a78eb  ldr       x11, [x7, x10, lsl #3]
03dc  9100056b  add       x11, x11, #0x1
03e0  f82a78eb  str       x11, [x7, x10, lsl #3]
03e4  d28000ea  mov       x10, #0x7
03e8  f86a78ea  ldr       x10, [x7, x10, lsl #3]
03ec  d28000cb  mov       x11, #0x6
03f0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03f4  d100056b  sub       x11, x11, #0x1
03f8  8b0b014a  add       x10, x10, x11
03fc  d280020b  mov       x11, #0x10
0400  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0404  382a680b  strb      w11, [x0, x10]
0408  d28000ea  mov       x10, #0x7
040c  f86a78eb  ldr       x11, [x7, x10, lsl #3]
0410  d28000cc  mov       x12, #0x6
0414  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0418  8b0c016b  add       x11, x11, x12
041c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0420  cb0a0166  sub       x6, x11, x10
0424  14000002  b         +0x42c
0428  d2800006  mov       x6, #0x0
042c  14000002  b         +0x434
0430  d2800006  mov       x6, #0x0
0434  aa0603e0  mov       x0, x6
0438  f94003f3  ldr       x19, [sp]
043c  f94007f5  ldr       x21, [sp, #0x8]
0440  f9400bf6  ldr       x22, [sp, #0x10]
0444  f9400ff7  ldr       x23, [sp, #0x18]
0448  f94013fa  ldr       x26, [sp, #0x20]
044c  f94017fd  ldr       x29, [sp, #0x28]
0450  f9401bfe  ldr       x30, [sp, #0x30]
0454  9103c3ff  add       sp, sp, #0xf0
0458  d65f03c0  ret
045c  14000001  b         +0x460
0460  14000001  b         +0x464
0464  d2800008  mov       x8, #0x0
0468  eb06011f  cmp       x8, x6
046c  540001e2  b.hs      +0x4a8
0470  8b0800aa  add       x10, x5, x8
0474  8b08004b  add       x11, x2, x8
0478  d280010c  mov       x12, #0x8
047c  cb0800cd  sub       x13, x6, x8
0480  eb0c01bf  cmp       x13, x12
0484  540000a3  b.lo      +0x498
0488  f86b680b  ldr       x11, [x0, x11]
048c  f82a686b  str       x11, [x3, x10]
0490  91002108  add       x8, x8, #0x8
0494  17fffff5  b         +0x468
0498  386b680b  ldrb      w11, [x0, x11]
049c  382a686b  strb      w11, [x3, x10]
04a0  91000508  add       x8, x8, #0x1
04a4  17fffff1  b         +0x468
04a8  aa0603e0  mov       x0, x6
04ac  d65f03c0  ret

reserve_insert64:
0000  d103c3ff  sub       sp, sp, #0xf0
0004  f90003f3  str       x19, [sp]
0008  f90007f5  str       x21, [sp, #0x8]
000c  f9000bf6  str       x22, [sp, #0x10]
0010  f9000ff7  str       x23, [sp, #0x18]
0014  f90013fa  str       x26, [sp, #0x20]
0018  f90017fd  str       x29, [sp, #0x28]
001c  f9001bfe  str       x30, [sp, #0x30]
0020  1000223d  adr       x29, 0x100002144
0024  910183e7  add       x7, sp, #0x60
0028  d280000a  mov       x10, #0x0
002c  f82a78e2  str       x2, [x7, x10, lsl #3]
0030  d280002a  mov       x10, #0x1
0034  f82a78e3  str       x3, [x7, x10, lsl #3]
0038  d280004a  mov       x10, #0x2
003c  f82a78e4  str       x4, [x7, x10, lsl #3]
0040  d280006a  mov       x10, #0x3
0044  f82a78e5  str       x5, [x7, x10, lsl #3]
0048  d280008a  mov       x10, #0x4
004c  d280000b  mov       x11, #0x0
0050  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0054  f82a78eb  str       x11, [x7, x10, lsl #3]
0058  d28000aa  mov       x10, #0x5
005c  d280002b  mov       x11, #0x1
0060  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0064  f82a78eb  str       x11, [x7, x10, lsl #3]
0068  d28000aa  mov       x10, #0x5
006c  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0070  d280008b  mov       x11, #0x4
0074  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0078  eb0b015f  cmp       x10, x11
007c  9a9f27ea  cset      x10, lo
0080  d280000b  mov       x11, #0x0
0084  eb0b015f  cmp       x10, x11
0088  9a9f17ea  cset      x10, eq
008c  d28000ac  mov       x12, #0x5
0090  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0094  eb0c003f  cmp       x1, x12
0098  9a9f27eb  cset      x11, lo
009c  d280000c  mov       x12, #0x0
00a0  eb0c017f  cmp       x11, x12
00a4  9a9f17eb  cset      x11, eq
00a8  8b0b014a  add       x10, x10, x11
00ac  d280004b  mov       x11, #0x2
00b0  eb0b015f  cmp       x10, x11
00b4  54001c21  b.ne      +0x438
00b8  d28000ca  mov       x10, #0x6
00bc  d280008b  mov       x11, #0x4
00c0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00c4  f82a78eb  str       x11, [x7, x10, lsl #3]
00c8  d28000ea  mov       x10, #0x7
00cc  d280000b  mov       x11, #0x0
00d0  f82a78eb  str       x11, [x7, x10, lsl #3]
00d4  d280010a  mov       x10, #0x8
00d8  d28000ab  mov       x11, #0x5
00dc  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00e0  f82a78eb  str       x11, [x7, x10, lsl #3]
00e4  d280012a  mov       x10, #0x9
00e8  d280010b  mov       x11, #0x8
00ec  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00f0  f82a78eb  str       x11, [x7, x10, lsl #3]
00f4  d280012b  mov       x11, #0x9
00f8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
00fc  cb0b002a  sub       x10, x1, x11
0100  d280002b  mov       x11, #0x1
0104  eb0b015f  cmp       x10, x11
0108  54001943  b.lo      +0x430
010c  d280014a  mov       x10, #0xa
0110  d280012b  mov       x11, #0x9
0114  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0118  9100056b  add       x11, x11, #0x1
011c  f82a78eb  str       x11, [x7, x10, lsl #3]
0120  d280016a  mov       x10, #0xb
0124  d280004b  mov       x11, #0x2
0128  f86b78eb  ldr       x11, [x7, x11, lsl #3]
012c  f82a78eb  str       x11, [x7, x10, lsl #3]
0130  d280018a  mov       x10, #0xc
0134  d280014b  mov       x11, #0xa
0138  f86b78eb  ldr       x11, [x7, x11, lsl #3]
013c  f82a78eb  str       x11, [x7, x10, lsl #3]
0140  d280012a  mov       x10, #0x9
0144  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0148  d280016b  mov       x11, #0xb
014c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0150  eb0b015f  cmp       x10, x11
0154  9a9f27ea  cset      x10, lo
0158  d280000b  mov       x11, #0x0
015c  eb0b015f  cmp       x10, x11
0160  9a9f17ea  cset      x10, eq
0164  d280000b  mov       x11, #0x0
0168  eb0b015f  cmp       x10, x11
016c  9a9f17ea  cset      x10, eq
0170  d280012b  mov       x11, #0x9
0174  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0178  d280014c  mov       x12, #0xa
017c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0180  eb0c017f  cmp       x11, x12
0184  9a9f17eb  cset      x11, eq
0188  d280000c  mov       x12, #0x0
018c  eb0c017f  cmp       x11, x12
0190  9a9f17eb  cset      x11, eq
0194  8b0b014a  add       x10, x10, x11
0198  d280004b  mov       x11, #0x2
019c  eb0b015f  cmp       x10, x11
01a0  9a9f17ea  cset      x10, eq
01a4  d280000b  mov       x11, #0x0
01a8  eb0b015f  cmp       x10, x11
01ac  54000081  b.ne      +0x1bc
01b0  d280018a  mov       x10, #0xc
01b4  d280000b  mov       x11, #0x0
01b8  f82a78eb  str       x11, [x7, x10, lsl #3]
01bc  d28001aa  mov       x10, #0xd
01c0  d280018b  mov       x11, #0xc
01c4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01c8  f82a78eb  str       x11, [x7, x10, lsl #3]
01cc  d280010a  mov       x10, #0x8
01d0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
01d4  d280016b  mov       x11, #0xb
01d8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
01dc  eb0b015f  cmp       x10, x11
01e0  9a9f27ea  cset      x10, lo
01e4  d280000b  mov       x11, #0x0
01e8  eb0b015f  cmp       x10, x11
01ec  9a9f17ea  cset      x10, eq
01f0  d280000b  mov       x11, #0x0
01f4  eb0b015f  cmp       x10, x11
01f8  9a9f17ea  cset      x10, eq
01fc  d28001ac  mov       x12, #0xd
0200  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0204  cb0c002b  sub       x11, x1, x12
0208  d280016c  mov       x12, #0xb
020c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0210  eb0c017f  cmp       x11, x12
0214  9a9f27eb  cset      x11, lo
0218  d280000c  mov       x12, #0x0
021c  eb0c017f  cmp       x11, x12
0220  9a9f17eb  cset      x11, eq
0224  d280000c  mov       x12, #0x0
0228  eb0c017f  cmp       x11, x12
022c  9a9f17eb  cset      x11, eq
0230  8b0b014a  add       x10, x10, x11
0234  d280004b  mov       x11, #0x2
0238  eb0b015f  cmp       x10, x11
023c  9a9f17ea  cset      x10, eq
0240  d280000b  mov       x11, #0x0
0244  eb0b015f  cmp       x10, x11
0248  54000e41  b.ne      +0x410
024c  d280010a  mov       x10, #0x8
0250  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0254  d28000eb  mov       x11, #0x7
0258  f86b78eb  ldr       x11, [x7, x11, lsl #3]
025c  cb0b014a  sub       x10, x10, x11
0260  d280016b  mov       x11, #0xb
0264  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0268  eb0b015f  cmp       x10, x11
026c  540009e2  b.hs      +0x3a8
0270  d28001ca  mov       x10, #0xe
0274  d28001ab  mov       x11, #0xd
0278  f86b78eb  ldr       x11, [x7, x11, lsl #3]
027c  d280016c  mov       x12, #0xb
0280  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0284  8b0c016b  add       x11, x11, x12
0288  f82a78eb  str       x11, [x7, x10, lsl #3]
028c  d28001aa  mov       x10, #0xd
0290  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0294  d280000b  mov       x11, #0x0
0298  eb0b015f  cmp       x10, x11
029c  9a9f17ea  cset      x10, eq
02a0  d280000b  mov       x11, #0x0
02a4  eb0b015f  cmp       x10, x11
02a8  9a9f17ea  cset      x10, eq
02ac  d280000b  mov       x11, #0x0
02b0  d28000cc  mov       x12, #0x6
02b4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02b8  eb0c017f  cmp       x11, x12
02bc  9a9f27eb  cset      x11, lo
02c0  8b0b014a  add       x10, x10, x11
02c4  d280004b  mov       x11, #0x2
02c8  eb0b015f  cmp       x10, x11
02cc  540005e1  b.ne      +0x388
02d0  d28000ec  mov       x12, #0x7
02d4  f86c78ec  ldr       x12, [x7, x12, lsl #3]
02d8  d37df18b  lsl       x11, x12, #3
02dc  8b0b000d  add       x13, x0, x11
02e0  d28000ea  mov       x10, #0x7
02e4  f86a78ea  ldr       x10, [x7, x10, lsl #3]
02e8  d28000cb  mov       x11, #0x6
02ec  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02f0  8b0b014a  add       x10, x10, x11
02f4  d28000eb  mov       x11, #0x7
02f8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
02fc  cb0b014e  sub       x14, x10, x11
0300  d280000f  mov       x15, #0x0
0304  d28001ac  mov       x12, #0xd
0308  f86c78ec  ldr       x12, [x7, x12, lsl #3]
030c  d37df18b  lsl       x11, x12, #3
0310  8b0b0002  add       x2, x0, x11
0314  d28001aa  mov       x10, #0xd
0318  f86a78ea  ldr       x10, [x7, x10, lsl #3]
031c  d28000cb  mov       x11, #0x6
0320  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0324  8b0b014a  add       x10, x10, x11
0328  d28001ab  mov       x11, #0xd
032c  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0330  cb0b0143  sub       x3, x10, x11
0334  d28000ca  mov       x10, #0x6
0338  f86a78e4  ldr       x4, [x7, x10, lsl #3]
033c  aa0003f3  mov       x19, x0
0340  aa0203f5  mov       x21, x2
0344  aa0303f6  mov       x22, x3
0348  aa0403f7  mov       x23, x4
034c  aa0703fa  mov       x26, x7
0350  aa0d03e0  mov       x0, x13
0354  aa0e03e1  mov       x1, x14
0358  aa0f03e2  mov       x2, x15
035c  aa1503e3  mov       x3, x21
0360  aa1603e4  mov       x4, x22
0364  aa0f03e5  mov       x5, x15
0368  aa1703e6  mov       x6, x23
036c  d63f03a0  blr       x29
0370  aa0003ea  mov       x10, x0
0374  aa1303e0  mov       x0, x19
0378  aa1a03e7  mov       x7, x26
037c  aa0a03e2  mov       x2, x10
0380  d28001ea  mov       x10, #0xf
0384  f82a78e2  str       x2, [x7, x10, lsl #3]
0388  d28000ea  mov       x10, #0x7
038c  d28001ab  mov       x11, #0xd
0390  f86b78eb  ldr       x11, [x7, x11, lsl #3]
0394  f82a78eb  str       x11, [x7, x10, lsl #3]
0398  d280010a  mov       x10, #0x8
039c  d28001cb  mov       x11, #0xe
03a0  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03a4  f82a78eb  str       x11, [x7, x10, lsl #3]
03a8  d28000ca  mov       x10, #0x6
03ac  f86a78ea  ldr       x10, [x7, x10, lsl #3]
03b0  d280010b  mov       x11, #0x8
03b4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03b8  d28000ec  mov       x12, #0x7
03bc  f86c78ec  ldr       x12, [x7, x12, lsl #3]
03c0  cb0c016b  sub       x11, x11, x12
03c4  eb0b015f  cmp       x10, x11
03c8  54000242  b.hs      +0x410
03cc  d280020a  mov       x10, #0x10
03d0  d280006b  mov       x11, #0x3
03d4  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03d8  f82a78eb  str       x11, [x7, x10, lsl #3]
03dc  d28000ca  mov       x10, #0x6
03e0  f86a78eb  ldr       x11, [x7, x10, lsl #3]
03e4  9100056b  add       x11, x11, #0x1
03e8  f82a78eb  str       x11, [x7, x10, lsl #3]
03ec  d28000ea  mov       x10, #0x7
03f0  f86a78ea  ldr       x10, [x7, x10, lsl #3]
03f4  d28000cb  mov       x11, #0x6
03f8  f86b78eb  ldr       x11, [x7, x11, lsl #3]
03fc  d100056b  sub       x11, x11, #0x1
0400  8b0b014a  add       x10, x10, x11
0404  d280020b  mov       x11, #0x10
0408  f86b78eb  ldr       x11, [x7, x11, lsl #3]
040c  f82a780b  str       x11, [x0, x10, lsl #3]
0410  d28000ea  mov       x10, #0x7
0414  f86a78eb  ldr       x11, [x7, x10, lsl #3]
0418  d28000cc  mov       x12, #0x6
041c  f86c78ec  ldr       x12, [x7, x12, lsl #3]
0420  8b0c016b  add       x11, x11, x12
0424  f86a78ea  ldr       x10, [x7, x10, lsl #3]
0428  cb0a0166  sub       x6, x11, x10
042c  14000002  b         +0x434
0430  d2800006  mov       x6, #0x0
0434  14000002  b         +0x43c
0438  d2800006  mov       x6, #0x0
043c  aa0603e0  mov       x0, x6
0440  f94003f3  ldr       x19, [sp]
0444  f94007f5  ldr       x21, [sp, #0x8]
0448  f9400bf6  ldr       x22, [sp, #0x10]
044c  f9400ff7  ldr       x23, [sp, #0x18]
0450  f94013fa  ldr       x26, [sp, #0x20]
0454  f94017fd  ldr       x29, [sp, #0x28]
0458  f9401bfe  ldr       x30, [sp, #0x30]
045c  9103c3ff  add       sp, sp, #0xf0
0460  d65f03c0  ret
0464  14000001  b         +0x468
0468  14000001  b         +0x46c
046c  d2800008  mov       x8, #0x0
0470  eb06011f  cmp       x8, x6
0474  54000222  b.hs      +0x4b8
0478  8b0800aa  add       x10, x5, x8
047c  8b08004b  add       x11, x2, x8
0480  d280004c  mov       x12, #0x2
0484  cb0800cd  sub       x13, x6, x8
0488  eb0c01bf  cmp       x13, x12
048c  540000e3  b.lo      +0x4a8
0490  8b0b0c0c  add       x12, x0, x11, lsl #3
0494  a940358b  ldp       x11, x13, [x12]
0498  8b0a0c6c  add       x12, x3, x10, lsl #3
049c  a900358b  stp       x11, x13, [x12]
04a0  91000908  add       x8, x8, #0x2
04a4  17fffff3  b         +0x470
04a8  f86b780b  ldr       x11, [x0, x11, lsl #3]
04ac  f82a786b  str       x11, [x3, x10, lsl #3]
04b0  91000508  add       x8, x8, #0x1
04b4  17ffffef  b         +0x470
04b8  aa0603e0  mov       x0, x6
04bc  d65f03c0  ret

reserve_reserve8:
0000  d10383ff  sub       sp, sp, #0xe0
0004  f90003f5  str       x21, [sp]
0008  f90007f6  str       x22, [sp, #0x8]
000c  f9000bf7  str       x23, [sp, #0x10]
0010  f9000ff9  str       x25, [sp, #0x18]
0014  f90013fd  str       x29, [sp, #0x20]
0018  f90017fe  str       x30, [sp, #0x28]
001c  10001e7d  adr       x29, 0x100002e88
0020  910183e6  add       x6, sp, #0x60
0024  d280000a  mov       x10, #0x0
0028  f82a78c2  str       x2, [x6, x10, lsl #3]
002c  d280002a  mov       x10, #0x1
0030  f82a78c3  str       x3, [x6, x10, lsl #3]
0034  d280004a  mov       x10, #0x2
0038  f82a78c4  str       x4, [x6, x10, lsl #3]
003c  d280006a  mov       x10, #0x3
0040  d280000b  mov       x11, #0x0
0044  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0048  f82a78cb  str       x11, [x6, x10, lsl #3]
004c  d280008a  mov       x10, #0x4
0050  d280002b  mov       x11, #0x1
0054  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0058  f82a78cb  str       x11, [x6, x10, lsl #3]
005c  d280008a  mov       x10, #0x4
0060  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0064  d280006b  mov       x11, #0x3
0068  f86b78cb  ldr       x11, [x6, x11, lsl #3]
006c  eb0b015f  cmp       x10, x11
0070  9a9f27ea  cset      x10, lo
0074  d280000b  mov       x11, #0x0
0078  eb0b015f  cmp       x10, x11
007c  9a9f17ea  cset      x10, eq
0080  d280008c  mov       x12, #0x4
0084  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0088  eb0c003f  cmp       x1, x12
008c  9a9f27eb  cset      x11, lo
0090  d280000c  mov       x12, #0x0
0094  eb0c017f  cmp       x11, x12
0098  9a9f17eb  cset      x11, eq
009c  8b0b014a  add       x10, x10, x11
00a0  d280004b  mov       x11, #0x2
00a4  eb0b015f  cmp       x10, x11
00a8  540018c1  b.ne      +0x3c0
00ac  d28000aa  mov       x10, #0x5
00b0  d280006b  mov       x11, #0x3
00b4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00b8  f82a78cb  str       x11, [x6, x10, lsl #3]
00bc  d28000ca  mov       x10, #0x6
00c0  d280000b  mov       x11, #0x0
00c4  f82a78cb  str       x11, [x6, x10, lsl #3]
00c8  d28000ea  mov       x10, #0x7
00cc  d280008b  mov       x11, #0x4
00d0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00d4  f82a78cb  str       x11, [x6, x10, lsl #3]
00d8  d280010a  mov       x10, #0x8
00dc  d28000eb  mov       x11, #0x7
00e0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00e4  f82a78cb  str       x11, [x6, x10, lsl #3]
00e8  d280010b  mov       x11, #0x8
00ec  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f0  cb0b002a  sub       x10, x1, x11
00f4  d280002b  mov       x11, #0x1
00f8  eb0b015f  cmp       x10, x11
00fc  540015e3  b.lo      +0x3b8
0100  d280012a  mov       x10, #0x9
0104  d280010b  mov       x11, #0x8
0108  f86b78cb  ldr       x11, [x6, x11, lsl #3]
010c  9100056b  add       x11, x11, #0x1
0110  f82a78cb  str       x11, [x6, x10, lsl #3]
0114  d280014a  mov       x10, #0xa
0118  d280004b  mov       x11, #0x2
011c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0120  f82a78cb  str       x11, [x6, x10, lsl #3]
0124  d280016a  mov       x10, #0xb
0128  d280012b  mov       x11, #0x9
012c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0130  f82a78cb  str       x11, [x6, x10, lsl #3]
0134  d280010a  mov       x10, #0x8
0138  f86a78ca  ldr       x10, [x6, x10, lsl #3]
013c  d280014b  mov       x11, #0xa
0140  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0144  eb0b015f  cmp       x10, x11
0148  9a9f27ea  cset      x10, lo
014c  d280000b  mov       x11, #0x0
0150  eb0b015f  cmp       x10, x11
0154  9a9f17ea  cset      x10, eq
0158  d280000b  mov       x11, #0x0
015c  eb0b015f  cmp       x10, x11
0160  9a9f17ea  cset      x10, eq
0164  d280010b  mov       x11, #0x8
0168  f86b78cb  ldr       x11, [x6, x11, lsl #3]
016c  d280012c  mov       x12, #0x9
0170  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0174  eb0c017f  cmp       x11, x12
0178  9a9f17eb  cset      x11, eq
017c  d280000c  mov       x12, #0x0
0180  eb0c017f  cmp       x11, x12
0184  9a9f17eb  cset      x11, eq
0188  8b0b014a  add       x10, x10, x11
018c  d280004b  mov       x11, #0x2
0190  eb0b015f  cmp       x10, x11
0194  9a9f17ea  cset      x10, eq
0198  d280000b  mov       x11, #0x0
019c  eb0b015f  cmp       x10, x11
01a0  54000081  b.ne      +0x1b0
01a4  d280016a  mov       x10, #0xb
01a8  d280000b  mov       x11, #0x0
01ac  f82a78cb  str       x11, [x6, x10, lsl #3]
01b0  d280018a  mov       x10, #0xc
01b4  d280016b  mov       x11, #0xb
01b8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01bc  f82a78cb  str       x11, [x6, x10, lsl #3]
01c0  d28000ea  mov       x10, #0x7
01c4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01c8  d280014b  mov       x11, #0xa
01cc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01d0  eb0b015f  cmp       x10, x11
01d4  9a9f27ea  cset      x10, lo
01d8  d280000b  mov       x11, #0x0
01dc  eb0b015f  cmp       x10, x11
01e0  9a9f17ea  cset      x10, eq
01e4  d280000b  mov       x11, #0x0
01e8  eb0b015f  cmp       x10, x11
01ec  9a9f17ea  cset      x10, eq
01f0  d280018c  mov       x12, #0xc
01f4  f86c78cc  ldr       x12, [x6, x12, lsl #3]
01f8  cb0c002b  sub       x11, x1, x12
01fc  d280014c  mov       x12, #0xa
0200  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0204  eb0c017f  cmp       x11, x12
0208  9a9f27eb  cset      x11, lo
020c  d280000c  mov       x12, #0x0
0210  eb0c017f  cmp       x11, x12
0214  9a9f17eb  cset      x11, eq
0218  d280000c  mov       x12, #0x0
021c  eb0c017f  cmp       x11, x12
0220  9a9f17eb  cset      x11, eq
0224  8b0b014a  add       x10, x10, x11
0228  d280004b  mov       x11, #0x2
022c  eb0b015f  cmp       x10, x11
0230  9a9f17ea  cset      x10, eq
0234  d280000b  mov       x11, #0x0
0238  eb0b015f  cmp       x10, x11
023c  54000b21  b.ne      +0x3a0
0240  d28000ea  mov       x10, #0x7
0244  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0248  d28000cb  mov       x11, #0x6
024c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0250  cb0b014a  sub       x10, x10, x11
0254  d280014b  mov       x11, #0xa
0258  f86b78cb  ldr       x11, [x6, x11, lsl #3]
025c  eb0b015f  cmp       x10, x11
0260  54000942  b.hs      +0x388
0264  d28001aa  mov       x10, #0xd
0268  d280018b  mov       x11, #0xc
026c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0270  d280014c  mov       x12, #0xa
0274  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0278  8b0c016b  add       x11, x11, x12
027c  f82a78cb  str       x11, [x6, x10, lsl #3]
0280  d280018a  mov       x10, #0xc
0284  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0288  d280000b  mov       x11, #0x0
028c  eb0b015f  cmp       x10, x11
0290  9a9f17ea  cset      x10, eq
0294  d280000b  mov       x11, #0x0
0298  eb0b015f  cmp       x10, x11
029c  9a9f17ea  cset      x10, eq
02a0  d280000b  mov       x11, #0x0
02a4  d28000ac  mov       x12, #0x5
02a8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02ac  eb0c017f  cmp       x11, x12
02b0  9a9f27eb  cset      x11, lo
02b4  8b0b014a  add       x10, x10, x11
02b8  d280004b  mov       x11, #0x2
02bc  eb0b015f  cmp       x10, x11
02c0  54000541  b.ne      +0x368
02c4  d28000cb  mov       x11, #0x6
02c8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02cc  8b0b000d  add       x13, x0, x11
02d0  d28000ca  mov       x10, #0x6
02d4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02d8  d28000ab  mov       x11, #0x5
02dc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02e0  8b0b014a  add       x10, x10, x11
02e4  d28000cb  mov       x11, #0x6
02e8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02ec  cb0b014e  sub       x14, x10, x11
02f0  d280000f  mov       x15, #0x0
02f4  d280018b  mov       x11, #0xc
02f8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02fc  8b0b0002  add       x2, x0, x11
0300  d280018a  mov       x10, #0xc
0304  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0308  d28000ab  mov       x11, #0x5
030c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0310  8b0b014a  add       x10, x10, x11
0314  d280018b  mov       x11, #0xc
0318  f86b78cb  ldr       x11, [x6, x11, lsl #3]
031c  cb0b0143  sub       x3, x10, x11
0320  d28000aa  mov       x10, #0x5
0324  f86a78c4  ldr       x4, [x6, x10, lsl #3]
0328  aa0203f5  mov       x21, x2
032c  aa0303f6  mov       x22, x3
0330  aa0403f7  mov       x23, x4
0334  aa0603f9  mov       x25, x6
0338  aa0d03e0  mov       x0, x13
033c  aa0e03e1  mov       x1, x14
0340  aa0f03e2  mov       x2, x15
0344  aa1503e3  mov       x3, x21
0348  aa1603e4  mov       x4, x22
034c  aa0f03e5  mov       x5, x15
0350  aa1703e6  mov       x6, x23
0354  d63f03a0  blr       x29
0358  aa1903e6  mov       x6, x25
035c  aa0003e2  mov       x2, x0
0360  d28001ca  mov       x10, #0xe
0364  f82a78c2  str       x2, [x6, x10, lsl #3]
0368  d28000ca  mov       x10, #0x6
036c  d280018b  mov       x11, #0xc
0370  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0374  f82a78cb  str       x11, [x6, x10, lsl #3]
0378  d28000ea  mov       x10, #0x7
037c  d28001ab  mov       x11, #0xd
0380  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0384  f82a78cb  str       x11, [x6, x10, lsl #3]
0388  d28000ea  mov       x10, #0x7
038c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0390  d28000cb  mov       x11, #0x6
0394  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0398  cb0b0145  sub       x5, x10, x11
039c  14000006  b         +0x3b4
03a0  d28000ea  mov       x10, #0x7
03a4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03a8  d28000cb  mov       x11, #0x6
03ac  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03b0  cb0b0145  sub       x5, x10, x11
03b4  14000002  b         +0x3bc
03b8  d2800005  mov       x5, #0x0
03bc  14000002  b         +0x3c4
03c0  d2800005  mov       x5, #0x0
03c4  aa0503e0  mov       x0, x5
03c8  f94003f5  ldr       x21, [sp]
03cc  f94007f6  ldr       x22, [sp, #0x8]
03d0  f9400bf7  ldr       x23, [sp, #0x10]
03d4  f9400ff9  ldr       x25, [sp, #0x18]
03d8  f94013fd  ldr       x29, [sp, #0x20]
03dc  f94017fe  ldr       x30, [sp, #0x28]
03e0  910383ff  add       sp, sp, #0xe0
03e4  d65f03c0  ret
03e8  14000001  b         +0x3ec
03ec  14000001  b         +0x3f0
03f0  d2800008  mov       x8, #0x0
03f4  eb06011f  cmp       x8, x6
03f8  540001e2  b.hs      +0x434
03fc  8b0800aa  add       x10, x5, x8
0400  8b08004b  add       x11, x2, x8
0404  d280010c  mov       x12, #0x8
0408  cb0800cd  sub       x13, x6, x8
040c  eb0c01bf  cmp       x13, x12
0410  540000a3  b.lo      +0x424
0414  f86b680b  ldr       x11, [x0, x11]
0418  f82a686b  str       x11, [x3, x10]
041c  91002108  add       x8, x8, #0x8
0420  17fffff5  b         +0x3f4
0424  386b680b  ldrb      w11, [x0, x11]
0428  382a686b  strb      w11, [x3, x10]
042c  91000508  add       x8, x8, #0x1
0430  17fffff1  b         +0x3f4
0434  aa0603e0  mov       x0, x6
0438  d65f03c0  ret

reserve_reserve64:
0000  d10383ff  sub       sp, sp, #0xe0
0004  f90003f5  str       x21, [sp]
0008  f90007f6  str       x22, [sp, #0x8]
000c  f9000bf7  str       x23, [sp, #0x10]
0010  f9000ff9  str       x25, [sp, #0x18]
0014  f90013fd  str       x29, [sp, #0x20]
0018  f90017fe  str       x30, [sp, #0x28]
001c  10001ebd  adr       x29, 0x100002a40
0020  910183e6  add       x6, sp, #0x60
0024  d280000a  mov       x10, #0x0
0028  f82a78c2  str       x2, [x6, x10, lsl #3]
002c  d280002a  mov       x10, #0x1
0030  f82a78c3  str       x3, [x6, x10, lsl #3]
0034  d280004a  mov       x10, #0x2
0038  f82a78c4  str       x4, [x6, x10, lsl #3]
003c  d280006a  mov       x10, #0x3
0040  d280000b  mov       x11, #0x0
0044  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0048  f82a78cb  str       x11, [x6, x10, lsl #3]
004c  d280008a  mov       x10, #0x4
0050  d280002b  mov       x11, #0x1
0054  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0058  f82a78cb  str       x11, [x6, x10, lsl #3]
005c  d280008a  mov       x10, #0x4
0060  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0064  d280006b  mov       x11, #0x3
0068  f86b78cb  ldr       x11, [x6, x11, lsl #3]
006c  eb0b015f  cmp       x10, x11
0070  9a9f27ea  cset      x10, lo
0074  d280000b  mov       x11, #0x0
0078  eb0b015f  cmp       x10, x11
007c  9a9f17ea  cset      x10, eq
0080  d280008c  mov       x12, #0x4
0084  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0088  eb0c003f  cmp       x1, x12
008c  9a9f27eb  cset      x11, lo
0090  d280000c  mov       x12, #0x0
0094  eb0c017f  cmp       x11, x12
0098  9a9f17eb  cset      x11, eq
009c  8b0b014a  add       x10, x10, x11
00a0  d280004b  mov       x11, #0x2
00a4  eb0b015f  cmp       x10, x11
00a8  54001901  b.ne      +0x3c8
00ac  d28000aa  mov       x10, #0x5
00b0  d280006b  mov       x11, #0x3
00b4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00b8  f82a78cb  str       x11, [x6, x10, lsl #3]
00bc  d28000ca  mov       x10, #0x6
00c0  d280000b  mov       x11, #0x0
00c4  f82a78cb  str       x11, [x6, x10, lsl #3]
00c8  d28000ea  mov       x10, #0x7
00cc  d280008b  mov       x11, #0x4
00d0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00d4  f82a78cb  str       x11, [x6, x10, lsl #3]
00d8  d280010a  mov       x10, #0x8
00dc  d28000eb  mov       x11, #0x7
00e0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00e4  f82a78cb  str       x11, [x6, x10, lsl #3]
00e8  d280010b  mov       x11, #0x8
00ec  f86b78cb  ldr       x11, [x6, x11, lsl #3]
00f0  cb0b002a  sub       x10, x1, x11
00f4  d280002b  mov       x11, #0x1
00f8  eb0b015f  cmp       x10, x11
00fc  54001623  b.lo      +0x3c0
0100  d280012a  mov       x10, #0x9
0104  d280010b  mov       x11, #0x8
0108  f86b78cb  ldr       x11, [x6, x11, lsl #3]
010c  9100056b  add       x11, x11, #0x1
0110  f82a78cb  str       x11, [x6, x10, lsl #3]
0114  d280014a  mov       x10, #0xa
0118  d280004b  mov       x11, #0x2
011c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0120  f82a78cb  str       x11, [x6, x10, lsl #3]
0124  d280016a  mov       x10, #0xb
0128  d280012b  mov       x11, #0x9
012c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0130  f82a78cb  str       x11, [x6, x10, lsl #3]
0134  d280010a  mov       x10, #0x8
0138  f86a78ca  ldr       x10, [x6, x10, lsl #3]
013c  d280014b  mov       x11, #0xa
0140  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0144  eb0b015f  cmp       x10, x11
0148  9a9f27ea  cset      x10, lo
014c  d280000b  mov       x11, #0x0
0150  eb0b015f  cmp       x10, x11
0154  9a9f17ea  cset      x10, eq
0158  d280000b  mov       x11, #0x0
015c  eb0b015f  cmp       x10, x11
0160  9a9f17ea  cset      x10, eq
0164  d280010b  mov       x11, #0x8
0168  f86b78cb  ldr       x11, [x6, x11, lsl #3]
016c  d280012c  mov       x12, #0x9
0170  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0174  eb0c017f  cmp       x11, x12
0178  9a9f17eb  cset      x11, eq
017c  d280000c  mov       x12, #0x0
0180  eb0c017f  cmp       x11, x12
0184  9a9f17eb  cset      x11, eq
0188  8b0b014a  add       x10, x10, x11
018c  d280004b  mov       x11, #0x2
0190  eb0b015f  cmp       x10, x11
0194  9a9f17ea  cset      x10, eq
0198  d280000b  mov       x11, #0x0
019c  eb0b015f  cmp       x10, x11
01a0  54000081  b.ne      +0x1b0
01a4  d280016a  mov       x10, #0xb
01a8  d280000b  mov       x11, #0x0
01ac  f82a78cb  str       x11, [x6, x10, lsl #3]
01b0  d280018a  mov       x10, #0xc
01b4  d280016b  mov       x11, #0xb
01b8  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01bc  f82a78cb  str       x11, [x6, x10, lsl #3]
01c0  d28000ea  mov       x10, #0x7
01c4  f86a78ca  ldr       x10, [x6, x10, lsl #3]
01c8  d280014b  mov       x11, #0xa
01cc  f86b78cb  ldr       x11, [x6, x11, lsl #3]
01d0  eb0b015f  cmp       x10, x11
01d4  9a9f27ea  cset      x10, lo
01d8  d280000b  mov       x11, #0x0
01dc  eb0b015f  cmp       x10, x11
01e0  9a9f17ea  cset      x10, eq
01e4  d280000b  mov       x11, #0x0
01e8  eb0b015f  cmp       x10, x11
01ec  9a9f17ea  cset      x10, eq
01f0  d280018c  mov       x12, #0xc
01f4  f86c78cc  ldr       x12, [x6, x12, lsl #3]
01f8  cb0c002b  sub       x11, x1, x12
01fc  d280014c  mov       x12, #0xa
0200  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0204  eb0c017f  cmp       x11, x12
0208  9a9f27eb  cset      x11, lo
020c  d280000c  mov       x12, #0x0
0210  eb0c017f  cmp       x11, x12
0214  9a9f17eb  cset      x11, eq
0218  d280000c  mov       x12, #0x0
021c  eb0c017f  cmp       x11, x12
0220  9a9f17eb  cset      x11, eq
0224  8b0b014a  add       x10, x10, x11
0228  d280004b  mov       x11, #0x2
022c  eb0b015f  cmp       x10, x11
0230  9a9f17ea  cset      x10, eq
0234  d280000b  mov       x11, #0x0
0238  eb0b015f  cmp       x10, x11
023c  54000b61  b.ne      +0x3a8
0240  d28000ea  mov       x10, #0x7
0244  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0248  d28000cb  mov       x11, #0x6
024c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0250  cb0b014a  sub       x10, x10, x11
0254  d280014b  mov       x11, #0xa
0258  f86b78cb  ldr       x11, [x6, x11, lsl #3]
025c  eb0b015f  cmp       x10, x11
0260  54000982  b.hs      +0x390
0264  d28001aa  mov       x10, #0xd
0268  d280018b  mov       x11, #0xc
026c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0270  d280014c  mov       x12, #0xa
0274  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0278  8b0c016b  add       x11, x11, x12
027c  f82a78cb  str       x11, [x6, x10, lsl #3]
0280  d280018a  mov       x10, #0xc
0284  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0288  d280000b  mov       x11, #0x0
028c  eb0b015f  cmp       x10, x11
0290  9a9f17ea  cset      x10, eq
0294  d280000b  mov       x11, #0x0
0298  eb0b015f  cmp       x10, x11
029c  9a9f17ea  cset      x10, eq
02a0  d280000b  mov       x11, #0x0
02a4  d28000ac  mov       x12, #0x5
02a8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02ac  eb0c017f  cmp       x11, x12
02b0  9a9f27eb  cset      x11, lo
02b4  8b0b014a  add       x10, x10, x11
02b8  d280004b  mov       x11, #0x2
02bc  eb0b015f  cmp       x10, x11
02c0  54000581  b.ne      +0x370
02c4  d28000cc  mov       x12, #0x6
02c8  f86c78cc  ldr       x12, [x6, x12, lsl #3]
02cc  d37df18b  lsl       x11, x12, #3
02d0  8b0b000d  add       x13, x0, x11
02d4  d28000ca  mov       x10, #0x6
02d8  f86a78ca  ldr       x10, [x6, x10, lsl #3]
02dc  d28000ab  mov       x11, #0x5
02e0  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02e4  8b0b014a  add       x10, x10, x11
02e8  d28000cb  mov       x11, #0x6
02ec  f86b78cb  ldr       x11, [x6, x11, lsl #3]
02f0  cb0b014e  sub       x14, x10, x11
02f4  d280000f  mov       x15, #0x0
02f8  d280018c  mov       x12, #0xc
02fc  f86c78cc  ldr       x12, [x6, x12, lsl #3]
0300  d37df18b  lsl       x11, x12, #3
0304  8b0b0002  add       x2, x0, x11
0308  d280018a  mov       x10, #0xc
030c  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0310  d28000ab  mov       x11, #0x5
0314  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0318  8b0b014a  add       x10, x10, x11
031c  d280018b  mov       x11, #0xc
0320  f86b78cb  ldr       x11, [x6, x11, lsl #3]
0324  cb0b0143  sub       x3, x10, x11
0328  d28000aa  mov       x10, #0x5
032c  f86a78c4  ldr       x4, [x6, x10, lsl #3]
0330  aa0203f5  mov       x21, x2
0334  aa0303f6  mov       x22, x3
0338  aa0403f7  mov       x23, x4
033c  aa0603f9  mov       x25, x6
0340  aa0d03e0  mov       x0, x13
0344  aa0e03e1  mov       x1, x14
0348  aa0f03e2  mov       x2, x15
034c  aa1503e3  mov       x3, x21
0350  aa1603e4  mov       x4, x22
0354  aa0f03e5  mov       x5, x15
0358  aa1703e6  mov       x6, x23
035c  d63f03a0  blr       x29
0360  aa1903e6  mov       x6, x25
0364  aa0003e2  mov       x2, x0
0368  d28001ca  mov       x10, #0xe
036c  f82a78c2  str       x2, [x6, x10, lsl #3]
0370  d28000ca  mov       x10, #0x6
0374  d280018b  mov       x11, #0xc
0378  f86b78cb  ldr       x11, [x6, x11, lsl #3]
037c  f82a78cb  str       x11, [x6, x10, lsl #3]
0380  d28000ea  mov       x10, #0x7
0384  d28001ab  mov       x11, #0xd
0388  f86b78cb  ldr       x11, [x6, x11, lsl #3]
038c  f82a78cb  str       x11, [x6, x10, lsl #3]
0390  d28000ea  mov       x10, #0x7
0394  f86a78ca  ldr       x10, [x6, x10, lsl #3]
0398  d28000cb  mov       x11, #0x6
039c  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03a0  cb0b0145  sub       x5, x10, x11
03a4  14000006  b         +0x3bc
03a8  d28000ea  mov       x10, #0x7
03ac  f86a78ca  ldr       x10, [x6, x10, lsl #3]
03b0  d28000cb  mov       x11, #0x6
03b4  f86b78cb  ldr       x11, [x6, x11, lsl #3]
03b8  cb0b0145  sub       x5, x10, x11
03bc  14000002  b         +0x3c4
03c0  d2800005  mov       x5, #0x0
03c4  14000002  b         +0x3cc
03c8  d2800005  mov       x5, #0x0
03cc  aa0503e0  mov       x0, x5
03d0  f94003f5  ldr       x21, [sp]
03d4  f94007f6  ldr       x22, [sp, #0x8]
03d8  f9400bf7  ldr       x23, [sp, #0x10]
03dc  f9400ff9  ldr       x25, [sp, #0x18]
03e0  f94013fd  ldr       x29, [sp, #0x20]
03e4  f94017fe  ldr       x30, [sp, #0x28]
03e8  910383ff  add       sp, sp, #0xe0
03ec  d65f03c0  ret
03f0  14000001  b         +0x3f4
03f4  14000001  b         +0x3f8
03f8  d2800008  mov       x8, #0x0
03fc  eb06011f  cmp       x8, x6
0400  54000222  b.hs      +0x444
0404  8b0800aa  add       x10, x5, x8
0408  8b08004b  add       x11, x2, x8
040c  d280004c  mov       x12, #0x2
0410  cb0800cd  sub       x13, x6, x8
0414  eb0c01bf  cmp       x13, x12
0418  540000e3  b.lo      +0x434
041c  8b0b0c0c  add       x12, x0, x11, lsl #3
0420  a940358b  ldp       x11, x13, [x12]
0424  8b0a0c6c  add       x12, x3, x10, lsl #3
0428  a900358b  stp       x11, x13, [x12]
042c  91000908  add       x8, x8, #0x2
0430  17fffff3  b         +0x3fc
0434  f86b780b  ldr       x11, [x0, x11, lsl #3]
0438  f82a786b  str       x11, [x3, x10, lsl #3]
043c  91000508  add       x8, x8, #0x1
0440  17ffffef  b         +0x3fc
0444  aa0603e0  mov       x0, x6
0448  d65f03c0  ret
