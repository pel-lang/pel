extents_allocate8:
0000  aa0003e8  mov       x8, x0
0004  d2800000  mov       x0, #0x0
0008  d346fc49  lsr       x9, x2, #6
000c  f240145f  tst       x2, #0x3f
0010  9a890529  cinc      x9, x9, ne
0014  b4000702  cbz       x2, +0xf4
0018  eb01013f  cmp       x9, x1
001c  540006c2  b.hs      +0xf4
0020  f940010a  ldr       x10, [x8]
0024  b100055f  cmn       x10, #0x1
0028  54000060  b.eq      +0x34
002c  f100083f  cmp       x1, #0x2
0030  54000062  b.hs      +0x3c
0034  d2800000  mov       x0, #0x0
0038  d65f03c0  ret
003c  f940050b  ldr       x11, [x8, #0x8]
0040  f100017f  cmp       x11, #0x0
0044  5280002b  mov       w11, #0x1
0048  9a8b0560  cinc      x0, x11, ne
004c  5280004b  mov       w11, #0x2
0050  cb00016b  sub       x11, x11, x0
0054  eb09017f  cmp       x11, x9
0058  540001c0  b.eq      +0x90
005c  d37df02b  lsl       x11, x1, #3
0060  d100416b  sub       x11, x11, #0x10
0064  5280004c  mov       w12, #0x2
0068  b4fffe6b  cbz       x11, +0x34
006c  f86c790d  ldr       x13, [x8, x12, lsl #3]
0070  f10001bf  cmp       x13, #0x0
0074  9a8c0400  csinc     x0, x0, x12, eq
0078  9100058c  add       x12, x12, #0x1
007c  d100216b  sub       x11, x11, #0x8
0080  8b00012d  add       x13, x9, x0
0084  eb0c01bf  cmp       x13, x12
0088  54ffff01  b.ne      +0x68
008c  b4000340  cbz       x0, +0xf4
0090  9100054a  add       x10, x10, #0x1
0094  f900010a  str       x10, [x8]
0098  8b000d08  add       x8, x8, x0, lsl #3
009c  d37df12b  lsl       x11, x9, #3
00a0  d100216c  sub       x12, x11, #0x8
00a4  aa0803e9  mov       x9, x8
00a8  f100e19f  cmp       x12, #0x38
00ac  540001c3  b.lo      +0xe4
00b0  d343fd89  lsr       x9, x12, #3
00b4  9100052c  add       x12, x9, #0x1
00b8  927de98d  and       x13, x12, #0x3ffffffffffffff8
00bc  8b0d0d09  add       x9, x8, x13, lsl #3
00c0  4e080d40  dup.2d    v0, x10
00c4  9100810e  add       x14, x8, #0x20
00c8  927de98f  and       x15, x12, #0x3ffffffffffffff8
00cc  ad3f01c0  stp       q0, q0, [x14, #-0x20]
00d0  ac8201c0  stp       q0, q0, [x14], #0x40
00d4  f10021ef  subs      x15, x15, #0x8
00d8  54ffffa1  b.ne      +0xcc
00dc  eb0d019f  cmp       x12, x13
00e0  540000a0  b.eq      +0xf4
00e4  8b0b0108  add       x8, x8, x11
00e8  f800852a  str       x10, [x9], #0x8
00ec  eb08013f  cmp       x9, x8
00f0  54ffffc1  b.ne      +0xe8
00f4  d65f03c0  ret

extents_release8:
0000  d2800008  mov       x8, #0x0
0004  d346fc69  lsr       x9, x3, #6
0008  f240147f  tst       x3, #0x3f
000c  9a890529  cinc      x9, x9, ne
0010  eb02002a  subs      x10, x1, x2
0014  54000169  b.ls      +0x40
0018  b4000142  cbz       x2, +0x40
001c  b4000123  cbz       x3, +0x40
0020  d2800008  mov       x8, #0x0
0024  b40000e4  cbz       x4, +0x40
0028  eb0a013f  cmp       x9, x10
002c  540000a8  b.hi      +0x40
0030  f9400008  ldr       x8, [x0]
0034  eb08009f  cmp       x4, x8
0038  54000089  b.ls      +0x48
003c  d2800008  mov       x8, #0x0
0040  aa0803e0  mov       x0, x8
0044  d65f03c0  ret
0048  8b020c08  add       x8, x0, x2, lsl #3
004c  f100045f  cmp       x2, #0x1
0050  54000080  b.eq      +0x60
0054  f85f810a  ldur      x10, [x8, #-0x8]
0058  eb04015f  cmp       x10, x4
005c  54ffff00  b.eq      +0x3c
0060  8b02012a  add       x10, x9, x2
0064  eb01015f  cmp       x10, x1
0068  54000082  b.hs      +0x78
006c  f86a780a  ldr       x10, [x0, x10, lsl #3]
0070  eb04015f  cmp       x10, x4
0074  54fffe40  b.eq      +0x3c
0078  a9bf7bfd  stp       x29, x30, [sp, #-0x10]!
007c  910003fd  mov       x29, sp
0080  d37df121  lsl       x1, x9, #3
0084  aa0103e9  mov       x9, x1
0088  aa0803ea  mov       x10, x8
008c  b4000129  cbz       x9, +0xb0
0090  f840854b  ldr       x11, [x10], #0x8
0094  d1002129  sub       x9, x9, #0x8
0098  eb04017f  cmp       x11, x4
009c  54ffff80  b.eq      +0x8c
00a0  d2800008  mov       x8, #0x0
00a4  a8c17bfd  ldp       x29, x30, [sp], #0x10
00a8  aa0803e0  mov       x0, x8
00ac  d65f03c0  ret
00b0  aa0803e0  mov       x0, x8
00b4  94000097  bl        bzero.stub
00b8  52800028  mov       w8, #0x1
00bc  a8c17bfd  ldp       x29, x30, [sp], #0x10
00c0  aa0803e0  mov       x0, x8
00c4  d65f03c0  ret

extents_resize8:
0000  a9bb67fa  stp       x26, x25, [sp, #-0x50]!
0004  a9015ff8  stp       x24, x23, [sp, #0x10]
0008  a90257f6  stp       x22, x21, [sp, #0x20]
000c  a9034ff4  stp       x20, x19, [sp, #0x30]
0010  a9047bfd  stp       x29, x30, [sp, #0x40]
0014  910103fd  add       x29, sp, #0x40
0018  d2800009  mov       x9, #0x0
001c  d346fca8  lsr       x8, x5, #6
0020  f24014bf  tst       x5, #0x3f
0024  9a880508  cinc      x8, x8, ne
0028  d346fcea  lsr       x10, x7, #6
002c  f24014ff  tst       x7, #0x3f
0030  9a8a0553  cinc      x19, x10, ne
0034  eb04002a  subs      x10, x1, x4
0038  54000529  b.ls      +0xdc
003c  b4000504  cbz       x4, +0xdc
0040  b40004e5  cbz       x5, +0xdc
0044  d2800009  mov       x9, #0x0
0048  b40004a6  cbz       x6, +0xdc
004c  eb0a011f  cmp       x8, x10
0050  54000468  b.hi      +0xdc
0054  f940000c  ldr       x12, [x0]
0058  eb0c00df  cmp       x6, x12
005c  540003e8  b.hi      +0xd8
0060  f100049f  cmp       x4, #0x1
0064  540000a0  b.eq      +0x78
0068  8b040c09  add       x9, x0, x4, lsl #3
006c  f85f8129  ldur      x9, [x9, #-0x8]
0070  eb06013f  cmp       x9, x6
0074  54000320  b.eq      +0xd8
0078  8b04010a  add       x10, x8, x4
007c  eb01015f  cmp       x10, x1
0080  54000082  b.hs      +0x90
0084  f86a7809  ldr       x9, [x0, x10, lsl #3]
0088  eb06013f  cmp       x9, x6
008c  54000260  b.eq      +0xd8
0090  d37df08b  lsl       x11, x4, #3
0094  d37df108  lsl       x8, x8, #3
0098  aa0803e9  mov       x9, x8
009c  aa0b03ed  mov       x13, x11
00a0  b40000e9  cbz       x9, +0xbc
00a4  f86d680e  ldr       x14, [x0, x13]
00a8  910021ad  add       x13, x13, #0x8
00ac  d1002129  sub       x9, x9, #0x8
00b0  eb0601df  cmp       x14, x6
00b4  54ffff60  b.eq      +0xa0
00b8  14000008  b         +0xd8
00bc  b4000107  cbz       x7, +0xdc
00c0  eb01027f  cmp       x19, x1
00c4  540000c2  b.hs      +0xdc
00c8  b100059f  cmn       x12, #0x1
00cc  54000080  b.eq      +0xdc
00d0  f100083f  cmp       x1, #0x2
00d4  54000122  b.hs      +0xf8
00d8  d2800009  mov       x9, #0x0
00dc  aa0903e0  mov       x0, x9
00e0  a9447bfd  ldp       x29, x30, [sp, #0x40]
00e4  a9434ff4  ldp       x20, x19, [sp, #0x30]
00e8  a94257f6  ldp       x22, x21, [sp, #0x20]
00ec  a9415ff8  ldp       x24, x23, [sp, #0x10]
00f0  a8c567fa  ldp       x26, x25, [sp], #0x50
00f4  d65f03c0  ret
00f8  f9400409  ldr       x9, [x0, #0x8]
00fc  f100055f  cmp       x10, #0x1
0100  fa428882  ccmp      x4, #0x2, #0x2, hi
0104  fa402924  ccmp      x9, #0x0, #0x4, hs
0108  52800029  mov       w9, #0x1
010c  9a890534  cinc      x20, x9, ne
0110  52800049  mov       w9, #0x2
0114  cb140129  sub       x9, x9, x20
0118  eb13013f  cmp       x9, x19
011c  54000220  b.eq      +0x160
0120  d37df029  lsl       x9, x1, #3
0124  d1004129  sub       x9, x9, #0x10
0128  5280004c  mov       w12, #0x2
012c  b4fffd89  cbz       x9, +0xdc
0130  f86c780d  ldr       x13, [x0, x12, lsl #3]
0134  eb0a019f  cmp       x12, x10
0138  fa4c3082  ccmp      x4, x12, #0x2, lo
013c  9a8c968e  csinc     x14, x20, x12, ls
0140  9100058c  add       x12, x12, #0x1
0144  f10001bf  cmp       x13, #0x0
0148  9a9411d4  csel      x20, x14, x20, ne
014c  d1002129  sub       x9, x9, #0x8
0150  8b14026d  add       x13, x19, x20
0154  eb0c01bf  cmp       x13, x12
0158  54fffea1  b.ne      +0x12c
015c  b4fffbf4  cbz       x20, +0xd8
0160  aa0003f9  mov       x25, x0
0164  8b0b0000  add       x0, x0, x11
0168  aa0803e1  mov       x1, x8
016c  aa0703f5  mov       x21, x7
0170  aa0503f7  mov       x23, x5
0174  aa0403f6  mov       x22, x4
0178  aa0203f8  mov       x24, x2
017c  94000033  bl        bzero.stub
0180  aa1403eb  mov       x11, x20
0184  aa1803ea  mov       x10, x24
0188  aa1603ec  mov       x12, x22
018c  aa1703e8  mov       x8, x23
0190  aa1503e9  mov       x9, x21
0194  f940032d  ldr       x13, [x25]
0198  910005ad  add       x13, x13, #0x1
019c  f900032d  str       x13, [x25]
01a0  8b140f2f  add       x15, x25, x20, lsl #3
01a4  d37df270  lsl       x16, x19, #3
01a8  d1002211  sub       x17, x16, #0x8
01ac  aa0f03ee  mov       x14, x15
01b0  f100e23f  cmp       x17, #0x38
01b4  540001c3  b.lo      +0x1ec
01b8  d343fe2e  lsr       x14, x17, #3
01bc  910005d1  add       x17, x14, #0x1
01c0  927dea20  and       x0, x17, #0x3ffffffffffffff8
01c4  8b000dee  add       x14, x15, x0, lsl #3
01c8  4e080da0  dup.2d    v0, x13
01cc  910081e1  add       x1, x15, #0x20
01d0  927dea22  and       x2, x17, #0x3ffffffffffffff8
01d4  ad3f0020  stp       q0, q0, [x1, #-0x20]
01d8  ac820020  stp       q0, q0, [x1], #0x40
01dc  f1002042  subs      x2, x2, #0x8
01e0  54ffffa1  b.ne      +0x1d4
01e4  eb00023f  cmp       x17, x0
01e8  540000a0  b.eq      +0x1fc
01ec  8b1001ef  add       x15, x15, x16
01f0  f80085cd  str       x13, [x14], #0x8
01f4  eb0f01df  cmp       x14, x15
01f8  54ffffc1  b.ne      +0x1f0
01fc  eb0b019f  cmp       x12, x11
0200  54000061  b.ne      +0x20c
0204  aa0c03e9  mov       x9, x12
0208  17ffffb5  b         +0xdc
020c  8b0c194c  add       x12, x10, x12, lsl #6
0210  d1010181  sub       x1, x12, #0x40
0214  8b0b194a  add       x10, x10, x11, lsl #6
0218  d1010140  sub       x0, x10, #0x40
021c  eb08013f  cmp       x9, x8
0220  9a883122  csel      x2, x9, x8, lo
0224  94000027  bl        memmove.stub
0228  aa1403e9  mov       x9, x20
022c  17ffffac  b         +0xdc
