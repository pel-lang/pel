bench_floor:
0000  d65f03c0  ret

bench_madd:
0000  d2800003  mov       x3, #0x0
0004  9b017c0a  mul       x10, x0, x1
0008  8b020143  add       x3, x10, x2
000c  aa0303e0  mov       x0, x3
0010  d65f03c0  ret

bench_smax:
0000  d2800002  mov       x2, #0x0
0004  d2800003  mov       x3, #0x0
0008  d290000b  mov       x11, #0x8000
000c  d282000c  mov       x12, #0x1000
0010  9b0c7d6b  mul       x11, x11, x12
0014  d282000c  mov       x12, #0x1000
0018  9b0c7d6b  mul       x11, x11, x12
001c  d282000c  mov       x12, #0x1000
0020  9b0c7d6b  mul       x11, x11, x12
0024  d282000c  mov       x12, #0x1000
0028  9b0c7d6b  mul       x11, x11, x12
002c  eb0b001f  cmp       x0, x11
0030  54000242  b.hs      +0x78
0034  d290000b  mov       x11, #0x8000
0038  d282000c  mov       x12, #0x1000
003c  9b0c7d6b  mul       x11, x11, x12
0040  d282000c  mov       x12, #0x1000
0044  9b0c7d6b  mul       x11, x11, x12
0048  d282000c  mov       x12, #0x1000
004c  9b0c7d6b  mul       x11, x11, x12
0050  d282000c  mov       x12, #0x1000
0054  9b0c7d6b  mul       x11, x11, x12
0058  eb0b003f  cmp       x1, x11
005c  9a9f27ea  cset      x10, lo
0060  d280000b  mov       x11, #0x0
0064  eb0b015f  cmp       x10, x11
0068  54000061  b.ne      +0x74
006c  aa0003e2  mov       x2, x0
0070  d2800023  mov       x3, #0x1
0074  1400000e  b         +0xac
0078  d290000b  mov       x11, #0x8000
007c  d282000c  mov       x12, #0x1000
0080  9b0c7d6b  mul       x11, x11, x12
0084  d282000c  mov       x12, #0x1000
0088  9b0c7d6b  mul       x11, x11, x12
008c  d282000c  mov       x12, #0x1000
0090  9b0c7d6b  mul       x11, x11, x12
0094  d282000c  mov       x12, #0x1000
0098  9b0c7d6b  mul       x11, x11, x12
009c  eb0b003f  cmp       x1, x11
00a0  54000062  b.hs      +0xac
00a4  aa0103e2  mov       x2, x1
00a8  d2800023  mov       x3, #0x1
00ac  d280000b  mov       x11, #0x0
00b0  eb0b007f  cmp       x3, x11
00b4  54000201  b.ne      +0xf4
00b8  eb01001f  cmp       x0, x1
00bc  9a9f27ea  cset      x10, lo
00c0  d280000b  mov       x11, #0x0
00c4  eb0b015f  cmp       x10, x11
00c8  54000081  b.ne      +0xd8
00cc  aa0003e2  mov       x2, x0
00d0  d2800023  mov       x3, #0x1
00d4  14000001  b         +0xd8
00d8  d280000b  mov       x11, #0x0
00dc  eb0b007f  cmp       x3, x11
00e0  54000081  b.ne      +0xf0
00e4  aa0103e2  mov       x2, x1
00e8  d2800023  mov       x3, #0x1
00ec  14000001  b         +0xf0
00f0  14000001  b         +0xf4
00f4  aa0203e0  mov       x0, x2
00f8  d65f03c0  ret

bench_sum_six:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f6  str       x22, [sp]
0008  f90007f7  str       x23, [sp, #0x8]
000c  f9000bf8  str       x24, [sp, #0x10]
0010  f9000ffa  str       x26, [sp, #0x18]
0014  f90013fd  str       x29, [sp, #0x20]
0018  f90017fe  str       x30, [sp, #0x28]
001c  1000035d  adr       x29, 0x100002a34
0020  aa0303f6  mov       x22, x3
0024  aa0403f7  mov       x23, x4
0028  aa0503f8  mov       x24, x5
002c  d63f03a0  blr       x29
0030  aa1603e3  mov       x3, x22
0034  aa1703e4  mov       x4, x23
0038  aa1803e5  mov       x5, x24
003c  aa0003e7  mov       x7, x0
0040  aa0703fa  mov       x26, x7
0044  aa0303e0  mov       x0, x3
0048  aa0403e1  mov       x1, x4
004c  aa0503e2  mov       x2, x5
0050  d63f03a0  blr       x29
0054  aa1a03e7  mov       x7, x26
0058  aa0003e8  mov       x8, x0
005c  8b0800e6  add       x6, x7, x8
0060  aa0603e0  mov       x0, x6
0064  f94003f6  ldr       x22, [sp]
0068  f94007f7  ldr       x23, [sp, #0x8]
006c  f9400bf8  ldr       x24, [sp, #0x10]
0070  f9400ffa  ldr       x26, [sp, #0x18]
0074  f94013fd  ldr       x29, [sp, #0x20]
0078  f94017fe  ldr       x30, [sp, #0x28]
007c  910183ff  add       sp, sp, #0x60
0080  d65f03c0  ret
0084  14000001  b         +0x88
0088  14000001  b         +0x8c
008c  d10183ff  sub       sp, sp, #0x60
0090  f90003f5  str       x21, [sp]
0094  f90007fd  str       x29, [sp, #0x8]
0098  f9000bfe  str       x30, [sp, #0x10]
009c  100001fd  adr       x29, 0x100002a88
00a0  aa0203f5  mov       x21, x2
00a4  d63f03a0  blr       x29
00a8  aa1503e2  mov       x2, x21
00ac  aa0003e4  mov       x4, x0
00b0  aa0403e0  mov       x0, x4
00b4  aa0203e1  mov       x1, x2
00b8  d63f03a0  blr       x29
00bc  aa0003e3  mov       x3, x0
00c0  aa0303e0  mov       x0, x3
00c4  f94003f5  ldr       x21, [sp]
00c8  f94007fd  ldr       x29, [sp, #0x8]
00cc  f9400bfe  ldr       x30, [sp, #0x10]
00d0  910183ff  add       sp, sp, #0x60
00d4  d65f03c0  ret
00d8  14000001  b         +0xdc
00dc  14000001  b         +0xe0
00e0  d2800002  mov       x2, #0x0
00e4  8b010002  add       x2, x0, x1
00e8  aa0203e0  mov       x0, x2
00ec  d65f03c0  ret

bench_read32:
0000  d2800004  mov       x4, #0x0
0004  d2800005  mov       x5, #0x0
0008  eb02003f  cmp       x1, x2
000c  54000062  b.hs      +0x18
0010  aa0303e4  mov       x4, x3
0014  d2800025  mov       x5, #0x1
0018  d280000b  mov       x11, #0x0
001c  eb0b00bf  cmp       x5, x11
0020  54000421  b.ne      +0xa4
0024  cb02002a  sub       x10, x1, x2
0028  d280008b  mov       x11, #0x4
002c  eb0b015f  cmp       x10, x11
0030  54000062  b.hs      +0x3c
0034  aa0303e4  mov       x4, x3
0038  d2800025  mov       x5, #0x1
003c  d280000b  mov       x11, #0x0
0040  eb0b00bf  cmp       x5, x11
0044  540002e1  b.ne      +0xa0
0048  d282000a  mov       x10, #0x1000
004c  d282000b  mov       x11, #0x1000
0050  9b0b7d4a  mul       x10, x10, x11
0054  3862680b  ldrb      w11, [x0, x2]
0058  9b0b7d4a  mul       x10, x10, x11
005c  d280020b  mov       x11, #0x10
0060  d282000c  mov       x12, #0x1000
0064  9b0c7d6b  mul       x11, x11, x12
0068  9100044c  add       x12, x2, #0x1
006c  386c680c  ldrb      w12, [x0, x12]
0070  9b0c7d6b  mul       x11, x11, x12
0074  8b0b014a  add       x10, x10, x11
0078  d280200b  mov       x11, #0x100
007c  9100084c  add       x12, x2, #0x2
0080  386c680c  ldrb      w12, [x0, x12]
0084  9b0c7d6b  mul       x11, x11, x12
0088  8b0b014a  add       x10, x10, x11
008c  91000c4b  add       x11, x2, #0x3
0090  386b680b  ldrb      w11, [x0, x11]
0094  8b0b0144  add       x4, x10, x11
0098  d2800025  mov       x5, #0x1
009c  14000001  b         +0xa0
00a0  14000001  b         +0xa4
00a4  aa0403e0  mov       x0, x4
00a8  d65f03c0  ret

bench_find_byte:
0000  d2800003  mov       x3, #0x0
0004  d2800004  mov       x4, #0x0
0008  d2800005  mov       x5, #0x0
000c  d280000b  mov       x11, #0x0
0010  eb0b009f  cmp       x4, x11
0014  9a9f17ea  cset      x10, eq
0018  eb0100bf  cmp       x5, x1
001c  9a9f27eb  cset      x11, lo
0020  8b0b014a  add       x10, x10, x11
0024  d280004b  mov       x11, #0x2
0028  eb0b015f  cmp       x10, x11
002c  54000181  b.ne      +0x5c
0030  3865680a  ldrb      w10, [x0, x5]
0034  eb02015f  cmp       x10, x2
0038  54000061  b.ne      +0x44
003c  aa0503e3  mov       x3, x5
0040  d2800024  mov       x4, #0x1
0044  d280000b  mov       x11, #0x0
0048  eb0b009f  cmp       x4, x11
004c  54000061  b.ne      +0x58
0050  910004a5  add       x5, x5, #0x1
0054  14000001  b         +0x58
0058  17ffffed  b         +0xc
005c  d280000b  mov       x11, #0x0
0060  eb0b009f  cmp       x4, x11
0064  54000081  b.ne      +0x74
0068  aa0503e3  mov       x3, x5
006c  d2800024  mov       x4, #0x1
0070  14000001  b         +0x74
0074  aa0303e0  mov       x0, x3
0078  d65f03c0  ret

bench_common_prefix:
0000  d2800004  mov       x4, #0x0
0004  d2800005  mov       x5, #0x0
0008  d2800006  mov       x6, #0x0
000c  d280000b  mov       x11, #0x0
0010  eb0b00bf  cmp       x5, x11
0014  9a9f17ea  cset      x10, eq
0018  eb0100df  cmp       x6, x1
001c  9a9f27eb  cset      x11, lo
0020  8b0b014a  add       x10, x10, x11
0024  d280004b  mov       x11, #0x2
0028  eb0b015f  cmp       x10, x11
002c  54000361  b.ne      +0x98
0030  eb0300df  cmp       x6, x3
0034  9a9f27ea  cset      x10, lo
0038  d280000b  mov       x11, #0x0
003c  eb0b015f  cmp       x10, x11
0040  54000061  b.ne      +0x4c
0044  aa0603e4  mov       x4, x6
0048  d2800025  mov       x5, #0x1
004c  d280000b  mov       x11, #0x0
0050  eb0b00bf  cmp       x5, x11
0054  54000201  b.ne      +0x94
0058  3866680a  ldrb      w10, [x0, x6]
005c  3866684b  ldrb      w11, [x2, x6]
0060  eb0b015f  cmp       x10, x11
0064  9a9f17ea  cset      x10, eq
0068  d280000b  mov       x11, #0x0
006c  eb0b015f  cmp       x10, x11
0070  54000061  b.ne      +0x7c
0074  aa0603e4  mov       x4, x6
0078  d2800025  mov       x5, #0x1
007c  d280000b  mov       x11, #0x0
0080  eb0b00bf  cmp       x5, x11
0084  54000061  b.ne      +0x90
0088  910004c6  add       x6, x6, #0x1
008c  14000001  b         +0x90
0090  14000001  b         +0x94
0094  17ffffde  b         +0xc
0098  d280000b  mov       x11, #0x0
009c  eb0b00bf  cmp       x5, x11
00a0  54000081  b.ne      +0xb0
00a4  aa0603e4  mov       x4, x6
00a8  d2800025  mov       x5, #0x1
00ac  14000001  b         +0xb0
00b0  aa0403e0  mov       x0, x4
00b4  d65f03c0  ret

bench_sum_bytes:
0000  d2800002  mov       x2, #0x0
0004  d2800003  mov       x3, #0x0
0008  d2800004  mov       x4, #0x0
000c  eb01007f  cmp       x3, x1
0010  540000a2  b.hs      +0x24
0014  3863680b  ldrb      w11, [x0, x3]
0018  8b0b0084  add       x4, x4, x11
001c  91000463  add       x3, x3, #0x1
0020  17fffffb  b         +0xc
0024  aa0403e2  mov       x2, x4
0028  aa0203e0  mov       x0, x2
002c  d65f03c0  ret

bench_copy:
0000  d2800004  mov       x4, #0x0
0004  d2800005  mov       x5, #0x0
0008  eb0100bf  cmp       x5, x1
000c  540000a2  b.hs      +0x20
0010  3865680b  ldrb      w11, [x0, x5]
0014  3825684b  strb      w11, [x2, x5]
0018  910004a5  add       x5, x5, #0x1
001c  17fffffb  b         +0x8
0020  aa0103e4  mov       x4, x1
0024  aa0403e0  mov       x0, x4
0028  d65f03c0  ret

bench_upper:
0000  d2800004  mov       x4, #0x0
0004  d2800005  mov       x5, #0x0
0008  eb0100bf  cmp       x5, x1
000c  54000302  b.hs      +0x6c
0010  38656806  ldrb      w6, [x0, x5]
0014  d2800c2b  mov       x11, #0x61
0018  eb0b00df  cmp       x6, x11
001c  9a9f27ea  cset      x10, lo
0020  d280000b  mov       x11, #0x0
0024  eb0b015f  cmp       x10, x11
0028  9a9f17ea  cset      x10, eq
002c  d2800f4b  mov       x11, #0x7a
0030  eb06017f  cmp       x11, x6
0034  9a9f27eb  cset      x11, lo
0038  d280000c  mov       x12, #0x0
003c  eb0c017f  cmp       x11, x12
0040  9a9f17eb  cset      x11, eq
0044  8b0b014a  add       x10, x10, x11
0048  d280004b  mov       x11, #0x2
004c  eb0b015f  cmp       x10, x11
0050  54000081  b.ne      +0x60
0054  d10080cb  sub       x11, x6, #0x20
0058  3825684b  strb      w11, [x2, x5]
005c  14000002  b         +0x64
0060  38256846  strb      w6, [x2, x5]
0064  910004a5  add       x5, x5, #0x1
0068  17ffffe8  b         +0x8
006c  aa0103e4  mov       x4, x1
0070  aa0403e0  mov       x0, x4
0074  d65f03c0  ret

bench_fill:
0000  d2800003  mov       x3, #0x0
0004  d2800004  mov       x4, #0x0
0008  eb01009f  cmp       x4, x1
000c  54000082  b.hs      +0x1c
0010  f8247802  str       x2, [x0, x4, lsl #3]
0014  91000484  add       x4, x4, #0x1
0018  17fffffc  b         +0x8
001c  aa0403e3  mov       x3, x4
0020  aa0303e0  mov       x0, x3
0024  d65f03c0  ret

bench_reverse:
0000  d2800002  mov       x2, #0x0
0004  d2800003  mov       x3, #0x0
0008  aa0103e4  mov       x4, x1
000c  eb04007f  cmp       x3, x4
0010  54000102  b.hs      +0x30
0014  d1000484  sub       x4, x4, #0x1
0018  f8637805  ldr       x5, [x0, x3, lsl #3]
001c  f864780b  ldr       x11, [x0, x4, lsl #3]
0020  f823780b  str       x11, [x0, x3, lsl #3]
0024  f8247805  str       x5, [x0, x4, lsl #3]
0028  91000463  add       x3, x3, #0x1
002c  17fffff8  b         +0xc
0030  aa0103e2  mov       x2, x1
0034  aa0203e0  mov       x0, x2
0038  d65f03c0  ret
