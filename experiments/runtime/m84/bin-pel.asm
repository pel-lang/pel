bench_floor:
0000  d65f03c0  ret

bench_madd:
0000  9b017c0a  mul       x10, x0, x1
0004  8b020140  add       x0, x10, x2
0008  d65f03c0  ret

bench_smax:
0000  d290000b  mov       x11, #0x8000
0004  d282000c  mov       x12, #0x1000
0008  9b0c7d6b  mul       x11, x11, x12
000c  9b0c7d6b  mul       x11, x11, x12
0010  9b0c7d6b  mul       x11, x11, x12
0014  9b0c7d6b  mul       x11, x11, x12
0018  eb0b001f  cmp       x0, x11
001c  54000082  b.hs      +0x2c
0020  eb0b003f  cmp       x1, x11
0024  54000083  b.lo      +0x34
0028  14000006  b         +0x40
002c  eb0b003f  cmp       x1, x11
0030  54000063  b.lo      +0x3c
0034  eb01001f  cmp       x0, x1
0038  54000042  b.hs      +0x40
003c  aa0103e0  mov       x0, x1
0040  d65f03c0  ret

bench_sum_six:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f6  str       x22, [sp]
0008  f90007f7  str       x23, [sp, #0x8]
000c  f9000bf8  str       x24, [sp, #0x10]
0010  f9000ffa  str       x26, [sp, #0x18]
0014  f90013fd  str       x29, [sp, #0x20]
0018  f90017fe  str       x30, [sp, #0x28]
001c  1000035d  adr       x29, 0x100002864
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
009c  100001fd  adr       x29, 0x1000028b8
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
00e0  8b010000  add       x0, x0, x1
00e4  d65f03c0  ret

bench_read32:
0000  eb02003f  cmp       x1, x2
0004  54000062  b.hs      +0x10
0008  aa0303e0  mov       x0, x3
000c  1400001b  b         +0x78
0010  cb02002a  sub       x10, x1, x2
0014  d280008b  mov       x11, #0x4
0018  eb0b015f  cmp       x10, x11
001c  54000062  b.hs      +0x28
0020  aa0303e0  mov       x0, x3
0024  14000015  b         +0x78
0028  d282000a  mov       x10, #0x1000
002c  d282000b  mov       x11, #0x1000
0030  9b0b7d4a  mul       x10, x10, x11
0034  3862680b  ldrb      w11, [x0, x2]
0038  9b0b7d4a  mul       x10, x10, x11
003c  d280020b  mov       x11, #0x10
0040  d282000c  mov       x12, #0x1000
0044  9b0c7d6b  mul       x11, x11, x12
0048  9100044c  add       x12, x2, #0x1
004c  386c680c  ldrb      w12, [x0, x12]
0050  9b0c7d6b  mul       x11, x11, x12
0054  8b0b014a  add       x10, x10, x11
0058  d280200b  mov       x11, #0x100
005c  9100084c  add       x12, x2, #0x2
0060  386c680c  ldrb      w12, [x0, x12]
0064  9b0c7d6b  mul       x11, x11, x12
0068  8b0b014a  add       x10, x10, x11
006c  91000c4b  add       x11, x2, #0x3
0070  386b680b  ldrb      w11, [x0, x11]
0074  8b0b0140  add       x0, x10, x11
0078  d65f03c0  ret

bench_find_byte:
0000  d2800005  mov       x5, #0x0
0004  eb0100bf  cmp       x5, x1
0008  540000e2  b.hs      +0x24
000c  3865680a  ldrb      w10, [x0, x5]
0010  eb02015f  cmp       x10, x2
0014  54000041  b.ne      +0x1c
0018  14000003  b         +0x24
001c  910004a5  add       x5, x5, #0x1
0020  17fffff9  b         +0x4
0024  aa0503e0  mov       x0, x5
0028  d65f03c0  ret

bench_common_prefix:
0000  d2800006  mov       x6, #0x0
0004  eb0100df  cmp       x6, x1
0008  54000122  b.hs      +0x2c
000c  eb0300df  cmp       x6, x3
0010  540000e2  b.hs      +0x2c
0014  3866680a  ldrb      w10, [x0, x6]
0018  3866684b  ldrb      w11, [x2, x6]
001c  eb0b015f  cmp       x10, x11
0020  54000061  b.ne      +0x2c
0024  910004c6  add       x6, x6, #0x1
0028  17fffff7  b         +0x4
002c  aa0603e0  mov       x0, x6
0030  d65f03c0  ret

bench_sum_bytes:
0000  d2800003  mov       x3, #0x0
0004  d2800004  mov       x4, #0x0
0008  eb01007f  cmp       x3, x1
000c  540000a2  b.hs      +0x20
0010  3863680b  ldrb      w11, [x0, x3]
0014  8b0b0084  add       x4, x4, x11
0018  91000463  add       x3, x3, #0x1
001c  17fffffb  b         +0x8
0020  aa0403e0  mov       x0, x4
0024  d65f03c0  ret

bench_copy:
0000  d2800005  mov       x5, #0x0
0004  eb0100bf  cmp       x5, x1
0008  540000a2  b.hs      +0x1c
000c  3865680b  ldrb      w11, [x0, x5]
0010  3825684b  strb      w11, [x2, x5]
0014  910004a5  add       x5, x5, #0x1
0018  17fffffb  b         +0x4
001c  aa0103e0  mov       x0, x1
0020  d65f03c0  ret

bench_upper:
0000  d2800005  mov       x5, #0x0
0004  eb0100bf  cmp       x5, x1
0008  54000242  b.hs      +0x50
000c  38656806  ldrb      w6, [x0, x5]
0010  d2800c2b  mov       x11, #0x61
0014  eb0b00df  cmp       x6, x11
0018  9a9f27ea  cset      x10, lo
001c  d2800f4b  mov       x11, #0x7a
0020  eb06017f  cmp       x11, x6
0024  9a9f27eb  cset      x11, lo
0028  8b0b014a  add       x10, x10, x11
002c  d280000b  mov       x11, #0x0
0030  eb0b015f  cmp       x10, x11
0034  54000081  b.ne      +0x44
0038  d10080cb  sub       x11, x6, #0x20
003c  3825684b  strb      w11, [x2, x5]
0040  14000002  b         +0x48
0044  38256846  strb      w6, [x2, x5]
0048  910004a5  add       x5, x5, #0x1
004c  17ffffee  b         +0x4
0050  aa0103e0  mov       x0, x1
0054  d65f03c0  ret

bench_fill:
0000  d2800004  mov       x4, #0x0
0004  eb01009f  cmp       x4, x1
0008  54000082  b.hs      +0x18
000c  f8247802  str       x2, [x0, x4, lsl #3]
0010  91000484  add       x4, x4, #0x1
0014  17fffffc  b         +0x4
0018  aa0403e0  mov       x0, x4
001c  d65f03c0  ret

bench_reverse:
0000  d2800003  mov       x3, #0x0
0004  aa0103e4  mov       x4, x1
0008  eb04007f  cmp       x3, x4
000c  54000102  b.hs      +0x2c
0010  d1000484  sub       x4, x4, #0x1
0014  f8637805  ldr       x5, [x0, x3, lsl #3]
0018  f864780b  ldr       x11, [x0, x4, lsl #3]
001c  f823780b  str       x11, [x0, x3, lsl #3]
0020  f8247805  str       x5, [x0, x4, lsl #3]
0024  91000463  add       x3, x3, #0x1
0028  17fffff8  b         +0x8
002c  aa0103e0  mov       x0, x1
0030  d65f03c0  ret
