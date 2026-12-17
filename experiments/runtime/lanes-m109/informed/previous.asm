bench_floor:
0000  d65f03c0  ret

probes_first_zero:
0000  d2800004  mov       x4, #0x0
0004  eb01009f  cmp       x4, x1
0008  540000e2  b.hs      +0x24
000c  3864680a  ldrb      w10, [x0, x4]
0010  d280000b  mov       x11, #0x0
0014  eb0b015f  cmp       x10, x11
0018  54000060  b.eq      +0x24
001c  91000484  add       x4, x4, #0x1
0020  17fffff9  b         +0x4
0024  aa0403e0  mov       x0, x4
0028  d65f03c0  ret

probes_common_prefix:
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

probes_first_zero_from:
0000  eb01005f  cmp       x2, x1
0004  54000063  b.lo      +0x10
0008  aa0103e0  mov       x0, x1
000c  1400000b  b         +0x38
0010  aa0203e5  mov       x5, x2
0014  eb0100bf  cmp       x5, x1
0018  540000e2  b.hs      +0x34
001c  3865680a  ldrb      w10, [x0, x5]
0020  d280000b  mov       x11, #0x0
0024  eb0b015f  cmp       x10, x11
0028  54000060  b.eq      +0x34
002c  910004a5  add       x5, x5, #0x1
0030  17fffff9  b         +0x14
0034  aa0503e0  mov       x0, x5
0038  d65f03c0  ret

probes_common_nonzero:
0000  d2800006  mov       x6, #0x0
0004  eb0100df  cmp       x6, x1
0008  540001a2  b.hs      +0x3c
000c  eb0300df  cmp       x6, x3
0010  54000162  b.hs      +0x3c
0014  3866680a  ldrb      w10, [x0, x6]
0018  d280000b  mov       x11, #0x0
001c  eb0b015f  cmp       x10, x11
0020  540000e0  b.eq      +0x3c
0024  3866680a  ldrb      w10, [x0, x6]
0028  3866684b  ldrb      w11, [x2, x6]
002c  eb0b015f  cmp       x10, x11
0030  54000061  b.ne      +0x3c
0034  910004c6  add       x6, x6, #0x1
0038  17fffff3  b         +0x4
003c  aa0603e0  mov       x0, x6
0040  d65f03c0  ret
