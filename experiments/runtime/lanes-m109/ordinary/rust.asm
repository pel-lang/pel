bench_floor:
0000  d65f03c0  ret

probes_first_zero:
0000  b4000141  cbz       x1, +0x28
0004  aa0003e8  mov       x8, x0
0008  d2800000  mov       x0, #0x0
000c  38606909  ldrb      w9, [x8, x0]
0010  340000a9  cbz       w9, +0x24
0014  91000400  add       x0, x0, #0x1
0018  eb00003f  cmp       x1, x0
001c  54ffff81  b.ne      +0xc
0020  aa0103e0  mov       x0, x1
0024  d65f03c0  ret
0028  d2800000  mov       x0, #0x0
002c  d65f03c0  ret

probes_common_prefix:
0000  eb01007f  cmp       x3, x1
0004  d2800008  mov       x8, #0x0
0008  9a813069  csel      x9, x3, x1, lo
000c  b4000129  cbz       x9, +0x30
0010  3868680a  ldrb      w10, [x0, x8]
0014  3868684b  ldrb      w11, [x2, x8]
0018  6b0b015f  cmp       w10, w11
001c  540000a1  b.ne      +0x30
0020  91000508  add       x8, x8, #0x1
0024  eb08013f  cmp       x9, x8
0028  54ffff41  b.ne      +0x10
002c  aa0903e8  mov       x8, x9
0030  aa0803e0  mov       x0, x8
0034  d65f03c0  ret

probes_first_zero_from:
0000  eb02003f  cmp       x1, x2
0004  9a823028  csel      x8, x1, x2, lo
0008  cb080029  sub       x9, x1, x8
000c  eb02003f  cmp       x1, x2
0010  54000109  b.ls      +0x30
0014  d280000a  mov       x10, #0x0
0018  8b08000b  add       x11, x0, x8
001c  386a696c  ldrb      w12, [x11, x10]
0020  340000cc  cbz       w12, +0x38
0024  9100054a  add       x10, x10, #0x1
0028  eb0a013f  cmp       x9, x10
002c  54ffff81  b.ne      +0x1c
0030  8b080120  add       x0, x9, x8
0034  d65f03c0  ret
0038  8b080140  add       x0, x10, x8
003c  d65f03c0  ret

probes_common_nonzero:
0000  eb01007f  cmp       x3, x1
0004  d2800008  mov       x8, #0x0
0008  9a813069  csel      x9, x3, x1, lo
000c  b4000149  cbz       x9, +0x34
0010  3868680a  ldrb      w10, [x0, x8]
0014  3868684b  ldrb      w11, [x2, x8]
0018  7100015f  cmp       w10, #0x0
001c  7a4b1140  ccmp      w10, w11, #0x0, ne
0020  540000a1  b.ne      +0x34
0024  91000508  add       x8, x8, #0x1
0028  eb08013f  cmp       x9, x8
002c  54ffff21  b.ne      +0x10
0030  aa0903e8  mov       x8, x9
0034  aa0803e0  mov       x0, x8
0038  d65f03c0  ret
