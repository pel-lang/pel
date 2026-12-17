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
0000  eb03003f  cmp       x1, x3
0004  d2800008  mov       x8, #0x0
0008  9a833029  csel      x9, x1, x3, lo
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
0000  eb01005f  cmp       x2, x1
0004  540000c2  b.hs      +0x1c
0008  38626808  ldrb      w8, [x0, x2]
000c  340000c8  cbz       w8, +0x24
0010  91000442  add       x2, x2, #0x1
0014  eb02003f  cmp       x1, x2
0018  54ffff81  b.ne      +0x8
001c  aa0103e0  mov       x0, x1
0020  d65f03c0  ret
0024  aa0203e0  mov       x0, x2
0028  d65f03c0  ret

probes_common_nonzero:
0000  eb03003f  cmp       x1, x3
0004  9a833029  csel      x9, x1, x3, lo
0008  b40001a9  cbz       x9, +0x3c
000c  aa0003e8  mov       x8, x0
0010  d2800000  mov       x0, #0x0
0014  3860690a  ldrb      w10, [x8, x0]
0018  3400010a  cbz       w10, +0x38
001c  3860684b  ldrb      w11, [x2, x0]
0020  6b0b015f  cmp       w10, w11
0024  540000a1  b.ne      +0x38
0028  91000400  add       x0, x0, #0x1
002c  eb00013f  cmp       x9, x0
0030  54ffff21  b.ne      +0x14
0034  aa0903e0  mov       x0, x9
0038  d65f03c0  ret
003c  d2800000  mov       x0, #0x0
0040  d65f03c0  ret
