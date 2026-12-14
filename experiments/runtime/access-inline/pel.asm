bench_floor:
0000  d65f03c0  ret

compose_blend:
0000  8b00002a  add       x10, x1, x0
0004  9b020d40  madd      x0, x10, x2, x3
0008  d65f03c0  ret

compose_difference:
0000  8b01004a  add       x10, x2, x1
0004  cb000140  sub       x0, x10, x0
0008  d65f03c0  ret

compose_longest:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003f3  str       x19, [sp]
0008  f90007fd  str       x29, [sp, #0x8]
000c  f9000bfe  str       x30, [sp, #0x10]
0010  1000019d  adr       x29, 0x100001160
0014  aa0003f3  mov       x19, x0
0018  aa0103e0  mov       x0, x1
001c  aa1303e1  mov       x1, x19
0020  d63f03a0  blr       x29
0024  aa0003e2  mov       x2, x0
0028  aa0203e0  mov       x0, x2
002c  f94003f3  ldr       x19, [sp]
0030  f94007fd  ldr       x29, [sp, #0x8]
0034  f9400bfe  ldr       x30, [sp, #0x10]
0038  910183ff  add       sp, sp, #0x60
003c  d65f03c0  ret
0040  14000001  b         +0x44
0044  14000001  b         +0x48
0048  eb01001f  cmp       x0, x1
004c  9a812000  csel      x0, x0, x1, hs
0050  d65f03c0  ret

compose_pair_scale:
0000  8b01000a  add       x10, x0, x1
0004  9b027d40  mul       x0, x10, x2
0008  d65f03c0  ret

compose_remaining:
0000  cb00002a  sub       x10, x1, x0
0004  cb020140  sub       x0, x10, x2
0008  d65f03c0  ret

compose_row_at:
0000  9b020020  madd      x0, x1, x2, x0
0004  d65f03c0  ret
