bench_floor:
0000  d65f03c0  ret

packed_gapped:
0000  3862680a  ldrb      w10, [x0, x2]
0004  d280200b  mov       x11, #0x100
0008  9b0b7d4a  mul       x10, x10, x11
000c  9100084b  add       x11, x2, #0x2
0010  386b680b  ldrb      w11, [x0, x11]
0014  8b0b0140  add       x0, x10, x11
0018  d65f03c0  ret

packed_leading16:
0000  d280004b  mov       x11, #0x2
0004  eb0b003f  cmp       x1, x11
0008  54000062  b.hs      +0x14
000c  d2800000  mov       x0, #0x0
0010  14000004  b         +0x20
0014  d280000a  mov       x10, #0x0
0018  786a6800  ldrh      w0, [x0, x10]
001c  5ac00400  rev16     w0, w0
0020  d65f03c0  ret

packed_little16:
0000  78626800  ldrh      w0, [x0, x2]
0004  d65f03c0  ret

packed_little32:
0000  d280002a  mov       x10, #0x1
0004  b86a6800  ldr       w0, [x0, x10]
0008  d65f03c0  ret

packed_little64:
0000  f8626800  ldr       x0, [x0, x2]
0004  d65f03c0  ret

packed_network32:
0000  91000400  add       x0, x0, #0x1
0004  b8606820  ldr       w0, [x1, x0]
0008  5ac00800  rev       w0, w0
000c  d65f03c0  ret

packed_network64:
0000  f8626800  ldr       x0, [x0, x2]
0004  dac00c00  rev       x0, x0
0008  d65f03c0  ret

packed_split:
0000  3864680a  ldrb      w10, [x0, x4]
0004  d280200b  mov       x11, #0x100
0008  9100048c  add       x12, x4, #0x1
000c  386c684c  ldrb      w12, [x2, x12]
0010  9b0c2960  madd      x0, x11, x12, x10
0014  d65f03c0  ret
