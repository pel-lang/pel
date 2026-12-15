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
0010  14000008  b         +0x30
0014  d280200a  mov       x10, #0x100
0018  d280000b  mov       x11, #0x0
001c  386b680b  ldrb      w11, [x0, x11]
0020  9b0b7d4a  mul       x10, x10, x11
0024  d280002b  mov       x11, #0x1
0028  386b680b  ldrb      w11, [x0, x11]
002c  8b0b0140  add       x0, x10, x11
0030  d65f03c0  ret

packed_little16:
0000  3862680a  ldrb      w10, [x0, x2]
0004  9100044b  add       x11, x2, #0x1
0008  386b680b  ldrb      w11, [x0, x11]
000c  d280200c  mov       x12, #0x100
0010  9b0c2960  madd      x0, x11, x12, x10
0014  d65f03c0  ret

packed_little32:
0000  d280008a  mov       x10, #0x4
0004  386a680a  ldrb      w10, [x0, x10]
0008  d2a0200b  mov       x11, #0x1000000
000c  9b0b7d4a  mul       x10, x10, x11
0010  d280006b  mov       x11, #0x3
0014  386b680b  ldrb      w11, [x0, x11]
0018  d2a0002c  mov       x12, #0x10000
001c  9b0c296a  madd      x10, x11, x12, x10
0020  d280004b  mov       x11, #0x2
0024  386b680b  ldrb      w11, [x0, x11]
0028  d280200c  mov       x12, #0x100
002c  9b0c296a  madd      x10, x11, x12, x10
0030  d280002b  mov       x11, #0x1
0034  386b680b  ldrb      w11, [x0, x11]
0038  8b0b0140  add       x0, x10, x11
003c  d65f03c0  ret

packed_little64:
0000  3862680a  ldrb      w10, [x0, x2]
0004  9100044b  add       x11, x2, #0x1
0008  386b680b  ldrb      w11, [x0, x11]
000c  d280200c  mov       x12, #0x100
0010  9b0c296a  madd      x10, x11, x12, x10
0014  9100084b  add       x11, x2, #0x2
0018  386b680b  ldrb      w11, [x0, x11]
001c  d2a0002c  mov       x12, #0x10000
0020  9b0c296a  madd      x10, x11, x12, x10
0024  91000c4b  add       x11, x2, #0x3
0028  386b680b  ldrb      w11, [x0, x11]
002c  d2a0200c  mov       x12, #0x1000000
0030  9b0c296a  madd      x10, x11, x12, x10
0034  9100104b  add       x11, x2, #0x4
0038  386b680b  ldrb      w11, [x0, x11]
003c  d2c0002c  mov       x12, #0x100000000
0040  9b0c296a  madd      x10, x11, x12, x10
0044  9100144b  add       x11, x2, #0x5
0048  386b680b  ldrb      w11, [x0, x11]
004c  d2c0200c  mov       x12, #0x10000000000
0050  9b0c296a  madd      x10, x11, x12, x10
0054  9100184b  add       x11, x2, #0x6
0058  386b680b  ldrb      w11, [x0, x11]
005c  d2e0002c  mov       x12, #0x1000000000000
0060  9b0c296a  madd      x10, x11, x12, x10
0064  91001c4b  add       x11, x2, #0x7
0068  386b680b  ldrb      w11, [x0, x11]
006c  d2e0200c  mov       x12, #0x100000000000000
0070  9b0c2960  madd      x0, x11, x12, x10
0074  d65f03c0  ret

packed_network32:
0000  9100040a  add       x10, x0, #0x1
0004  386a682a  ldrb      w10, [x1, x10]
0008  d280200b  mov       x11, #0x100
000c  9b0b7d4a  mul       x10, x10, x11
0010  9100080b  add       x11, x0, #0x2
0014  386b682b  ldrb      w11, [x1, x11]
0018  8b0b014a  add       x10, x10, x11
001c  d280200b  mov       x11, #0x100
0020  9b0b7d4a  mul       x10, x10, x11
0024  91000c0b  add       x11, x0, #0x3
0028  386b682b  ldrb      w11, [x1, x11]
002c  8b0b014a  add       x10, x10, x11
0030  d280200b  mov       x11, #0x100
0034  9b0b7d4a  mul       x10, x10, x11
0038  9100100b  add       x11, x0, #0x4
003c  386b682b  ldrb      w11, [x1, x11]
0040  8b0b0140  add       x0, x10, x11
0044  d65f03c0  ret

packed_network64:
0000  3862680a  ldrb      w10, [x0, x2]
0004  d280200b  mov       x11, #0x100
0008  9b0b7d4a  mul       x10, x10, x11
000c  9100044b  add       x11, x2, #0x1
0010  386b680b  ldrb      w11, [x0, x11]
0014  8b0b014a  add       x10, x10, x11
0018  d280200b  mov       x11, #0x100
001c  9b0b7d4a  mul       x10, x10, x11
0020  9100084b  add       x11, x2, #0x2
0024  386b680b  ldrb      w11, [x0, x11]
0028  8b0b014a  add       x10, x10, x11
002c  d280200b  mov       x11, #0x100
0030  9b0b7d4a  mul       x10, x10, x11
0034  91000c4b  add       x11, x2, #0x3
0038  386b680b  ldrb      w11, [x0, x11]
003c  8b0b014a  add       x10, x10, x11
0040  d280200b  mov       x11, #0x100
0044  9b0b7d4a  mul       x10, x10, x11
0048  9100104b  add       x11, x2, #0x4
004c  386b680b  ldrb      w11, [x0, x11]
0050  8b0b014a  add       x10, x10, x11
0054  d280200b  mov       x11, #0x100
0058  9b0b7d4a  mul       x10, x10, x11
005c  9100144b  add       x11, x2, #0x5
0060  386b680b  ldrb      w11, [x0, x11]
0064  8b0b014a  add       x10, x10, x11
0068  d280200b  mov       x11, #0x100
006c  9b0b7d4a  mul       x10, x10, x11
0070  9100184b  add       x11, x2, #0x6
0074  386b680b  ldrb      w11, [x0, x11]
0078  8b0b014a  add       x10, x10, x11
007c  d280200b  mov       x11, #0x100
0080  9b0b7d4a  mul       x10, x10, x11
0084  91001c4b  add       x11, x2, #0x7
0088  386b680b  ldrb      w11, [x0, x11]
008c  8b0b0140  add       x0, x10, x11
0090  d65f03c0  ret

packed_split:
0000  3864680a  ldrb      w10, [x0, x4]
0004  d280200b  mov       x11, #0x100
0008  9100048c  add       x12, x4, #0x1
000c  386c684c  ldrb      w12, [x2, x12]
0010  9b0c2960  madd      x0, x11, x12, x10
0014  d65f03c0  ret
