bench_floor:
0000  d65f03c0  ret

remap_upper:
0000  d2800005  mov       x5, #0x0
0004  14000011  b         +0x48
0008  38656806  ldrb      w6, [x0, x5]
000c  d2800c2b  mov       x11, #0x61
0010  eb0b00df  cmp       x6, x11
0014  9a9f27ea  cset      x10, lo
0018  d2800f4b  mov       x11, #0x7a
001c  eb06017f  cmp       x11, x6
0020  9a9f27eb  cset      x11, lo
0024  8b0b014a  add       x10, x10, x11
0028  d280000b  mov       x11, #0x0
002c  eb0b015f  cmp       x10, x11
0030  54000081  b.ne      +0x40
0034  d10080cb  sub       x11, x6, #0x20
0038  3825684b  strb      w11, [x2, x5]
003c  14000002  b         +0x44
0040  38256846  strb      w6, [x2, x5]
0044  910004a5  add       x5, x5, #0x1
0048  eb0100bf  cmp       x5, x1
004c  54fffde3  b.lo      +0x8
0050  aa0103e0  mov       x0, x1
0054  d65f03c0  ret

remap_scale:
0000  d2800005  mov       x5, #0x0
0004  14000011  b         +0x48
0008  38656806  ldrb      w6, [x0, x5]
000c  d28000ab  mov       x11, #0x5
0010  eb0b00df  cmp       x6, x11
0014  9a9f27ea  cset      x10, lo
0018  d28007cb  mov       x11, #0x3e
001c  eb06017f  cmp       x11, x6
0020  9a9f27eb  cset      x11, lo
0024  8b0b014a  add       x10, x10, x11
0028  d280000b  mov       x11, #0x0
002c  eb0b015f  cmp       x10, x11
0030  54000081  b.ne      +0x40
0034  9100a0cb  add       x11, x6, #0x28
0038  3825684b  strb      w11, [x2, x5]
003c  14000002  b         +0x44
0040  38256846  strb      w6, [x2, x5]
0044  910004a5  add       x5, x5, #0x1
0048  eb0100bf  cmp       x5, x1
004c  54fffde3  b.lo      +0x8
0050  aa0103e0  mov       x0, x1
0054  d65f03c0  ret

remap_mark:
0000  d2800005  mov       x5, #0x0
0004  1400000a  b         +0x2c
0008  38656806  ldrb      w6, [x0, x5]
000c  d280000b  mov       x11, #0x0
0010  eb0b00df  cmp       x6, x11
0014  54000081  b.ne      +0x24
0018  d2801feb  mov       x11, #0xff
001c  3825684b  strb      w11, [x2, x5]
0020  14000002  b         +0x28
0024  38256846  strb      w6, [x2, x5]
0028  910004a5  add       x5, x5, #0x1
002c  eb0100bf  cmp       x5, x1
0030  54fffec3  b.lo      +0x8
0034  aa0103e0  mov       x0, x1
0038  d65f03c0  ret

remap_clip:
0000  d2800006  mov       x6, #0x0
0004  14000008  b         +0x24
0008  38666807  ldrb      w7, [x0, x6]
000c  eb07009f  cmp       x4, x7
0010  54000063  b.lo      +0x1c
0014  38266847  strb      w7, [x2, x6]
0018  14000002  b         +0x20
001c  38266844  strb      w4, [x2, x6]
0020  910004c6  add       x6, x6, #0x1
0024  eb0100df  cmp       x6, x1
0028  54ffff03  b.lo      +0x8
002c  aa0103e0  mov       x0, x1
0030  d65f03c0  ret
