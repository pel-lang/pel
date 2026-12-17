bench_floor:
0000  d65f03c0  ret

conversions_extend8:
0000  d3401c0a  ubfx      x10, x0, #0, #8
0004  9102014a  add       x10, x10, #0x80
0008  d3401d4a  ubfx      x10, x10, #0, #8
000c  d2800feb  mov       x11, #0x7f
0010  d282000c  mov       x12, #0x1000
0014  9b0c7d6b  mul       x11, x11, x12
0018  913ffd6b  add       x11, x11, #0xfff
001c  d374cd6b  lsl       x11, x11, #12
0020  913e016b  add       x11, x11, #0xf80
0024  8b0b014a  add       x10, x10, x11
0028  d280100b  mov       x11, #0x80
002c  d282000c  mov       x12, #0x1000
0030  9b0c7d6b  mul       x11, x11, x12
0034  d282000c  mov       x12, #0x1000
0038  9b0c7d6b  mul       x11, x11, x12
003c  0b0b0141  add       w1, w10, w11
0040  aa0103e0  mov       x0, x1
0044  d65f03c0  ret

conversions_extend16:
0000  d3403c0a  ubfx      x10, x0, #0, #16
0004  d290000b  mov       x11, #0x8000
0008  8b0b014a  add       x10, x10, x11
000c  d3403d4a  ubfx      x10, x10, #0, #16
0010  d2800feb  mov       x11, #0x7f
0014  d282000c  mov       x12, #0x1000
0018  9b0c7d6b  mul       x11, x11, x12
001c  913fe16b  add       x11, x11, #0xff8
0020  d374cd6b  lsl       x11, x11, #12
0024  8b0b014a  add       x10, x10, x11
0028  d280100b  mov       x11, #0x80
002c  d282000c  mov       x12, #0x1000
0030  9b0c7d6b  mul       x11, x11, x12
0034  d282000c  mov       x12, #0x1000
0038  9b0c7d6b  mul       x11, x11, x12
003c  0b0b0141  add       w1, w10, w11
0040  aa0103e0  mov       x0, x1
0044  d65f03c0  ret

conversions_bits8:
0000  d3401c0a  ubfx      x10, x0, #0, #8
0004  9102014a  add       x10, x10, #0x80
0008  d3401d4a  ubfx      x10, x10, #0, #8
000c  d2800feb  mov       x11, #0x7f
0010  d282000c  mov       x12, #0x1000
0014  9b0c7d6b  mul       x11, x11, x12
0018  913ffd6b  add       x11, x11, #0xfff
001c  d374cd6b  lsl       x11, x11, #12
0020  913e016b  add       x11, x11, #0xf80
0024  8b0b014a  add       x10, x10, x11
0028  d280100b  mov       x11, #0x80
002c  d282000c  mov       x12, #0x1000
0030  9b0c7d6b  mul       x11, x11, x12
0034  d282000c  mov       x12, #0x1000
0038  9b0c7d6b  mul       x11, x11, x12
003c  0b0b0141  add       w1, w10, w11
0040  aa0103e0  mov       x0, x1
0044  d65f03c0  ret

conversions_bits16:
0000  d3403c0a  ubfx      x10, x0, #0, #16
0004  d290000b  mov       x11, #0x8000
0008  8b0b014a  add       x10, x10, x11
000c  d3403d4a  ubfx      x10, x10, #0, #16
0010  d2800feb  mov       x11, #0x7f
0014  d282000c  mov       x12, #0x1000
0018  9b0c7d6b  mul       x11, x11, x12
001c  913fe16b  add       x11, x11, #0xff8
0020  d374cd6b  lsl       x11, x11, #12
0024  8b0b014a  add       x10, x10, x11
0028  d280100b  mov       x11, #0x80
002c  d282000c  mov       x12, #0x1000
0030  9b0c7d6b  mul       x11, x11, x12
0034  d282000c  mov       x12, #0x1000
0038  9b0c7d6b  mul       x11, x11, x12
003c  0b0b0141  add       w1, w10, w11
0040  aa0103e0  mov       x0, x1
0044  d65f03c0  ret

conversions_low8:
0000  d3401c01  ubfx      x1, x0, #0, #8
0004  aa0103e0  mov       x0, x1
0008  d65f03c0  ret

conversions_low16:
0000  d3403c01  ubfx      x1, x0, #0, #16
0004  aa0103e0  mov       x0, x1
0008  d65f03c0  ret

conversions_plus8:
0000  d3401c0a  ubfx      x10, x0, #0, #8
0004  9102014a  add       x10, x10, #0x80
0008  d3401d4a  ubfx      x10, x10, #0, #8
000c  d2800feb  mov       x11, #0x7f
0010  d282000c  mov       x12, #0x1000
0014  9b0c7d6b  mul       x11, x11, x12
0018  913ffd6b  add       x11, x11, #0xfff
001c  d374cd6b  lsl       x11, x11, #12
0020  913e016b  add       x11, x11, #0xf80
0024  8b0b014a  add       x10, x10, x11
0028  d280100b  mov       x11, #0x80
002c  d282000c  mov       x12, #0x1000
0030  9b0c7d6b  mul       x11, x11, x12
0034  d282000c  mov       x12, #0x1000
0038  9b0c7d6b  mul       x11, x11, x12
003c  9100056b  add       x11, x11, #0x1
0040  8b0b014a  add       x10, x10, x11
0044  d280100b  mov       x11, #0x80
0048  d282000c  mov       x12, #0x1000
004c  9b0c7d6b  mul       x11, x11, x12
0050  d282000c  mov       x12, #0x1000
0054  9b0c7d6b  mul       x11, x11, x12
0058  cb0b014a  sub       x10, x10, x11
005c  d280100b  mov       x11, #0x80
0060  d282000c  mov       x12, #0x1000
0064  9b0c7d6b  mul       x11, x11, x12
0068  d282000c  mov       x12, #0x1000
006c  9b0c7d6b  mul       x11, x11, x12
0070  0b0b0141  add       w1, w10, w11
0074  aa0103e0  mov       x0, x1
0078  d65f03c0  ret

conversions_minus16:
0000  d3403c0a  ubfx      x10, x0, #0, #16
0004  d290000b  mov       x11, #0x8000
0008  8b0b014a  add       x10, x10, x11
000c  d3403d4a  ubfx      x10, x10, #0, #16
0010  d2800feb  mov       x11, #0x7f
0014  d282000c  mov       x12, #0x1000
0018  9b0c7d6b  mul       x11, x11, x12
001c  913fe16b  add       x11, x11, #0xff8
0020  d374cd6b  lsl       x11, x11, #12
0024  8b0b014a  add       x10, x10, x11
0028  d280100b  mov       x11, #0x80
002c  d282000c  mov       x12, #0x1000
0030  9b0c7d6b  mul       x11, x11, x12
0034  d282000c  mov       x12, #0x1000
0038  9b0c7d6b  mul       x11, x11, x12
003c  8b0b014a  add       x10, x10, x11
0040  d280100b  mov       x11, #0x80
0044  d282000c  mov       x12, #0x1000
0048  9b0c7d6b  mul       x11, x11, x12
004c  d282000c  mov       x12, #0x1000
0050  9b0c7d6b  mul       x11, x11, x12
0054  91001d6b  add       x11, x11, #0x7
0058  cb0b014a  sub       x10, x10, x11
005c  d280100b  mov       x11, #0x80
0060  d282000c  mov       x12, #0x1000
0064  9b0c7d6b  mul       x11, x11, x12
0068  d282000c  mov       x12, #0x1000
006c  9b0c7d6b  mul       x11, x11, x12
0070  0b0b0141  add       w1, w10, w11
0074  aa0103e0  mov       x0, x1
0078  d65f03c0  ret

conversions_next8:
0000  d3401c0a  ubfx      x10, x0, #0, #8
0004  9102014a  add       x10, x10, #0x80
0008  d3401d4a  ubfx      x10, x10, #0, #8
000c  d2800feb  mov       x11, #0x7f
0010  d282000c  mov       x12, #0x1000
0014  9b0c7d6b  mul       x11, x11, x12
0018  913ffd6b  add       x11, x11, #0xfff
001c  d374cd6b  lsl       x11, x11, #12
0020  913e016b  add       x11, x11, #0xf80
0024  8b0b014a  add       x10, x10, x11
0028  d280100b  mov       x11, #0x80
002c  d282000c  mov       x12, #0x1000
0030  9b0c7d6b  mul       x11, x11, x12
0034  d282000c  mov       x12, #0x1000
0038  9b0c7d6b  mul       x11, x11, x12
003c  9100056b  add       x11, x11, #0x1
0040  8b0b014a  add       x10, x10, x11
0044  d280100b  mov       x11, #0x80
0048  d282000c  mov       x12, #0x1000
004c  9b0c7d6b  mul       x11, x11, x12
0050  d282000c  mov       x12, #0x1000
0054  9b0c7d6b  mul       x11, x11, x12
0058  cb0b014a  sub       x10, x10, x11
005c  d3401d4a  ubfx      x10, x10, #0, #8
0060  9102014a  add       x10, x10, #0x80
0064  d3401d4a  ubfx      x10, x10, #0, #8
0068  d2800feb  mov       x11, #0x7f
006c  d282000c  mov       x12, #0x1000
0070  9b0c7d6b  mul       x11, x11, x12
0074  913ffd6b  add       x11, x11, #0xfff
0078  d374cd6b  lsl       x11, x11, #12
007c  913e016b  add       x11, x11, #0xf80
0080  8b0b014a  add       x10, x10, x11
0084  d280100b  mov       x11, #0x80
0088  d282000c  mov       x12, #0x1000
008c  9b0c7d6b  mul       x11, x11, x12
0090  d282000c  mov       x12, #0x1000
0094  9b0c7d6b  mul       x11, x11, x12
0098  0b0b0141  add       w1, w10, w11
009c  aa0103e0  mov       x0, x1
00a0  d65f03c0  ret

conversions_prev16:
0000  d3403c0a  ubfx      x10, x0, #0, #16
0004  d290000b  mov       x11, #0x8000
0008  8b0b014a  add       x10, x10, x11
000c  d3403d4a  ubfx      x10, x10, #0, #16
0010  d2800feb  mov       x11, #0x7f
0014  d282000c  mov       x12, #0x1000
0018  9b0c7d6b  mul       x11, x11, x12
001c  913fe16b  add       x11, x11, #0xff8
0020  d374cd6b  lsl       x11, x11, #12
0024  8b0b014a  add       x10, x10, x11
0028  d280100b  mov       x11, #0x80
002c  d282000c  mov       x12, #0x1000
0030  9b0c7d6b  mul       x11, x11, x12
0034  d282000c  mov       x12, #0x1000
0038  9b0c7d6b  mul       x11, x11, x12
003c  8b0b014a  add       x10, x10, x11
0040  d280100b  mov       x11, #0x80
0044  d282000c  mov       x12, #0x1000
0048  9b0c7d6b  mul       x11, x11, x12
004c  d282000c  mov       x12, #0x1000
0050  9b0c7d6b  mul       x11, x11, x12
0054  9100056b  add       x11, x11, #0x1
0058  cb0b014a  sub       x10, x10, x11
005c  d3403d4a  ubfx      x10, x10, #0, #16
0060  d290000b  mov       x11, #0x8000
0064  8b0b014a  add       x10, x10, x11
0068  d3403d4a  ubfx      x10, x10, #0, #16
006c  d2800feb  mov       x11, #0x7f
0070  d282000c  mov       x12, #0x1000
0074  9b0c7d6b  mul       x11, x11, x12
0078  913fe16b  add       x11, x11, #0xff8
007c  d374cd6b  lsl       x11, x11, #12
0080  8b0b014a  add       x10, x10, x11
0084  d280100b  mov       x11, #0x80
0088  d282000c  mov       x12, #0x1000
008c  9b0c7d6b  mul       x11, x11, x12
0090  d282000c  mov       x12, #0x1000
0094  9b0c7d6b  mul       x11, x11, x12
0098  0b0b0141  add       w1, w10, w11
009c  aa0103e0  mov       x0, x1
00a0  d65f03c0  ret

conversions_checked8:
0000  d3407c0a  ubfx      x10, x0, #0, #32
0004  d280100b  mov       x11, #0x80
0008  d282000c  mov       x12, #0x1000
000c  9b0c7d6b  mul       x11, x11, x12
0010  d282000c  mov       x12, #0x1000
0014  9b0c7d6b  mul       x11, x11, x12
0018  0b0b014a  add       w10, w10, w11
001c  d280100b  mov       x11, #0x80
0020  d282000c  mov       x12, #0x1000
0024  9b0c7d6b  mul       x11, x11, x12
0028  d282000c  mov       x12, #0x1000
002c  9b0c7d6b  mul       x11, x11, x12
0030  0b0b0141  add       w1, w10, w11
0034  aa0103e0  mov       x0, x1
0038  d65f03c0  ret

conversions_checked16:
0000  d3407c0a  ubfx      x10, x0, #0, #32
0004  d280100b  mov       x11, #0x80
0008  d282000c  mov       x12, #0x1000
000c  9b0c7d6b  mul       x11, x11, x12
0010  d282000c  mov       x12, #0x1000
0014  9b0c7d6b  mul       x11, x11, x12
0018  0b0b014a  add       w10, w10, w11
001c  d280100b  mov       x11, #0x80
0020  d282000c  mov       x12, #0x1000
0024  9b0c7d6b  mul       x11, x11, x12
0028  d282000c  mov       x12, #0x1000
002c  9b0c7d6b  mul       x11, x11, x12
0030  0b0b0141  add       w1, w10, w11
0034  aa0103e0  mov       x0, x1
0038  d65f03c0  ret

conversions_bump8:
0000  d3407c0a  ubfx      x10, x0, #0, #32
0004  d280100b  mov       x11, #0x80
0008  d282000c  mov       x12, #0x1000
000c  9b0c7d6b  mul       x11, x11, x12
0010  d282000c  mov       x12, #0x1000
0014  9b0c7d6b  mul       x11, x11, x12
0018  0b0b0142  add       w2, w10, w11
001c  d280100b  mov       x11, #0x80
0020  d282000c  mov       x12, #0x1000
0024  9b0c7d6b  mul       x11, x11, x12
0028  9b0c7d6b  mul       x11, x11, x12
002c  9100056a  add       x10, x11, #0x1
0030  8b0a004a  add       x10, x2, x10
0034  cb0b0142  sub       x2, x10, x11
0038  d280100b  mov       x11, #0x80
003c  d282000c  mov       x12, #0x1000
0040  9b0c7d6b  mul       x11, x11, x12
0044  d282000c  mov       x12, #0x1000
0048  9b0c7d6b  mul       x11, x11, x12
004c  0b0b0041  add       w1, w2, w11
0050  aa0103e0  mov       x0, x1
0054  d65f03c0  ret

conversions_bump16:
0000  d3407c0a  ubfx      x10, x0, #0, #32
0004  d280100b  mov       x11, #0x80
0008  d282000c  mov       x12, #0x1000
000c  9b0c7d6b  mul       x11, x11, x12
0010  d282000c  mov       x12, #0x1000
0014  9b0c7d6b  mul       x11, x11, x12
0018  0b0b0142  add       w2, w10, w11
001c  d280100b  mov       x11, #0x80
0020  d282000c  mov       x12, #0x1000
0024  9b0c7d6b  mul       x11, x11, x12
0028  9b0c7d6b  mul       x11, x11, x12
002c  9100056a  add       x10, x11, #0x1
0030  8b0a004a  add       x10, x2, x10
0034  cb0b0142  sub       x2, x10, x11
0038  d280100b  mov       x11, #0x80
003c  d282000c  mov       x12, #0x1000
0040  9b0c7d6b  mul       x11, x11, x12
0044  d282000c  mov       x12, #0x1000
0048  9b0c7d6b  mul       x11, x11, x12
004c  0b0b0041  add       w1, w2, w11
0050  aa0103e0  mov       x0, x1
0054  d65f03c0  ret
