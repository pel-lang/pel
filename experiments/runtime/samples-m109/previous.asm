bench_floor:
0000  d65f03c0  ret

samples_get_code:
0000  91001c4a  add       x10, x2, #0x7
0004  386a680a  ldrb      w10, [x0, x10]
0008  13001d40  sxtb      w0, w10
000c  d65f03c0  ret

samples_set_code:
0000  91001c4a  add       x10, x2, #0x7
0004  d3401c6b  ubfx      x11, x3, #0, #8
0008  382a680b  strb      w11, [x0, x10]
000c  91003440  add       x0, x2, #0xd
0010  d65f03c0  ret

samples_wrap_code:
0000  d3401c6a  ubfx      x10, x3, #0, #8
0004  9102014a  add       x10, x10, #0x80
0008  d3401d4a  ubfx      x10, x10, #0, #8
000c  d2800feb  mov       x11, #0x7f
0010  d282000c  mov       x12, #0x1000
0014  9b0c7d6b  mul       x11, x11, x12
0018  913ffd6b  add       x11, x11, #0xfff
001c  d374cd6b  lsl       x11, x11, #12
0020  913e016b  add       x11, x11, #0xf80
0024  8b0b0145  add       x5, x10, x11
0028  91001c4a  add       x10, x2, #0x7
002c  d3401cab  ubfx      x11, x5, #0, #8
0030  382a680b  strb      w11, [x0, x10]
0034  91003440  add       x0, x2, #0xd
0038  d65f03c0  ret

samples_get_temp:
0000  9100044a  add       x10, x2, #0x1
0004  386a680a  ldrb      w10, [x0, x10]
0008  d378dd4a  lsl       x10, x10, #8
000c  9100044b  add       x11, x2, #0x1
0010  9100056b  add       x11, x11, #0x1
0014  386b680b  ldrb      w11, [x0, x11]
0018  8b0b014a  add       x10, x10, x11
001c  13003d40  sxth      w0, w10
0020  d65f03c0  ret

samples_set_temp:
0000  9100044a  add       x10, x2, #0x1
0004  d3403c6b  ubfx      x11, x3, #0, #16
0008  d348fd6c  lsr       x12, x11, #8
000c  382a680c  strb      w12, [x0, x10]
0010  9100054a  add       x10, x10, #0x1
0014  382a680b  strb      w11, [x0, x10]
0018  91003440  add       x0, x2, #0xd
001c  d65f03c0  ret

samples_wrap_temp:
0000  d3403c6a  ubfx      x10, x3, #0, #16
0004  d290000b  mov       x11, #0x8000
0008  8b0b014a  add       x10, x10, x11
000c  d3403d4a  ubfx      x10, x10, #0, #16
0010  d2800feb  mov       x11, #0x7f
0014  d282000c  mov       x12, #0x1000
0018  9b0c7d6b  mul       x11, x11, x12
001c  913fe16b  add       x11, x11, #0xff8
0020  d374cd6b  lsl       x11, x11, #12
0024  8b0b0145  add       x5, x10, x11
0028  9100044a  add       x10, x2, #0x1
002c  d3403cab  ubfx      x11, x5, #0, #16
0030  d348fd6c  lsr       x12, x11, #8
0034  382a680c  strb      w12, [x0, x10]
0038  9100054a  add       x10, x10, #0x1
003c  382a680b  strb      w11, [x0, x10]
0040  91003440  add       x0, x2, #0xd
0044  d65f03c0  ret

samples_get_delta:
0000  91000c4a  add       x10, x2, #0x3
0004  91000d4a  add       x10, x10, #0x3
0008  386a680a  ldrb      w10, [x0, x10]
000c  d378dd4a  lsl       x10, x10, #8
0010  91000c4b  add       x11, x2, #0x3
0014  9100096b  add       x11, x11, #0x2
0018  386b680b  ldrb      w11, [x0, x11]
001c  8b0b014a  add       x10, x10, x11
0020  d378dd4a  lsl       x10, x10, #8
0024  91000c4b  add       x11, x2, #0x3
0028  9100056b  add       x11, x11, #0x1
002c  386b680b  ldrb      w11, [x0, x11]
0030  8b0b014a  add       x10, x10, x11
0034  d378dd4a  lsl       x10, x10, #8
0038  91000c4b  add       x11, x2, #0x3
003c  386b680b  ldrb      w11, [x0, x11]
0040  0b0b014a  add       w10, w10, w11
0044  d3407d40  ubfx      x0, x10, #0, #32
0048  d65f03c0  ret

samples_set_delta:
0000  91000c4a  add       x10, x2, #0x3
0004  d3407c6b  ubfx      x11, x3, #0, #32
0008  382a680b  strb      w11, [x0, x10]
000c  9100054c  add       x12, x10, #0x1
0010  d348fd6d  lsr       x13, x11, #8
0014  382c680d  strb      w13, [x0, x12]
0018  9100094c  add       x12, x10, #0x2
001c  d350fd6d  lsr       x13, x11, #16
0020  382c680d  strb      w13, [x0, x12]
0024  91000d4a  add       x10, x10, #0x3
0028  d358fd6b  lsr       x11, x11, #24
002c  382a680b  strb      w11, [x0, x10]
0030  91003440  add       x0, x2, #0xd
0034  d65f03c0  ret

samples_get_shift:
0000  9100204a  add       x10, x2, #0x8
0004  386a680a  ldrb      w10, [x0, x10]
0008  d378dd4a  lsl       x10, x10, #8
000c  9100204b  add       x11, x2, #0x8
0010  9100056b  add       x11, x11, #0x1
0014  386b680b  ldrb      w11, [x0, x11]
0018  8b0b014a  add       x10, x10, x11
001c  d378dd4a  lsl       x10, x10, #8
0020  9100204b  add       x11, x2, #0x8
0024  9100096b  add       x11, x11, #0x2
0028  386b680b  ldrb      w11, [x0, x11]
002c  8b0b014a  add       x10, x10, x11
0030  d378dd4a  lsl       x10, x10, #8
0034  9100204b  add       x11, x2, #0x8
0038  91000d6b  add       x11, x11, #0x3
003c  386b680b  ldrb      w11, [x0, x11]
0040  0b0b014a  add       w10, w10, w11
0044  d3407d40  ubfx      x0, x10, #0, #32
0048  d65f03c0  ret

samples_set_shift:
0000  9100204a  add       x10, x2, #0x8
0004  d3407c6b  ubfx      x11, x3, #0, #32
0008  d358fd6c  lsr       x12, x11, #24
000c  382a680c  strb      w12, [x0, x10]
0010  9100054c  add       x12, x10, #0x1
0014  d350fd6d  lsr       x13, x11, #16
0018  382c680d  strb      w13, [x0, x12]
001c  9100094c  add       x12, x10, #0x2
0020  d348fd6d  lsr       x13, x11, #8
0024  382c680d  strb      w13, [x0, x12]
0028  91000d4a  add       x10, x10, #0x3
002c  382a680b  strb      w11, [x0, x10]
0030  91003440  add       x0, x2, #0xd
0034  d65f03c0  ret

samples_get_value:
0000  d280018c  mov       x12, #0xc
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  d37ff88b  lsl       x11, x4, #1
0010  8b0b014a  add       x10, x10, x11
0014  9100194a  add       x10, x10, #0x6
0018  9100054a  add       x10, x10, #0x1
001c  386a680a  ldrb      w10, [x0, x10]
0020  d378dd4a  lsl       x10, x10, #8
0024  d280018d  mov       x13, #0xc
0028  9b0d7c6c  mul       x12, x3, x13
002c  8b0c004b  add       x11, x2, x12
0030  d37ff88c  lsl       x12, x4, #1
0034  8b0c016b  add       x11, x11, x12
0038  9100196b  add       x11, x11, #0x6
003c  386b680b  ldrb      w11, [x0, x11]
0040  8b0b014a  add       x10, x10, x11
0044  13003d40  sxth      w0, w10
0048  d65f03c0  ret

samples_set_value:
0000  d280018c  mov       x12, #0xc
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  d37ff88b  lsl       x11, x4, #1
0010  8b0b014a  add       x10, x10, x11
0014  9100194a  add       x10, x10, #0x6
0018  d3403cab  ubfx      x11, x5, #0, #16
001c  382a680b  strb      w11, [x0, x10]
0020  9100054a  add       x10, x10, #0x1
0024  d348fd6b  lsr       x11, x11, #8
0028  382a680b  strb      w11, [x0, x10]
002c  91007040  add       x0, x2, #0x1c
0030  d65f03c0  ret

samples_get_tick:
0000  d280018c  mov       x12, #0xc
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  9100314a  add       x10, x10, #0xc
0010  91000d4a  add       x10, x10, #0x3
0014  386a680a  ldrb      w10, [x0, x10]
0018  d378dd4a  lsl       x10, x10, #8
001c  d280018d  mov       x13, #0xc
0020  9b0d7c6c  mul       x12, x3, x13
0024  8b0c004b  add       x11, x2, x12
0028  9100316b  add       x11, x11, #0xc
002c  9100096b  add       x11, x11, #0x2
0030  386b680b  ldrb      w11, [x0, x11]
0034  8b0b014a  add       x10, x10, x11
0038  d378dd4a  lsl       x10, x10, #8
003c  d280018d  mov       x13, #0xc
0040  9b0d7c6c  mul       x12, x3, x13
0044  8b0c004b  add       x11, x2, x12
0048  9100316b  add       x11, x11, #0xc
004c  9100056b  add       x11, x11, #0x1
0050  386b680b  ldrb      w11, [x0, x11]
0054  8b0b014a  add       x10, x10, x11
0058  d378dd4a  lsl       x10, x10, #8
005c  d280018d  mov       x13, #0xc
0060  9b0d7c6c  mul       x12, x3, x13
0064  8b0c004b  add       x11, x2, x12
0068  9100316b  add       x11, x11, #0xc
006c  386b680b  ldrb      w11, [x0, x11]
0070  0b0b014a  add       w10, w10, w11
0074  d3407d40  ubfx      x0, x10, #0, #32
0078  d65f03c0  ret

samples_set_tick:
0000  d280018c  mov       x12, #0xc
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  9100314a  add       x10, x10, #0xc
0010  d3407c8b  ubfx      x11, x4, #0, #32
0014  382a680b  strb      w11, [x0, x10]
0018  9100054c  add       x12, x10, #0x1
001c  d348fd6d  lsr       x13, x11, #8
0020  382c680d  strb      w13, [x0, x12]
0024  9100094c  add       x12, x10, #0x2
0028  d350fd6d  lsr       x13, x11, #16
002c  382c680d  strb      w13, [x0, x12]
0030  91000d4a  add       x10, x10, #0x3
0034  d358fd6b  lsr       x11, x11, #24
0038  382a680b  strb      w11, [x0, x10]
003c  91007040  add       x0, x2, #0x1c
0040  d65f03c0  ret
