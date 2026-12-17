bench_floor:
0000  d65f03c0  ret

records_read_stamp:
0000  9100204a  add       x10, x2, #0x8
0004  91001d4b  add       x11, x10, #0x7
0008  386b680b  ldrb      w11, [x0, x11]
000c  d378dd6b  lsl       x11, x11, #8
0010  9100194c  add       x12, x10, #0x6
0014  386c680c  ldrb      w12, [x0, x12]
0018  8b0c016b  add       x11, x11, x12
001c  d378dd6b  lsl       x11, x11, #8
0020  9100154c  add       x12, x10, #0x5
0024  386c680c  ldrb      w12, [x0, x12]
0028  8b0c016b  add       x11, x11, x12
002c  d378dd6b  lsl       x11, x11, #8
0030  9100114c  add       x12, x10, #0x4
0034  386c680c  ldrb      w12, [x0, x12]
0038  8b0c016b  add       x11, x11, x12
003c  d378dd6b  lsl       x11, x11, #8
0040  91000d4c  add       x12, x10, #0x3
0044  386c680c  ldrb      w12, [x0, x12]
0048  8b0c016b  add       x11, x11, x12
004c  d378dd6b  lsl       x11, x11, #8
0050  9100094c  add       x12, x10, #0x2
0054  386c680c  ldrb      w12, [x0, x12]
0058  8b0c016b  add       x11, x11, x12
005c  d378dd6b  lsl       x11, x11, #8
0060  9100054c  add       x12, x10, #0x1
0064  386c680c  ldrb      w12, [x0, x12]
0068  8b0c016b  add       x11, x11, x12
006c  d378dd6b  lsl       x11, x11, #8
0070  386a680a  ldrb      w10, [x0, x10]
0074  8b0a0160  add       x0, x11, x10
0078  d65f03c0  ret

records_write_stamp:
0000  9100204a  add       x10, x2, #0x8
0004  382a6803  strb      w3, [x0, x10]
0008  9100054b  add       x11, x10, #0x1
000c  d348fc6c  lsr       x12, x3, #8
0010  382b680c  strb      w12, [x0, x11]
0014  9100094b  add       x11, x10, #0x2
0018  d350fc6c  lsr       x12, x3, #16
001c  382b680c  strb      w12, [x0, x11]
0020  91000d4b  add       x11, x10, #0x3
0024  d358fc6c  lsr       x12, x3, #24
0028  382b680c  strb      w12, [x0, x11]
002c  9100114b  add       x11, x10, #0x4
0030  d360fc6c  lsr       x12, x3, #32
0034  382b680c  strb      w12, [x0, x11]
0038  9100154b  add       x11, x10, #0x5
003c  d368fc6c  lsr       x12, x3, #40
0040  382b680c  strb      w12, [x0, x11]
0044  9100194b  add       x11, x10, #0x6
0048  d370fc6c  lsr       x12, x3, #48
004c  382b680c  strb      w12, [x0, x11]
0050  91001d4a  add       x10, x10, #0x7
0054  d378fc6b  lsr       x11, x3, #56
0058  382a680b  strb      w11, [x0, x10]
005c  91008040  add       x0, x2, #0x20
0060  d65f03c0  ret

records_read_sample:
0000  d37ff86b  lsl       x11, x3, #1
0004  8b0b004a  add       x10, x2, x11
0008  9100414a  add       x10, x10, #0x10
000c  9100054b  add       x11, x10, #0x1
0010  386b680b  ldrb      w11, [x0, x11]
0014  d378dd6b  lsl       x11, x11, #8
0018  386a680a  ldrb      w10, [x0, x10]
001c  8b0a0160  add       x0, x11, x10
0020  d65f03c0  ret

records_write_sample:
0000  d37ff86b  lsl       x11, x3, #1
0004  8b0b004a  add       x10, x2, x11
0008  9100414a  add       x10, x10, #0x10
000c  382a6804  strb      w4, [x0, x10]
0010  9100054a  add       x10, x10, #0x1
0014  d348fc8b  lsr       x11, x4, #8
0018  382a680b  strb      w11, [x0, x10]
001c  91008040  add       x0, x2, #0x20
0020  d65f03c0  ret

records_read_count:
0000  9100044a  add       x10, x2, #0x1
0004  386a680b  ldrb      w11, [x0, x10]
0008  d378dd6b  lsl       x11, x11, #8
000c  9100054c  add       x12, x10, #0x1
0010  386c680c  ldrb      w12, [x0, x12]
0014  8b0c016b  add       x11, x11, x12
0018  d378dd6b  lsl       x11, x11, #8
001c  9100094c  add       x12, x10, #0x2
0020  386c680c  ldrb      w12, [x0, x12]
0024  8b0c016b  add       x11, x11, x12
0028  d378dd6b  lsl       x11, x11, #8
002c  91000d4a  add       x10, x10, #0x3
0030  386a680a  ldrb      w10, [x0, x10]
0034  8b0a0160  add       x0, x11, x10
0038  d65f03c0  ret

records_write_count:
0000  9100044a  add       x10, x2, #0x1
0004  d358fc6b  lsr       x11, x3, #24
0008  382a680b  strb      w11, [x0, x10]
000c  9100054b  add       x11, x10, #0x1
0010  d350fc6c  lsr       x12, x3, #16
0014  382b680c  strb      w12, [x0, x11]
0018  9100094b  add       x11, x10, #0x2
001c  d348fc6c  lsr       x12, x3, #8
0020  382b680c  strb      w12, [x0, x11]
0024  91000d4a  add       x10, x10, #0x3
0028  382a6803  strb      w3, [x0, x10]
002c  91001c40  add       x0, x2, #0x7
0030  d65f03c0  ret
