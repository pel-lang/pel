bench_floor:
0000  d65f03c0  ret

records_read_stamp:
0000  91002043  add       x3, x2, #0x8
0004  f8636800  ldr       x0, [x0, x3]
0008  d65f03c0  ret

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
0008  91004144  add       x4, x10, #0x10
000c  78646800  ldrh      w0, [x0, x4]
0010  d65f03c0  ret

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
0000  91000443  add       x3, x2, #0x1
0004  b8636800  ldr       w0, [x0, x3]
0008  5ac00800  rev       w0, w0
000c  d65f03c0  ret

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
