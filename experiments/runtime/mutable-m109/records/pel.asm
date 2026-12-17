bench_floor:
0000  d65f03c0  ret

records_read_stamp:
0000  91002043  add       x3, x2, #0x8
0004  f8636800  ldr       x0, [x0, x3]
0008  d65f03c0  ret

records_write_stamp:
0000  9100204a  add       x10, x2, #0x8
0004  f82a6803  str       x3, [x0, x10]
0008  91008040  add       x0, x2, #0x20
000c  d65f03c0  ret

records_read_sample:
0000  d37ff86b  lsl       x11, x3, #1
0004  8b0b004a  add       x10, x2, x11
0008  91004144  add       x4, x10, #0x10
000c  78646800  ldrh      w0, [x0, x4]
0010  d65f03c0  ret

records_write_sample:
0000  d37ff86b  lsl       x11, x3, #1
0004  8b0b004a  add       x10, x2, x11
0008  9100414b  add       x11, x10, #0x10
000c  782b6804  strh      w4, [x0, x11]
0010  91008040  add       x0, x2, #0x20
0014  d65f03c0  ret

records_read_count:
0000  91000443  add       x3, x2, #0x1
0004  b8636800  ldr       w0, [x0, x3]
0008  5ac00800  rev       w0, w0
000c  d65f03c0  ret

records_write_count:
0000  9100044a  add       x10, x2, #0x1
0004  5ac0086b  rev       w11, w3
0008  b82a680b  str       w11, [x0, x10]
000c  91001c40  add       x0, x2, #0x7
0010  d65f03c0  ret
