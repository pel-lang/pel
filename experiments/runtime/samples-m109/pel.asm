bench_floor:
0000  d65f03c0  ret

samples_get_code:
0000  91001c4a  add       x10, x2, #0x7
0004  38ea6800  ldrsb     w0, [x0, x10]
0008  d65f03c0  ret

samples_set_code:
0000  91001c4a  add       x10, x2, #0x7
0004  382a6803  strb      w3, [x0, x10]
0008  91003440  add       x0, x2, #0xd
000c  d65f03c0  ret

samples_wrap_code:
0000  91001c4a  add       x10, x2, #0x7
0004  382a6803  strb      w3, [x0, x10]
0008  91003440  add       x0, x2, #0xd
000c  d65f03c0  ret

samples_get_temp:
0000  9100044a  add       x10, x2, #0x1
0004  786a680a  ldrh      w10, [x0, x10]
0008  5ac0054a  rev16     w10, w10
000c  13003d40  sxth      w0, w10
0010  d65f03c0  ret

samples_set_temp:
0000  9100044a  add       x10, x2, #0x1
0004  5ac0046b  rev16     w11, w3
0008  782a680b  strh      w11, [x0, x10]
000c  91003440  add       x0, x2, #0xd
0010  d65f03c0  ret

samples_wrap_temp:
0000  9100044a  add       x10, x2, #0x1
0004  5ac0046b  rev16     w11, w3
0008  782a680b  strh      w11, [x0, x10]
000c  91003440  add       x0, x2, #0xd
0010  d65f03c0  ret

samples_get_delta:
0000  91000c4a  add       x10, x2, #0x3
0004  b86a6800  ldr       w0, [x0, x10]
0008  d65f03c0  ret

samples_set_delta:
0000  91000c4a  add       x10, x2, #0x3
0004  b82a6803  str       w3, [x0, x10]
0008  91003440  add       x0, x2, #0xd
000c  d65f03c0  ret

samples_get_shift:
0000  9100204a  add       x10, x2, #0x8
0004  b86a680a  ldr       w10, [x0, x10]
0008  5ac00940  rev       w0, w10
000c  d65f03c0  ret

samples_set_shift:
0000  9100204a  add       x10, x2, #0x8
0004  5ac0086b  rev       w11, w3
0008  b82a680b  str       w11, [x0, x10]
000c  91003440  add       x0, x2, #0xd
0010  d65f03c0  ret

samples_get_value:
0000  d280018c  mov       x12, #0xc
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  d37ff88b  lsl       x11, x4, #1
0010  8b0b014a  add       x10, x10, x11
0014  9100194a  add       x10, x10, #0x6
0018  78ea6800  ldrsh     w0, [x0, x10]
001c  d65f03c0  ret

samples_set_value:
0000  d280018c  mov       x12, #0xc
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  d37ff88b  lsl       x11, x4, #1
0010  8b0b014a  add       x10, x10, x11
0014  9100194b  add       x11, x10, #0x6
0018  782b6805  strh      w5, [x0, x11]
001c  91007040  add       x0, x2, #0x1c
0020  d65f03c0  ret

samples_get_tick:
0000  d280018c  mov       x12, #0xc
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  9100314a  add       x10, x10, #0xc
0010  b86a6800  ldr       w0, [x0, x10]
0014  d65f03c0  ret

samples_set_tick:
0000  d280018c  mov       x12, #0xc
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  9100314b  add       x11, x10, #0xc
0010  b82b6804  str       w4, [x0, x11]
0014  91007040  add       x0, x2, #0x1c
0018  d65f03c0  ret
