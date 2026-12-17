bench_floor:
0000  d65f03c0  ret

nested_get_value:
0000  d37cec6b  lsl       x11, x3, #4
0004  8b0b004a  add       x10, x2, x11
0008  d37ff88b  lsl       x11, x4, #1
000c  8b0b014a  add       x10, x10, x11
0010  91002945  add       x5, x10, #0xa
0014  78656800  ldrh      w0, [x0, x5]
0018  d65f03c0  ret

nested_set_value:
0000  d37cec6b  lsl       x11, x3, #4
0004  8b0b004a  add       x10, x2, x11
0008  d37ff88b  lsl       x11, x4, #1
000c  8b0b014a  add       x10, x10, x11
0010  9100294b  add       x11, x10, #0xa
0014  782b6805  strh      w5, [x0, x11]
0018  91014040  add       x0, x2, #0x50
001c  d65f03c0  ret

nested_get_kind:
0000  d2800a0c  mov       x12, #0x50
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  d37cec8b  lsl       x11, x4, #4
0010  8b0b014a  add       x10, x10, x11
0014  9100414a  add       x10, x10, #0x10
0018  386a6805  ldrb      w5, [x0, x10]
001c  aa0503e0  mov       x0, x5
0020  d65f03c0  ret

nested_set_kind:
0000  d2800a0c  mov       x12, #0x50
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  d37cec8b  lsl       x11, x4, #4
0010  8b0b014a  add       x10, x10, x11
0014  9100414a  add       x10, x10, #0x10
0018  382a6805  strb      w5, [x0, x10]
001c  9102c040  add       x0, x2, #0xb0
0020  d65f03c0  ret

nested_get_id:
0000  d280012c  mov       x12, #0x9
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  91000944  add       x4, x10, #0x2
0010  b8646800  ldr       w0, [x0, x4]
0014  5ac00800  rev       w0, w0
0018  d65f03c0  ret

nested_set_id:
0000  d280012c  mov       x12, #0x9
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  9100094b  add       x11, x10, #0x2
0010  5ac0088c  rev       w12, w4
0014  b82b680c  str       w12, [x0, x11]
0018  91008040  add       x0, x2, #0x20
001c  d65f03c0  ret
