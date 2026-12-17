bench_floor:
0000  d65f03c0  ret

nested_get_value:
0000  d37cec6b  lsl       x11, x3, #4
0004  8b0b004a  add       x10, x2, x11
0008  d37ff88b  lsl       x11, x4, #1
000c  8b0b014a  add       x10, x10, x11
0010  9100294a  add       x10, x10, #0xa
0014  9100054b  add       x11, x10, #0x1
0018  386b680b  ldrb      w11, [x0, x11]
001c  d378dd6b  lsl       x11, x11, #8
0020  386a680a  ldrb      w10, [x0, x10]
0024  8b0a0165  add       x5, x11, x10
0028  aa0503e0  mov       x0, x5
002c  d65f03c0  ret

nested_set_value:
0000  d37cec6b  lsl       x11, x3, #4
0004  8b0b004a  add       x10, x2, x11
0008  d37ff88b  lsl       x11, x4, #1
000c  8b0b014a  add       x10, x10, x11
0010  9100294a  add       x10, x10, #0xa
0014  382a6805  strb      w5, [x0, x10]
0018  9100054a  add       x10, x10, #0x1
001c  d348fcab  lsr       x11, x5, #8
0020  382a680b  strb      w11, [x0, x10]
0024  91014046  add       x6, x2, #0x50
0028  aa0603e0  mov       x0, x6
002c  d65f03c0  ret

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
001c  9102c046  add       x6, x2, #0xb0
0020  aa0603e0  mov       x0, x6
0024  d65f03c0  ret

nested_get_id:
0000  d280012c  mov       x12, #0x9
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  9100094a  add       x10, x10, #0x2
0010  386a680b  ldrb      w11, [x0, x10]
0014  d378dd6b  lsl       x11, x11, #8
0018  9100054c  add       x12, x10, #0x1
001c  386c680c  ldrb      w12, [x0, x12]
0020  8b0c016b  add       x11, x11, x12
0024  d378dd6b  lsl       x11, x11, #8
0028  9100094c  add       x12, x10, #0x2
002c  386c680c  ldrb      w12, [x0, x12]
0030  8b0c016b  add       x11, x11, x12
0034  d378dd6b  lsl       x11, x11, #8
0038  91000d4a  add       x10, x10, #0x3
003c  386a680a  ldrb      w10, [x0, x10]
0040  8b0a0164  add       x4, x11, x10
0044  aa0403e0  mov       x0, x4
0048  d65f03c0  ret

nested_set_id:
0000  d280012c  mov       x12, #0x9
0004  9b0c7c6b  mul       x11, x3, x12
0008  8b0b004a  add       x10, x2, x11
000c  9100094a  add       x10, x10, #0x2
0010  d358fc8b  lsr       x11, x4, #24
0014  382a680b  strb      w11, [x0, x10]
0018  9100054b  add       x11, x10, #0x1
001c  d350fc8c  lsr       x12, x4, #16
0020  382b680c  strb      w12, [x0, x11]
0024  9100094b  add       x11, x10, #0x2
0028  d348fc8c  lsr       x12, x4, #8
002c  382b680c  strb      w12, [x0, x11]
0030  91000d4a  add       x10, x10, #0x3
0034  382a6804  strb      w4, [x0, x10]
0038  91008045  add       x5, x2, #0x20
003c  aa0503e0  mov       x0, x5
0040  d65f03c0  ret
