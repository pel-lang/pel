bench_floor:
0000  d65f03c0  ret

nested_get_value:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000021d  adr       x29, 0x10000184c
0010  d37cec6b  lsl       x11, x3, #4
0014  8b0b004a  add       x10, x2, x11
0018  d37ff88b  lsl       x11, x4, #1
001c  8b0b014a  add       x10, x10, x11
0020  9100294a  add       x10, x10, #0xa
0024  9100054b  add       x11, x10, #0x1
0028  386b680b  ldrb      w11, [x0, x11]
002c  d378dd6b  lsl       x11, x11, #8
0030  386a680a  ldrb      w10, [x0, x10]
0034  8b0a0165  add       x5, x11, x10
0038  aa0503e0  mov       x0, x5
003c  f94003fd  ldr       x29, [sp]
0040  f94007fe  ldr       x30, [sp, #0x8]
0044  910183ff  add       sp, sp, #0x60
0048  d65f03c0  ret

nested_set_value:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000021d  adr       x29, 0x10000194c
0010  d37cec6b  lsl       x11, x3, #4
0014  8b0b004a  add       x10, x2, x11
0018  d37ff88b  lsl       x11, x4, #1
001c  8b0b014a  add       x10, x10, x11
0020  9100294a  add       x10, x10, #0xa
0024  382a6805  strb      w5, [x0, x10]
0028  9100054a  add       x10, x10, #0x1
002c  d348fcab  lsr       x11, x5, #8
0030  382a680b  strb      w11, [x0, x10]
0034  91014046  add       x6, x2, #0x50
0038  aa0603e0  mov       x0, x6
003c  f94003fd  ldr       x29, [sp]
0040  f94007fe  ldr       x30, [sp, #0x8]
0044  910183ff  add       sp, sp, #0x60
0048  d65f03c0  ret

nested_get_kind:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001bd  adr       x29, 0x100001800
0010  d2800a0c  mov       x12, #0x50
0014  9b0c7c6b  mul       x11, x3, x12
0018  8b0b004a  add       x10, x2, x11
001c  d37cec8b  lsl       x11, x4, #4
0020  8b0b014a  add       x10, x10, x11
0024  9100414a  add       x10, x10, #0x10
0028  386a6805  ldrb      w5, [x0, x10]
002c  aa0503e0  mov       x0, x5
0030  f94003fd  ldr       x29, [sp]
0034  f94007fe  ldr       x30, [sp, #0x8]
0038  910183ff  add       sp, sp, #0x60
003c  d65f03c0  ret

nested_set_kind:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001dd  adr       x29, 0x1000018f4
0010  d2800a0c  mov       x12, #0x50
0014  9b0c7c6b  mul       x11, x3, x12
0018  8b0b004a  add       x10, x2, x11
001c  d37cec8b  lsl       x11, x4, #4
0020  8b0b014a  add       x10, x10, x11
0024  9100414a  add       x10, x10, #0x10
0028  382a6805  strb      w5, [x0, x10]
002c  9102c046  add       x6, x2, #0xb0
0030  aa0603e0  mov       x0, x6
0034  f94003fd  ldr       x29, [sp]
0038  f94007fe  ldr       x30, [sp, #0x8]
003c  910183ff  add       sp, sp, #0x60
0040  d65f03c0  ret

nested_get_id:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100002fd  adr       x29, 0x1000017b8
0010  d280012c  mov       x12, #0x9
0014  9b0c7c6b  mul       x11, x3, x12
0018  8b0b004a  add       x10, x2, x11
001c  9100094a  add       x10, x10, #0x2
0020  386a680b  ldrb      w11, [x0, x10]
0024  d378dd6b  lsl       x11, x11, #8
0028  9100054c  add       x12, x10, #0x1
002c  386c680c  ldrb      w12, [x0, x12]
0030  8b0c016b  add       x11, x11, x12
0034  d378dd6b  lsl       x11, x11, #8
0038  9100094c  add       x12, x10, #0x2
003c  386c680c  ldrb      w12, [x0, x12]
0040  8b0c016b  add       x11, x11, x12
0044  d378dd6b  lsl       x11, x11, #8
0048  91000d4a  add       x10, x10, #0x3
004c  386a680a  ldrb      w10, [x0, x10]
0050  8b0a0164  add       x4, x11, x10
0054  aa0403e0  mov       x0, x4
0058  f94003fd  ldr       x29, [sp]
005c  f94007fe  ldr       x30, [sp, #0x8]
0060  910183ff  add       sp, sp, #0x60
0064  d65f03c0  ret

nested_set_id:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100002bd  adr       x29, 0x1000018b0
0010  d280012c  mov       x12, #0x9
0014  9b0c7c6b  mul       x11, x3, x12
0018  8b0b004a  add       x10, x2, x11
001c  9100094a  add       x10, x10, #0x2
0020  d358fc8b  lsr       x11, x4, #24
0024  382a680b  strb      w11, [x0, x10]
0028  9100054b  add       x11, x10, #0x1
002c  d350fc8c  lsr       x12, x4, #16
0030  382b680c  strb      w12, [x0, x11]
0034  9100094b  add       x11, x10, #0x2
0038  d348fc8c  lsr       x12, x4, #8
003c  382b680c  strb      w12, [x0, x11]
0040  91000d4a  add       x10, x10, #0x3
0044  382a6804  strb      w4, [x0, x10]
0048  91008045  add       x5, x2, #0x20
004c  aa0503e0  mov       x0, x5
0050  f94003fd  ldr       x29, [sp]
0054  f94007fe  ldr       x30, [sp, #0x8]
0058  910183ff  add       sp, sp, #0x60
005c  d65f03c0  ret
