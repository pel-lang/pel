bench_floor:
0000  d65f03c0  ret

nested_get_value:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100002bd  adr       x29, 0x100001890
0010  d37cec6b  lsl       x11, x3, #4
0014  8b0b004a  add       x10, x2, x11
0018  d37ff88b  lsl       x11, x4, #1
001c  8b0b014a  add       x10, x10, x11
0020  9100294a  add       x10, x10, #0xa
0024  9100054a  add       x10, x10, #0x1
0028  386a680a  ldrb      w10, [x0, x10]
002c  d378dd4a  lsl       x10, x10, #8
0030  d37cec6c  lsl       x12, x3, #4
0034  8b0c004b  add       x11, x2, x12
0038  d37ff88c  lsl       x12, x4, #1
003c  8b0c016b  add       x11, x11, x12
0040  9100296b  add       x11, x11, #0xa
0044  386b680b  ldrb      w11, [x0, x11]
0048  8b0b0145  add       x5, x10, x11
004c  aa0503e0  mov       x0, x5
0050  f94003fd  ldr       x29, [sp]
0054  f94007fe  ldr       x30, [sp, #0x8]
0058  910183ff  add       sp, sp, #0x60
005c  d65f03c0  ret

nested_set_value:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100002bd  adr       x29, 0x1000019d0
0010  d37cec6b  lsl       x11, x3, #4
0014  8b0b004a  add       x10, x2, x11
0018  d37ff88b  lsl       x11, x4, #1
001c  8b0b014a  add       x10, x10, x11
0020  9100294a  add       x10, x10, #0xa
0024  382a6805  strb      w5, [x0, x10]
0028  d37cec6b  lsl       x11, x3, #4
002c  8b0b004a  add       x10, x2, x11
0030  d37ff88b  lsl       x11, x4, #1
0034  8b0b014a  add       x10, x10, x11
0038  9100294a  add       x10, x10, #0xa
003c  9100054a  add       x10, x10, #0x1
0040  d348fcab  lsr       x11, x5, #8
0044  382a680b  strb      w11, [x0, x10]
0048  91014046  add       x6, x2, #0x50
004c  aa0603e0  mov       x0, x6
0050  f94003fd  ldr       x29, [sp]
0054  f94007fe  ldr       x30, [sp, #0x8]
0058  910183ff  add       sp, sp, #0x60
005c  d65f03c0  ret

nested_get_kind:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  100001bd  adr       x29, 0x100001830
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
000c  100001dd  adr       x29, 0x100001964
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
000c  1000047d  adr       x29, 0x1000017e8
0010  d280012c  mov       x12, #0x9
0014  9b0c7c6b  mul       x11, x3, x12
0018  8b0b004a  add       x10, x2, x11
001c  9100094a  add       x10, x10, #0x2
0020  386a680a  ldrb      w10, [x0, x10]
0024  d378dd4a  lsl       x10, x10, #8
0028  d280012d  mov       x13, #0x9
002c  9b0d7c6c  mul       x12, x3, x13
0030  8b0c004b  add       x11, x2, x12
0034  9100096b  add       x11, x11, #0x2
0038  9100056b  add       x11, x11, #0x1
003c  386b680b  ldrb      w11, [x0, x11]
0040  8b0b014a  add       x10, x10, x11
0044  d378dd4a  lsl       x10, x10, #8
0048  d280012d  mov       x13, #0x9
004c  9b0d7c6c  mul       x12, x3, x13
0050  8b0c004b  add       x11, x2, x12
0054  9100096b  add       x11, x11, #0x2
0058  9100096b  add       x11, x11, #0x2
005c  386b680b  ldrb      w11, [x0, x11]
0060  8b0b014a  add       x10, x10, x11
0064  d378dd4a  lsl       x10, x10, #8
0068  d280012d  mov       x13, #0x9
006c  9b0d7c6c  mul       x12, x3, x13
0070  8b0c004b  add       x11, x2, x12
0074  9100096b  add       x11, x11, #0x2
0078  91000d6b  add       x11, x11, #0x3
007c  386b680b  ldrb      w11, [x0, x11]
0080  8b0b0144  add       x4, x10, x11
0084  aa0403e0  mov       x0, x4
0088  f94003fd  ldr       x29, [sp]
008c  f94007fe  ldr       x30, [sp, #0x8]
0090  910183ff  add       sp, sp, #0x60
0094  d65f03c0  ret

nested_set_id:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000043d  adr       x29, 0x100001920
0010  d280012c  mov       x12, #0x9
0014  9b0c7c6b  mul       x11, x3, x12
0018  8b0b004a  add       x10, x2, x11
001c  9100094a  add       x10, x10, #0x2
0020  d358fc8b  lsr       x11, x4, #24
0024  382a680b  strb      w11, [x0, x10]
0028  d280012c  mov       x12, #0x9
002c  9b0c7c6b  mul       x11, x3, x12
0030  8b0b004a  add       x10, x2, x11
0034  9100094a  add       x10, x10, #0x2
0038  9100054a  add       x10, x10, #0x1
003c  d350fc8b  lsr       x11, x4, #16
0040  382a680b  strb      w11, [x0, x10]
0044  d280012c  mov       x12, #0x9
0048  9b0c7c6b  mul       x11, x3, x12
004c  8b0b004a  add       x10, x2, x11
0050  9100094a  add       x10, x10, #0x2
0054  9100094a  add       x10, x10, #0x2
0058  d348fc8b  lsr       x11, x4, #8
005c  382a680b  strb      w11, [x0, x10]
0060  d280012c  mov       x12, #0x9
0064  9b0c7c6b  mul       x11, x3, x12
0068  8b0b004a  add       x10, x2, x11
006c  9100094a  add       x10, x10, #0x2
0070  91000d4a  add       x10, x10, #0x3
0074  382a6804  strb      w4, [x0, x10]
0078  91008045  add       x5, x2, #0x20
007c  aa0503e0  mov       x0, x5
0080  f94003fd  ldr       x29, [sp]
0084  f94007fe  ldr       x30, [sp, #0x8]
0088  910183ff  add       sp, sp, #0x60
008c  d65f03c0  ret
