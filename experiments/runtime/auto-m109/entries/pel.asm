bench_floor:
0000  d65f03c0  ret

entries_pushitem:
0000  d37cec4b  lsl       x11, x2, #4
0004  9100416b  add       x11, x11, #0x10
0008  eb0b003f  cmp       x1, x11
000c  54000123  b.lo      +0x30
0010  d37cec47  lsl       x7, x2, #4
0014  f940006a  ldr       x10, [x3]
0018  f827680a  str       x10, [x0, x7]
001c  910020ea  add       x10, x7, #0x8
0020  f940046b  ldr       x11, [x3, #0x8]
0024  f82a680b  str       x11, [x0, x10]
0028  91000440  add       x0, x2, #0x1
002c  14000002  b         +0x34
0030  aa0203e0  mov       x0, x2
0034  d65f03c0  ret

entries_getitem:
0000  d37cec46  lsl       x6, x2, #4
0004  f866680a  ldr       x10, [x0, x6]
0008  f900006a  str       x10, [x3]
000c  910020ca  add       x10, x6, #0x8
0010  f86a680a  ldr       x10, [x0, x10]
0014  f900046a  str       x10, [x3, #0x8]
0018  d2800200  mov       x0, #0x10
001c  d65f03c0  ret

entries_setitem:
0000  d37cec46  lsl       x6, x2, #4
0004  f940006a  ldr       x10, [x3]
0008  f826680a  str       x10, [x0, x6]
000c  910020ca  add       x10, x6, #0x8
0010  f940046b  ldr       x11, [x3, #0x8]
0014  f82a680b  str       x11, [x0, x10]
0018  d2800200  mov       x0, #0x10
001c  d65f03c0  ret

entries_pushwire:
0000  d28000ac  mov       x12, #0x5
0004  9b0c7c4b  mul       x11, x2, x12
0008  9100156b  add       x11, x11, #0x5
000c  eb0b003f  cmp       x1, x11
0010  54000163  b.lo      +0x3c
0014  d28000ab  mov       x11, #0x5
0018  9b0b7c47  mul       x7, x2, x11
001c  b940006a  ldr       w10, [x3]
0020  b827680a  str       w10, [x0, x7]
0024  910010ea  add       x10, x7, #0x4
0028  d280008b  mov       x11, #0x4
002c  386b686b  ldrb      w11, [x3, x11]
0030  382a680b  strb      w11, [x0, x10]
0034  91000440  add       x0, x2, #0x1
0038  14000002  b         +0x40
003c  aa0203e0  mov       x0, x2
0040  d65f03c0  ret

entries_getwire:
0000  d28000ab  mov       x11, #0x5
0004  9b0b7c46  mul       x6, x2, x11
0008  b866680a  ldr       w10, [x0, x6]
000c  b900006a  str       w10, [x3]
0010  d280008a  mov       x10, #0x4
0014  910010cb  add       x11, x6, #0x4
0018  386b680b  ldrb      w11, [x0, x11]
001c  382a686b  strb      w11, [x3, x10]
0020  d28000a0  mov       x0, #0x5
0024  d65f03c0  ret

entries_setwire:
0000  d28000ab  mov       x11, #0x5
0004  9b0b7c46  mul       x6, x2, x11
0008  b940006a  ldr       w10, [x3]
000c  b826680a  str       w10, [x0, x6]
0010  910010ca  add       x10, x6, #0x4
0014  d280008b  mov       x11, #0x4
0018  386b686b  ldrb      w11, [x3, x11]
001c  382a680b  strb      w11, [x0, x10]
0020  d28000a0  mov       x0, #0x5
0024  d65f03c0  ret

entries_keyitem:
0000  91001043  add       x3, x2, #0x4
0004  b8636800  ldr       w0, [x0, x3]
0008  d65f03c0  ret

entries_keywire:
0000  91000443  add       x3, x2, #0x1
0004  b8636800  ldr       w0, [x0, x3]
0008  5ac00800  rev       w0, w0
000c  d65f03c0  ret
