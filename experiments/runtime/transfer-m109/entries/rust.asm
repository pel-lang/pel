bench_floor:
0000  d65f03c0  ret

entries_pushitem:
0000  d37cec48  lsl       x8, x2, #4
0004  cb080029  sub       x9, x1, x8
0008  f100413f  cmp       x9, #0x10
000c  54000083  b.lo      +0x1c
0010  3dc00060  ldr       q0, [x3]
0014  3ca86800  str       q0, [x0, x8]
0018  91000442  add       x2, x2, #0x1
001c  aa0203e0  mov       x0, x2
0020  d65f03c0  ret

entries_getitem:
0000  3ce27800  ldr       q0, [x0, x2, lsl #4]
0004  3d800060  str       q0, [x3]
0008  52800200  mov       w0, #0x10
000c  d65f03c0  ret

entries_setitem:
0000  3dc00060  ldr       q0, [x3]
0004  3ca27800  str       q0, [x0, x2, lsl #4]
0008  52800200  mov       w0, #0x10
000c  d65f03c0  ret

entries_pushwire:
0000  8b020848  add       x8, x2, x2, lsl #2
0004  cb080029  sub       x9, x1, x8
0008  f100153f  cmp       x9, #0x5
000c  540000e3  b.lo      +0x28
0010  8b080008  add       x8, x0, x8
0014  b9400069  ldr       w9, [x3]
0018  3940106a  ldrb      w10, [x3, #0x4]
001c  3900110a  strb      w10, [x8, #0x4]
0020  b9000109  str       w9, [x8]
0024  91000442  add       x2, x2, #0x1
0028  aa0203e0  mov       x0, x2
002c  d65f03c0  ret

entries_getwire:
0000  8b020848  add       x8, x2, x2, lsl #2
0004  8b080008  add       x8, x0, x8
0008  b9400109  ldr       w9, [x8]
000c  39401108  ldrb      w8, [x8, #0x4]
0010  39001068  strb      w8, [x3, #0x4]
0014  b9000069  str       w9, [x3]
0018  528000a0  mov       w0, #0x5
001c  d65f03c0  ret

entries_setwire:
0000  8b020848  add       x8, x2, x2, lsl #2
0004  8b080008  add       x8, x0, x8
0008  b9400069  ldr       w9, [x3]
000c  3940106a  ldrb      w10, [x3, #0x4]
0010  3900110a  strb      w10, [x8, #0x4]
0014  b9000109  str       w9, [x8]
0018  528000a0  mov       w0, #0x5
001c  d65f03c0  ret

entries_keyitem:
0000  8b020008  add       x8, x0, x2
0004  b9400500  ldr       w0, [x8, #0x4]
0008  d65f03c0  ret

entries_keywire:
0000  8b020008  add       x8, x0, x2
0004  b8401108  ldur      w8, [x8, #0x1]
0008  5ac00900  rev       w0, w8
000c  d65f03c0  ret
