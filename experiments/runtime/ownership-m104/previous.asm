bench_floor:
0000  d65f03c0  ret

handoff_push_all8:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x1000016fc
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10183ff  sub       sp, sp, #0x60
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  1000055d  adr       x29, 0x1000017b8
0044  cb02002a  sub       x10, x1, x2
0048  eb04015f  cmp       x10, x4
004c  54000062  b.hs      +0x58
0050  aa0203e5  mov       x5, x2
0054  14000020  b         +0xd4
0058  aa0103e6  mov       x6, x1
005c  eb0200df  cmp       x6, x2
0060  9a9f27ea  cset      x10, lo
0064  d280000b  mov       x11, #0x0
0068  eb0b015f  cmp       x10, x11
006c  9a9f17ea  cset      x10, eq
0070  eb06003f  cmp       x1, x6
0074  9a9f27eb  cset      x11, lo
0078  d280000c  mov       x12, #0x0
007c  eb0c017f  cmp       x11, x12
0080  9a9f17eb  cset      x11, eq
0084  8b0b014a  add       x10, x10, x11
0088  d280004b  mov       x11, #0x2
008c  eb0b015f  cmp       x10, x11
0090  54000201  b.ne      +0xd0
0094  aa0203e7  mov       x7, x2
0098  d2800008  mov       x8, #0x0
009c  eb04011f  cmp       x8, x4
00a0  54000142  b.hs      +0xc8
00a4  eb0600ff  cmp       x7, x6
00a8  540000e2  b.hs      +0xc4
00ac  38686869  ldrb      w9, [x3, x8]
00b0  910004e7  add       x7, x7, #0x1
00b4  d10004ea  sub       x10, x7, #0x1
00b8  382a6809  strb      w9, [x0, x10]
00bc  91000508  add       x8, x8, #0x1
00c0  14000001  b         +0xc4
00c4  17fffff6  b         +0x9c
00c8  aa0703e5  mov       x5, x7
00cc  14000002  b         +0xd4
00d0  d2800005  mov       x5, #0x0
00d4  aa0503e0  mov       x0, x5
00d8  f94003fd  ldr       x29, [sp]
00dc  f94007fe  ldr       x30, [sp, #0x8]
00e0  910183ff  add       sp, sp, #0x60
00e4  d65f03c0  ret

handoff_push_all64:
0000  d10183ff  sub       sp, sp, #0x60
0004  f90003fd  str       x29, [sp]
0008  f90007fe  str       x30, [sp, #0x8]
000c  1000011d  adr       x29, 0x10000160c
0010  d63f03a0  blr       x29
0014  aa0003e5  mov       x5, x0
0018  aa0503e0  mov       x0, x5
001c  f94003fd  ldr       x29, [sp]
0020  f94007fe  ldr       x30, [sp, #0x8]
0024  910183ff  add       sp, sp, #0x60
0028  d65f03c0  ret
002c  14000001  b         +0x30
0030  14000001  b         +0x34
0034  d10183ff  sub       sp, sp, #0x60
0038  f90003fd  str       x29, [sp]
003c  f90007fe  str       x30, [sp, #0x8]
0040  1000055d  adr       x29, 0x1000016c8
0044  cb02002a  sub       x10, x1, x2
0048  eb04015f  cmp       x10, x4
004c  54000062  b.hs      +0x58
0050  aa0203e5  mov       x5, x2
0054  14000020  b         +0xd4
0058  aa0103e6  mov       x6, x1
005c  eb0200df  cmp       x6, x2
0060  9a9f27ea  cset      x10, lo
0064  d280000b  mov       x11, #0x0
0068  eb0b015f  cmp       x10, x11
006c  9a9f17ea  cset      x10, eq
0070  eb06003f  cmp       x1, x6
0074  9a9f27eb  cset      x11, lo
0078  d280000c  mov       x12, #0x0
007c  eb0c017f  cmp       x11, x12
0080  9a9f17eb  cset      x11, eq
0084  8b0b014a  add       x10, x10, x11
0088  d280004b  mov       x11, #0x2
008c  eb0b015f  cmp       x10, x11
0090  54000201  b.ne      +0xd0
0094  aa0203e7  mov       x7, x2
0098  d2800008  mov       x8, #0x0
009c  eb04011f  cmp       x8, x4
00a0  54000142  b.hs      +0xc8
00a4  eb0600ff  cmp       x7, x6
00a8  540000e2  b.hs      +0xc4
00ac  f8687869  ldr       x9, [x3, x8, lsl #3]
00b0  910004e7  add       x7, x7, #0x1
00b4  d10004ea  sub       x10, x7, #0x1
00b8  f82a7809  str       x9, [x0, x10, lsl #3]
00bc  91000508  add       x8, x8, #0x1
00c0  14000001  b         +0xc4
00c4  17fffff6  b         +0x9c
00c8  aa0703e5  mov       x5, x7
00cc  14000002  b         +0xd4
00d0  d2800005  mov       x5, #0x0
00d4  aa0503e0  mov       x0, x5
00d8  f94003fd  ldr       x29, [sp]
00dc  f94007fe  ldr       x30, [sp, #0x8]
00e0  910183ff  add       sp, sp, #0x60
00e4  d65f03c0  ret
