bench_floor:
0000  d65f03c0  ret

remap_upper:
0000  d2800005  mov       x5, #0x0
0004  4f04e7e1  movi.16b  v1, #0x9f
0008  4f00e722  movi.16b  v2, #0x19
000c  4f07e403  movi.16b  v3, #0xe0
0010  d280040c  mov       x12, #0x20
0014  eb0c003f  cmp       x1, x12
0018  540002c3  b.lo      +0x70
001c  d100802c  sub       x12, x1, #0x20
0020  3ce56800  ldr       q0, [x0, x5]
0024  4e218404  add.16b   v4, v0, v1
0028  6e243c44  cmhs.16b  v4, v2, v4
002c  6e246c64  umin.16b  v4, v3, v4
0030  4e248404  add.16b   v4, v0, v4
0034  3ca56844  str       q4, [x2, x5]
0038  910040ad  add       x13, x5, #0x10
003c  3ced6800  ldr       q0, [x0, x13]
0040  4e218404  add.16b   v4, v0, v1
0044  6e243c44  cmhs.16b  v4, v2, v4
0048  6e246c64  umin.16b  v4, v3, v4
004c  4e248404  add.16b   v4, v0, v4
0050  3cad6844  str       q4, [x2, x13]
0054  910080a5  add       x5, x5, #0x20
0058  eb05019f  cmp       x12, x5
005c  54fffe22  b.hs      +0x20
0060  eb0100bf  cmp       x5, x1
0064  54000442  b.hs      +0xec
0068  aa0c03e5  mov       x5, x12
006c  17ffffed  b         +0x20
0070  d280010c  mov       x12, #0x8
0074  eb0c003f  cmp       x1, x12
0078  540001e3  b.lo      +0xb4
007c  d100202c  sub       x12, x1, #0x8
0080  fc656800  ldr       d0, [x0, x5]
0084  4e218404  add.16b   v4, v0, v1
0088  6e243c44  cmhs.16b  v4, v2, v4
008c  6e246c64  umin.16b  v4, v3, v4
0090  4e248404  add.16b   v4, v0, v4
0094  fc256844  str       d4, [x2, x5]
0098  910020a5  add       x5, x5, #0x8
009c  eb05019f  cmp       x12, x5
00a0  54ffff02  b.hs      +0x80
00a4  eb0100bf  cmp       x5, x1
00a8  54000222  b.hs      +0xec
00ac  aa0c03e5  mov       x5, x12
00b0  17fffff4  b         +0x80
00b4  eb0100bf  cmp       x5, x1
00b8  540001a2  b.hs      +0xec
00bc  38656806  ldrb      w6, [x0, x5]
00c0  d10080ca  sub       x10, x6, #0x20
00c4  d2800c2b  mov       x11, #0x61
00c8  eb0b00df  cmp       x6, x11
00cc  9a86214a  csel      x10, x10, x6, hs
00d0  d2800f4b  mov       x11, #0x7a
00d4  eb06017f  cmp       x11, x6
00d8  9a86214a  csel      x10, x10, x6, hs
00dc  3825684a  strb      w10, [x2, x5]
00e0  910004a5  add       x5, x5, #0x1
00e4  eb0100bf  cmp       x5, x1
00e8  54fffea3  b.lo      +0xbc
00ec  aa0103e0  mov       x0, x1
00f0  d65f03c0  ret

remap_scale:
0000  d2800005  mov       x5, #0x0
0004  4f07e761  movi.16b  v1, #0xfb
0008  4f01e722  movi.16b  v2, #0x39
000c  4f01e503  movi.16b  v3, #0x28
0010  d280040c  mov       x12, #0x20
0014  eb0c003f  cmp       x1, x12
0018  540002c3  b.lo      +0x70
001c  d100802c  sub       x12, x1, #0x20
0020  3ce56800  ldr       q0, [x0, x5]
0024  4e218404  add.16b   v4, v0, v1
0028  6e243c44  cmhs.16b  v4, v2, v4
002c  6e246c64  umin.16b  v4, v3, v4
0030  4e248404  add.16b   v4, v0, v4
0034  3ca56844  str       q4, [x2, x5]
0038  910040ad  add       x13, x5, #0x10
003c  3ced6800  ldr       q0, [x0, x13]
0040  4e218404  add.16b   v4, v0, v1
0044  6e243c44  cmhs.16b  v4, v2, v4
0048  6e246c64  umin.16b  v4, v3, v4
004c  4e248404  add.16b   v4, v0, v4
0050  3cad6844  str       q4, [x2, x13]
0054  910080a5  add       x5, x5, #0x20
0058  eb05019f  cmp       x12, x5
005c  54fffe22  b.hs      +0x20
0060  eb0100bf  cmp       x5, x1
0064  54000442  b.hs      +0xec
0068  aa0c03e5  mov       x5, x12
006c  17ffffed  b         +0x20
0070  d280010c  mov       x12, #0x8
0074  eb0c003f  cmp       x1, x12
0078  540001e3  b.lo      +0xb4
007c  d100202c  sub       x12, x1, #0x8
0080  fc656800  ldr       d0, [x0, x5]
0084  4e218404  add.16b   v4, v0, v1
0088  6e243c44  cmhs.16b  v4, v2, v4
008c  6e246c64  umin.16b  v4, v3, v4
0090  4e248404  add.16b   v4, v0, v4
0094  fc256844  str       d4, [x2, x5]
0098  910020a5  add       x5, x5, #0x8
009c  eb05019f  cmp       x12, x5
00a0  54ffff02  b.hs      +0x80
00a4  eb0100bf  cmp       x5, x1
00a8  54000222  b.hs      +0xec
00ac  aa0c03e5  mov       x5, x12
00b0  17fffff4  b         +0x80
00b4  eb0100bf  cmp       x5, x1
00b8  540001a2  b.hs      +0xec
00bc  38656806  ldrb      w6, [x0, x5]
00c0  9100a0ca  add       x10, x6, #0x28
00c4  d28000ab  mov       x11, #0x5
00c8  eb0b00df  cmp       x6, x11
00cc  9a86214a  csel      x10, x10, x6, hs
00d0  d28007cb  mov       x11, #0x3e
00d4  eb06017f  cmp       x11, x6
00d8  9a86214a  csel      x10, x10, x6, hs
00dc  3825684a  strb      w10, [x2, x5]
00e0  910004a5  add       x5, x5, #0x1
00e4  eb0100bf  cmp       x5, x1
00e8  54fffea3  b.lo      +0xbc
00ec  aa0103e0  mov       x0, x1
00f0  d65f03c0  ret

remap_mark:
0000  d2800005  mov       x5, #0x0
0004  4f00e401  movi.16b  v1, #0x0
0008  d280040c  mov       x12, #0x20
000c  eb0c003f  cmp       x1, x12
0010  54000243  b.lo      +0x58
0014  d100802c  sub       x12, x1, #0x20
0018  3ce56800  ldr       q0, [x0, x5]
001c  6e218c04  cmeq.16b  v4, v0, v1
0020  4e248404  add.16b   v4, v0, v4
0024  3ca56844  str       q4, [x2, x5]
0028  910040ad  add       x13, x5, #0x10
002c  3ced6800  ldr       q0, [x0, x13]
0030  6e218c04  cmeq.16b  v4, v0, v1
0034  4e248404  add.16b   v4, v0, v4
0038  3cad6844  str       q4, [x2, x13]
003c  910080a5  add       x5, x5, #0x20
0040  eb05019f  cmp       x12, x5
0044  54fffea2  b.hs      +0x18
0048  eb0100bf  cmp       x5, x1
004c  540003a2  b.hs      +0xc0
0050  aa0c03e5  mov       x5, x12
0054  17fffff1  b         +0x18
0058  d280010c  mov       x12, #0x8
005c  eb0c003f  cmp       x1, x12
0060  540001a3  b.lo      +0x94
0064  d100202c  sub       x12, x1, #0x8
0068  fc656800  ldr       d0, [x0, x5]
006c  6e218c04  cmeq.16b  v4, v0, v1
0070  4e248404  add.16b   v4, v0, v4
0074  fc256844  str       d4, [x2, x5]
0078  910020a5  add       x5, x5, #0x8
007c  eb05019f  cmp       x12, x5
0080  54ffff42  b.hs      +0x68
0084  eb0100bf  cmp       x5, x1
0088  540001c2  b.hs      +0xc0
008c  aa0c03e5  mov       x5, x12
0090  17fffff6  b         +0x68
0094  eb0100bf  cmp       x5, x1
0098  54000142  b.hs      +0xc0
009c  38656806  ldrb      w6, [x0, x5]
00a0  d280000b  mov       x11, #0x0
00a4  d2801fea  mov       x10, #0xff
00a8  eb0b00df  cmp       x6, x11
00ac  9a86014a  csel      x10, x10, x6, eq
00b0  3825684a  strb      w10, [x2, x5]
00b4  910004a5  add       x5, x5, #0x1
00b8  eb0100bf  cmp       x5, x1
00bc  54ffff03  b.lo      +0x9c
00c0  aa0103e0  mov       x0, x1
00c4  d65f03c0  ret

remap_clip:
0000  d2800006  mov       x6, #0x0
0004  4e010c81  dup.16b   v1, w4
0008  d280040b  mov       x11, #0x20
000c  eb0b003f  cmp       x1, x11
0010  54000203  b.lo      +0x50
0014  d100802b  sub       x11, x1, #0x20
0018  3ce66800  ldr       q0, [x0, x6]
001c  6e216c04  umin.16b  v4, v0, v1
0020  3ca66844  str       q4, [x2, x6]
0024  910040cc  add       x12, x6, #0x10
0028  3cec6800  ldr       q0, [x0, x12]
002c  6e216c04  umin.16b  v4, v0, v1
0030  3cac6844  str       q4, [x2, x12]
0034  910080c6  add       x6, x6, #0x20
0038  eb06017f  cmp       x11, x6
003c  54fffee2  b.hs      +0x18
0040  eb0100df  cmp       x6, x1
0044  54000342  b.hs      +0xac
0048  aa0b03e6  mov       x6, x11
004c  17fffff3  b         +0x18
0050  d280010b  mov       x11, #0x8
0054  eb0b003f  cmp       x1, x11
0058  54000183  b.lo      +0x88
005c  d100202b  sub       x11, x1, #0x8
0060  fc666800  ldr       d0, [x0, x6]
0064  6e216c04  umin.16b  v4, v0, v1
0068  fc266844  str       d4, [x2, x6]
006c  910020c6  add       x6, x6, #0x8
0070  eb06017f  cmp       x11, x6
0074  54ffff62  b.hs      +0x60
0078  eb0100df  cmp       x6, x1
007c  54000182  b.hs      +0xac
0080  aa0b03e6  mov       x6, x11
0084  17fffff7  b         +0x60
0088  eb0100df  cmp       x6, x1
008c  54000102  b.hs      +0xac
0090  38666807  ldrb      w7, [x0, x6]
0094  eb07009f  cmp       x4, x7
0098  9a8420ea  csel      x10, x7, x4, hs
009c  3826684a  strb      w10, [x2, x6]
00a0  910004c6  add       x6, x6, #0x1
00a4  eb0100df  cmp       x6, x1
00a8  54ffff43  b.lo      +0x90
00ac  aa0103e0  mov       x0, x1
00b0  d65f03c0  ret
