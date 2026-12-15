bench_floor:
0000  d65f03c0  ret

stores_emit16:
0000  38226803  strb      w3, [x0, x2]
0004  9100044a  add       x10, x2, #0x1
0008  d348fc6b  lsr       x11, x3, #8
000c  382a680b  strb      w11, [x0, x10]
0010  91000840  add       x0, x2, #0x2
0014  d65f03c0  ret

stores_emit32:
0000  38226803  strb      w3, [x0, x2]
0004  9100044a  add       x10, x2, #0x1
0008  d348fc6b  lsr       x11, x3, #8
000c  382a680b  strb      w11, [x0, x10]
0010  9100084a  add       x10, x2, #0x2
0014  d348fc6b  lsr       x11, x3, #8
0018  d348fd6b  lsr       x11, x11, #8
001c  382a680b  strb      w11, [x0, x10]
0020  91000c4a  add       x10, x2, #0x3
0024  d348fc6b  lsr       x11, x3, #8
0028  d348fd6b  lsr       x11, x11, #8
002c  d348fd6b  lsr       x11, x11, #8
0030  382a680b  strb      w11, [x0, x10]
0034  91001040  add       x0, x2, #0x4
0038  d65f03c0  ret

stores_emit64:
0000  38226803  strb      w3, [x0, x2]
0004  9100044a  add       x10, x2, #0x1
0008  d348fc6b  lsr       x11, x3, #8
000c  382a680b  strb      w11, [x0, x10]
0010  9100084a  add       x10, x2, #0x2
0014  d348fc6b  lsr       x11, x3, #8
0018  d348fd6b  lsr       x11, x11, #8
001c  382a680b  strb      w11, [x0, x10]
0020  91000c4a  add       x10, x2, #0x3
0024  d348fc6b  lsr       x11, x3, #8
0028  d348fd6b  lsr       x11, x11, #8
002c  d348fd6b  lsr       x11, x11, #8
0030  382a680b  strb      w11, [x0, x10]
0034  9100104a  add       x10, x2, #0x4
0038  d348fc6b  lsr       x11, x3, #8
003c  d348fd6b  lsr       x11, x11, #8
0040  d348fd6b  lsr       x11, x11, #8
0044  d348fd6b  lsr       x11, x11, #8
0048  382a680b  strb      w11, [x0, x10]
004c  9100144a  add       x10, x2, #0x5
0050  d348fc6b  lsr       x11, x3, #8
0054  d348fd6b  lsr       x11, x11, #8
0058  d348fd6b  lsr       x11, x11, #8
005c  d348fd6b  lsr       x11, x11, #8
0060  d348fd6b  lsr       x11, x11, #8
0064  382a680b  strb      w11, [x0, x10]
0068  9100184a  add       x10, x2, #0x6
006c  d348fc6b  lsr       x11, x3, #8
0070  d348fd6b  lsr       x11, x11, #8
0074  d348fd6b  lsr       x11, x11, #8
0078  d348fd6b  lsr       x11, x11, #8
007c  d348fd6b  lsr       x11, x11, #8
0080  d348fd6b  lsr       x11, x11, #8
0084  382a680b  strb      w11, [x0, x10]
0088  91001c4a  add       x10, x2, #0x7
008c  d348fc6b  lsr       x11, x3, #8
0090  d348fd6b  lsr       x11, x11, #8
0094  d348fd6b  lsr       x11, x11, #8
0098  d348fd6b  lsr       x11, x11, #8
009c  d348fd6b  lsr       x11, x11, #8
00a0  d348fd6b  lsr       x11, x11, #8
00a4  d348fd6b  lsr       x11, x11, #8
00a8  382a680b  strb      w11, [x0, x10]
00ac  91002040  add       x0, x2, #0x8
00b0  d65f03c0  ret

stores_gap:
0000  38226803  strb      w3, [x0, x2]
0004  9100084a  add       x10, x2, #0x2
0008  d348fc6b  lsr       x11, x3, #8
000c  382a680b  strb      w11, [x0, x10]
0010  91000c40  add       x0, x2, #0x3
0014  d65f03c0  ret

stores_header:
0000  d280008b  mov       x11, #0x4
0004  eb0b003f  cmp       x1, x11
0008  54000062  b.hs      +0x14
000c  d2800000  mov       x0, #0x0
0010  14000011  b         +0x54
0014  aa0203e5  mov       x5, x2
0018  d280000a  mov       x10, #0x0
001c  382a6805  strb      w5, [x0, x10]
0020  d280002a  mov       x10, #0x1
0024  d348fcab  lsr       x11, x5, #8
0028  382a680b  strb      w11, [x0, x10]
002c  d280004a  mov       x10, #0x2
0030  d348fcab  lsr       x11, x5, #8
0034  d348fd6b  lsr       x11, x11, #8
0038  382a680b  strb      w11, [x0, x10]
003c  d280006a  mov       x10, #0x3
0040  d348fcab  lsr       x11, x5, #8
0044  d348fd6b  lsr       x11, x11, #8
0048  d348fd6b  lsr       x11, x11, #8
004c  382a680b  strb      w11, [x0, x10]
0050  d2800080  mov       x0, #0x4
0054  d65f03c0  ret

stores_send16:
0000  d348fc6b  lsr       x11, x3, #8
0004  3822680b  strb      w11, [x0, x2]
0008  9100044a  add       x10, x2, #0x1
000c  382a6803  strb      w3, [x0, x10]
0010  91000840  add       x0, x2, #0x2
0014  d65f03c0  ret

stores_send32:
0000  d348fc6b  lsr       x11, x3, #8
0004  d348fd6b  lsr       x11, x11, #8
0008  d348fd6b  lsr       x11, x11, #8
000c  3822680b  strb      w11, [x0, x2]
0010  9100044a  add       x10, x2, #0x1
0014  d348fc6b  lsr       x11, x3, #8
0018  d348fd6b  lsr       x11, x11, #8
001c  382a680b  strb      w11, [x0, x10]
0020  9100084a  add       x10, x2, #0x2
0024  d348fc6b  lsr       x11, x3, #8
0028  382a680b  strb      w11, [x0, x10]
002c  91000c4a  add       x10, x2, #0x3
0030  382a6803  strb      w3, [x0, x10]
0034  91001040  add       x0, x2, #0x4
0038  d65f03c0  ret

stores_send64:
0000  d348fc6b  lsr       x11, x3, #8
0004  d348fd6b  lsr       x11, x11, #8
0008  d348fd6b  lsr       x11, x11, #8
000c  d348fd6b  lsr       x11, x11, #8
0010  d348fd6b  lsr       x11, x11, #8
0014  d348fd6b  lsr       x11, x11, #8
0018  d348fd6b  lsr       x11, x11, #8
001c  3822680b  strb      w11, [x0, x2]
0020  9100044a  add       x10, x2, #0x1
0024  d348fc6b  lsr       x11, x3, #8
0028  d348fd6b  lsr       x11, x11, #8
002c  d348fd6b  lsr       x11, x11, #8
0030  d348fd6b  lsr       x11, x11, #8
0034  d348fd6b  lsr       x11, x11, #8
0038  d348fd6b  lsr       x11, x11, #8
003c  382a680b  strb      w11, [x0, x10]
0040  9100084a  add       x10, x2, #0x2
0044  d348fc6b  lsr       x11, x3, #8
0048  d348fd6b  lsr       x11, x11, #8
004c  d348fd6b  lsr       x11, x11, #8
0050  d348fd6b  lsr       x11, x11, #8
0054  d348fd6b  lsr       x11, x11, #8
0058  382a680b  strb      w11, [x0, x10]
005c  91000c4a  add       x10, x2, #0x3
0060  d348fc6b  lsr       x11, x3, #8
0064  d348fd6b  lsr       x11, x11, #8
0068  d348fd6b  lsr       x11, x11, #8
006c  d348fd6b  lsr       x11, x11, #8
0070  382a680b  strb      w11, [x0, x10]
0074  9100104a  add       x10, x2, #0x4
0078  d348fc6b  lsr       x11, x3, #8
007c  d348fd6b  lsr       x11, x11, #8
0080  d348fd6b  lsr       x11, x11, #8
0084  382a680b  strb      w11, [x0, x10]
0088  9100144a  add       x10, x2, #0x5
008c  d348fc6b  lsr       x11, x3, #8
0090  d348fd6b  lsr       x11, x11, #8
0094  382a680b  strb      w11, [x0, x10]
0098  9100184a  add       x10, x2, #0x6
009c  d348fc6b  lsr       x11, x3, #8
00a0  382a680b  strb      w11, [x0, x10]
00a4  91001c4a  add       x10, x2, #0x7
00a8  382a6803  strb      w3, [x0, x10]
00ac  91002040  add       x0, x2, #0x8
00b0  d65f03c0  ret

stores_two:
0000  38226803  strb      w3, [x0, x2]
0004  9100044a  add       x10, x2, #0x1
0008  d348fc8b  lsr       x11, x4, #8
000c  382a680b  strb      w11, [x0, x10]
0010  91000840  add       x0, x2, #0x2
0014  d65f03c0  ret
