bench_floor:
0000  d65f03c0  ret

nested_get_value:
0000  8b020008  add       x8, x0, x2
0004  8b031108  add       x8, x8, x3, lsl #4
0008  8b040508  add       x8, x8, x4, lsl #1
000c  79401500  ldrh      w0, [x8, #0xa]
0010  d65f03c0  ret

nested_set_value:
0000  8b020008  add       x8, x0, x2
0004  8b031108  add       x8, x8, x3, lsl #4
0008  8b040508  add       x8, x8, x4, lsl #1
000c  79001505  strh      w5, [x8, #0xa]
0010  91014040  add       x0, x2, #0x50
0014  d65f03c0  ret

nested_get_kind:
0000  52800a08  mov       w8, #0x50
0004  8b020009  add       x9, x0, x2
0008  9b082468  madd      x8, x3, x8, x9
000c  8b041108  add       x8, x8, x4, lsl #4
0010  39404100  ldrb      w0, [x8, #0x10]
0014  d65f03c0  ret

nested_set_kind:
0000  52800a08  mov       w8, #0x50
0004  8b020009  add       x9, x0, x2
0008  9b082468  madd      x8, x3, x8, x9
000c  8b041108  add       x8, x8, x4, lsl #4
0010  39004105  strb      w5, [x8, #0x10]
0014  9102c040  add       x0, x2, #0xb0
0018  d65f03c0  ret

nested_get_id:
0000  8b030c68  add       x8, x3, x3, lsl #3
0004  8b020009  add       x9, x0, x2
0008  8b080128  add       x8, x9, x8
000c  b8402108  ldur      w8, [x8, #0x2]
0010  5ac00900  rev       w0, w8
0014  d65f03c0  ret

nested_set_id:
0000  5ac00888  rev       w8, w4
0004  8b030c69  add       x9, x3, x3, lsl #3
0008  8b02000a  add       x10, x0, x2
000c  8b090149  add       x9, x10, x9
0010  b8002128  stur      w8, [x9, #0x2]
0014  91008040  add       x0, x2, #0x20
0018  d65f03c0  ret
