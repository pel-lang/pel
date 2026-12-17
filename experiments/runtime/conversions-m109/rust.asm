bench_floor:
0000  d65f03c0  ret

conversions_extend8:
0000  13001c00  sxtb      w0, w0
0004  d65f03c0  ret

conversions_extend16:
0000  13003c00  sxth      w0, w0
0004  d65f03c0  ret

conversions_bits8:
0000  93401c08  sxtb      x8, w0
0004  2a0803e0  mov       w0, w8
0008  d65f03c0  ret

conversions_bits16:
0000  93403c08  sxth      x8, w0
0004  2a0803e0  mov       w0, w8
0008  d65f03c0  ret

conversions_low8:
0000  12001c00  and       w0, w0, #0xff
0004  d65f03c0  ret

conversions_low16:
0000  12003c00  and       w0, w0, #0xffff
0004  d65f03c0  ret

conversions_plus8:
0000  13001c08  sxtb      w8, w0
0004  11000500  add       w0, w8, #0x1
0008  d65f03c0  ret

conversions_minus16:
0000  13003c08  sxth      w8, w0
0004  51001d00  sub       w0, w8, #0x7
0008  d65f03c0  ret

conversions_next8:
0000  11000408  add       w8, w0, #0x1
0004  13001d00  sxtb      w0, w8
0008  d65f03c0  ret

conversions_prev16:
0000  51000408  sub       w8, w0, #0x1
0004  13003d00  sxth      w0, w8
0008  d65f03c0  ret

conversions_checked8:
0000  d65f03c0  ret

conversions_checked16:
0000  d65f03c0  ret

conversions_bump8:
0000  11000400  add       w0, w0, #0x1
0004  d65f03c0  ret

conversions_bump16:
0000  11000400  add       w0, w0, #0x1
0004  d65f03c0  ret
