bench_floor:
0000  d65f03c0  ret

conversions_extend8:
0000  13001c00  sxtb      w0, w0
0004  d65f03c0  ret

conversions_extend16:
0000  13003c00  sxth      w0, w0
0004  d65f03c0  ret

conversions_bits8:
0000  13001c00  sxtb      w0, w0
0004  d65f03c0  ret

conversions_bits16:
0000  13003c00  sxth      w0, w0
0004  d65f03c0  ret

conversions_low8:
0000  d3401c00  ubfx      x0, x0, #0, #8
0004  d65f03c0  ret

conversions_low16:
0000  d3403c00  ubfx      x0, x0, #0, #16
0004  d65f03c0  ret

conversions_plus8:
0000  13001c00  sxtb      w0, w0
0004  11000400  add       w0, w0, #0x1
0008  d65f03c0  ret

conversions_minus16:
0000  13003c00  sxth      w0, w0
0004  51001c00  sub       w0, w0, #0x7
0008  d65f03c0  ret

conversions_next8:
0000  11000400  add       w0, w0, #0x1
0004  13001c00  sxtb      w0, w0
0008  d65f03c0  ret

conversions_prev16:
0000  51000400  sub       w0, w0, #0x1
0004  13003c00  sxth      w0, w0
0008  d65f03c0  ret

conversions_checked8:
0000  d3407c00  ubfx      x0, x0, #0, #32
0004  d65f03c0  ret

conversions_checked16:
0000  d3407c00  ubfx      x0, x0, #0, #32
0004  d65f03c0  ret

conversions_bump8:
0000  11000400  add       w0, w0, #0x1
0004  d65f03c0  ret

conversions_bump16:
0000  11000400  add       w0, w0, #0x1
0004  d65f03c0  ret
