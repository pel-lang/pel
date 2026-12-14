_integer_accum:
    madd x0, x0, x1, x0
    ret
_integer_high:
    movz x0, #1, lsl #48
    ret
_integer_join:
    movz x11, #1, lsl #32
    madd x0, x1, x11, x0
    ret
_integer_minimum:
    cmp x0, x1
    csel x0, x1, x0, hs
    ret
_integer_priority:
    cmp x2, x1
    csel x0, x0, x3, hs
    ret
_integer_product:
    mul x0, x0, x1
    ret
_integer_same:
    cmp x0, x1
    csel x0, x2, x3, eq
    ret
_integer_signed_pick:
    cmp x1, x3
    csel x0, x2, x0, ge
    ret
_integer_stride:
    madd x0, x2, x1, x0
    ret
