_stores_emit16:
    strh w3, [x0, x2]
    add x0, x2, #2
    ret
_stores_emit32:
    str w3, [x0, x2]
    add x0, x2, #4
    ret
_stores_emit64:
    str x3, [x0, x2]
    add x0, x2, #8
    ret
_stores_gap:
    strb w3, [x0, x2]
    add x10, x2, #2
    lsr x11, x3, #8
    strb w11, [x0, x10]
    add x0, x2, #3
    ret
_stores_header:
    movz x11, #4
    cmp x1, x11
    b.hs Lhead
    movz x0, #0
    b Ldone
Lhead:
    movz x5, #0
    str w2, [x0, x5]
    movz x0, #4
Ldone:
    ret
_stores_send16:
    rev16 w10, w3
    strh w10, [x0, x2]
    add x0, x2, #2
    ret
_stores_send32:
    rev w10, w3
    str w10, [x0, x2]
    add x0, x2, #4
    ret
_stores_send64:
    rev x10, x3
    str x10, [x0, x2]
    add x0, x2, #8
    ret
_stores_two:
    strb w3, [x0, x2]
    add x10, x2, #1
    lsr x11, x4, #8
    strb w11, [x0, x10]
    add x0, x2, #2
    ret
