_packed_gapped:
    ldrb w10, [x0, x2]
    movz x11, #256
    mul x10, x10, x11
    add x11, x2, #2
    ldrb w11, [x0, x11]
    add x0, x10, x11
    ret
_packed_leading16:
    movz x11, #2
    cmp x1, x11
    b.hs Lleading
    movz x0, #0
    b Ldone
Lleading:
    movz x10, #0
    ldrh w0, [x0, x10]
    rev16 w0, w0
Ldone:
    ret
_packed_little16:
    ldrh w0, [x0, x2]
    ret
_packed_little32:
    movz x10, #1
    ldr w0, [x0, x10]
    ret
_packed_little64:
    ldr x0, [x0, x2]
    ret
_packed_network32:
    add x0, x0, #1
    ldr w0, [x1, x0]
    rev w0, w0
    ret
_packed_network64:
    ldr x0, [x0, x2]
    rev x0, x0
    ret
_packed_split:
    ldrb w10, [x0, x4]
    movz x11, #256
    add x12, x4, #1
    ldrb w12, [x2, x12]
    madd x0, x11, x12, x10
    ret
