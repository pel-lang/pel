_pel_atomic:
    ldar x8, [x0]
    sub sp, sp, #48
    str x0, [sp]
    str x1, [sp, #8]
    str x2, [sp, #16]
    str x30, [sp, #24]
    str x8, [sp, #32]
    mov x0, x8
    adr x9, next_value
    blr x9
    mov x9, x0
    ldr x0, [sp]
    ldr x1, [sp, #8]
    ldr x2, [sp, #16]
    ldr x30, [sp, #24]
    ldr x8, [sp, #32]
    add sp, sp, #48
    mov x10, x8
    casal x10, x9, [x0]
    cmp x10, x8
    b.ne _pel_atomic
    mov x0, x10
    ret
next_value:
