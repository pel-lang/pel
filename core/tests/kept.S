#ifdef __APPLE__
#define kept _kept
#endif
.text
.p2align 2
.globl kept
kept:
    stp x29, x30, [sp, #-208]!
    stp x19, x20, [sp, #16]
    str x4, [sp, #32]
    stp q8, q9, [sp, #48]
    stp q10, q11, [sp, #80]
    stp q12, q13, [sp, #112]
    stp q14, q15, [sp, #144]
    mov x16, #1616
    mov x17, #1717
    mov x19, #1919
    mov x20, #2020
    movi v8.16b, #8
    movi v9.16b, #9
    movi v10.16b, #10
    movi v11.16b, #11
    movi v12.16b, #12
    movi v13.16b, #13
    movi v14.16b, #14
    movi v15.16b, #15
    blr x3
    ldr x4, [sp, #32]
    str x0, [x4]
    sub x16, x16, #1616
    sub x17, x17, #1717
    sub x19, x19, #1919
    sub x20, x20, #2020
    orr x0, x16, x17
    orr x0, x0, x19
    orr x0, x0, x20
    movi v1.16b, #0
    movi v0.16b, #8
    eor v0.16b, v8.16b, v0.16b
    orr v1.16b, v1.16b, v0.16b
    movi v0.16b, #9
    eor v0.16b, v9.16b, v0.16b
    orr v1.16b, v1.16b, v0.16b
    movi v0.16b, #10
    eor v0.16b, v10.16b, v0.16b
    orr v1.16b, v1.16b, v0.16b
    movi v0.16b, #11
    eor v0.16b, v11.16b, v0.16b
    orr v1.16b, v1.16b, v0.16b
    movi v0.16b, #12
    eor v0.16b, v12.16b, v0.16b
    orr v1.16b, v1.16b, v0.16b
    movi v0.16b, #13
    eor v0.16b, v13.16b, v0.16b
    orr v1.16b, v1.16b, v0.16b
    movi v0.16b, #14
    eor v0.16b, v14.16b, v0.16b
    orr v1.16b, v1.16b, v0.16b
    movi v0.16b, #15
    eor v0.16b, v15.16b, v0.16b
    orr v1.16b, v1.16b, v0.16b
    mov x9, v1.d[0]
    mov x10, v1.d[1]
    orr x0, x0, x9
    orr x0, x0, x10
    ldp q14, q15, [sp, #144]
    ldp q12, q13, [sp, #112]
    ldp q10, q11, [sp, #80]
    ldp q8, q9, [sp, #48]
    ldp x19, x20, [sp, #16]
    ldp x29, x30, [sp], #208
    ret
#ifndef __APPLE__
.section .note.GNU-stack,"",%progbits
#endif
