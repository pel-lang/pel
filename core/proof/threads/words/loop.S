.arch armv8.4-a
.text
.p2align 2
strb w1, [x9, x5]
add x2, x2, #1
stlr x2, [x3]
ldapr x4, [x6]
sub x4, x4, x2
cbnz x4, .-8
ldrb w0, [x9, x7]
strb w0, [x9, x5]
sub x4, x10, x2
cbnz x4, .-32
ret
ldapr x4, [x3]
sub x4, x4, x2
cbnz x4, .-8
ldrb w0, [x9, x5]
add x0, x0, #1
strb w0, [x9, x7]
stlr x2, [x6]
ret
