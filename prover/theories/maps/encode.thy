  (!d n m. encode (Vimm8 d n m) = 1325458432 + 65536 * m + 32 * n + d) /\
  (!d n m. encode (Vadd8 d n m) = 1310753792 + 65536 * m + 32 * n + d) /\
  (!d n m. encode (Vge8 d n m) = 1847606272 + 65536 * m + 32 * n + d) /\
  (!w d n m. encode (Vstore w d n m) = (if w = 8 then 4229982208 else 1017145344) + 65536 * m + 32 * n + d) /\
  (!d n. encode (Vdup8 d n) = 1308691456 + 32 * n + d) /\
