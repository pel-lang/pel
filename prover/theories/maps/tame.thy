  (!d n m. tame (Vimm8 d n m) <=> T) /\
  (!d n m. tame (Vadd8 d n m) <=> T) /\
  (!d n m. tame (Vge8 d n m) <=> T) /\
  (!w d n m. tame (Vstore w d n m) <=> T) /\
  (!d n. tame (Vdup8 d n) <=> T) /\
