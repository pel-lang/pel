  (!d n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Vimm8 d n m) R W r z c p h nf vf =
    Mach (setv r d (\i. MOD (n + 32 * m) 256)) z c (WADD p 4) h nf vf) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Vadd8 d n m) R W r z c p h nf vf =
    Mach (setv r d (\i. MOD (lanes r n i + lanes r m i) 256)) z c (WADD p 4) h nf vf) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Vge8 d n m) R W r z c p h nf vf =
    Mach (setv r d (\i. if MOD (lanes r m i) 256 <= MOD (lanes r n i) 256 then 255 else 0)) z c (WADD p 4) h nf vf) /\
  (!w t n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Vstore w t n m) R W r z c p h nf vf =
    if r n + r m + w < WORD /\ (!q. r n + r m <= q /\ q < r n + r m + w ==> W q)
    then Mach r z c (WADD p 4) (splice h (r n + r m) w (\i. MOD (lanes r t i) 256)) nf vf
    else Mach r z c p h nf vf) /\
  (!d n R W (r:num -> num) z c p (h:num -> num) nf vf. go (Vdup8 d n) R W r z c p h nf vf =
    Mach (setv r d (\i. MOD (r n) 256)) z c (WADD p 4) h nf vf) /\
