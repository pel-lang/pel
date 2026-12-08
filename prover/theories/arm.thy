datatype vinstr =
    Vldr num num num num
  | Vceq num num num
  | Vmin num num num
  | Vminv num num
  | Vmov num num;

datatype ainstr =
    Movw num num num num num
  | AddI num num num num num num
  | LogI num num num num num num num
  | Bfm num num num num num num
  | Extr num num num num num
  | Pcrel num num num
  | LogR num num num num num num num num
  | AddR num num num num num num num num
  | AddX num num num num num num num num
  | Adc num num num num num num
  | Ccmp num num num num num num num
  | Csel num num num num num num num
  | Dp1 num num num num
  | Dp2 num num num num num
  | Dp3 num num num num num num num
  | Bcond num num
  | Bl num
  | Breg num num
  | Cbr num num num num
  | Tbr num num num num
  | Ldst num num num num num num
  | Ldsr num num num num num num num
  | Ldlit num num num num
  | Ldp num num num num num num num;

datatype instr =
    Movz num num
  | Mov num num
  | Add num num num
  | Lsr8 num num
  | Cmp num num
  | CsetEq num
  | CsetLo num
  | Ldrb num num num
  | Strb num num num
  | Cbz num num
  | Branch num
  | Ret
  | Undefined
  | Addi num num num
  | Subi num num num
  | Bne num
  | Blo num
  | Vector vinstr
  | Mul num num num
  | Subsp num
  | Addsp num
  | Strx num num
  | Ldrx num num
  | Adr num num
  | Blr num
  | Sub num num num
  | Udiv num num num
  | Andx num num num
  | Orr num num num
  | Eor num num num
  | Spadd num num
  | Ldrq num num num
  | Strq num num num
  | Bhs num
  | Ext ainstr;

datatype mach = Mach (num -> num) bool bool num (num -> num) bool bool;

define WADD a b = MOD (a + b) WORD;

theorem store_exists: ?g. (!(h:num -> num) (a:num) (v:num). g 0 h a v = h) /\
  (!n h a v. g (SUC n) h a v = g n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256))
proof
  use num_rec "\(h:num -> num) (a:num) (v:num). h" "\(g:(num -> num) -> num -> num -> num -> num) (n:num) h a v. g (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)"
  exists "g"; split >> intro >> simp
qed

specify store_def store store_exists;

theorem load_exists: ?g. (!(h:num -> num) (a:num). g 0 h a = 0) /\
  (!n h a. g (SUC n) h a = h a + 256 * g n h (a + 1))
proof
  use num_rec "\(h:num -> num) (a:num). 0" "\(g:(num -> num) -> num -> num) (n:num) h a. h a + 256 * g h (a + 1)"
  exists "g"; split >> intro >> simp
qed

specify load_def load load_exists;

theorem store_outside: !n h a v q. q < a \/ a + n <= q ==> store n h a v q = h q
proof
  apply num_induct
  { intro; rewrite [store_def] }
  { intro; rewrite [store_def]
    have e "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) q = UPDATE h a (MOD v 256) q"
      { apply h1; cases h2 { left; arith } { right; arith } }
    have ne "~(q = (a:num))" { intro; cases h2 >> arith }
    rewrite [e]; unfold [UPDATE_def]; simp }
qed

theorem load_same: !n g h a. (!j. a <= j /\ j < a + n ==> g j = h j) ==> load n g a = load n h a
proof
  apply num_induct
  { intro; rewrite [load_def] }
  { intro; rewrite [load_def]
    have e "g a = (h:num -> num) a" { apply h2 >> arith }
    have t "load n g (a + 1) = load n h (a + 1)" { apply h1; intro; apply h2 >> arith }
    rewrite [e, t] }
qed

define WMUL a b = MOD (a * b) WORD;

define WSUB a b = MOD (a + DIFF WORD b) WORD;

define WDIV a b = if b = 0 then 0 else DIV a b;

define MIN a b = if a <= b then a else b;

define MINV (f:num -> num) =
  MIN (f 0) (MIN (f 1) (MIN (f 2) (MIN (f 3) (MIN (f 4) (MIN (f 5) (MIN (f 6) (MIN (f 7)
  (MIN (f 8) (MIN (f 9) (MIN (f 10) (MIN (f 11) (MIN (f 12) (MIN (f 13) (MIN (f 14)
  (f 15)))))))))))))));

define lanes (r:num -> num) n = slice r (64 + 16 * n);

define setv r d f = splice r (64 + 16 * d) 16 f;

primrec vgo:
  (!w t n m R (r:num -> num) z c p (h:num -> num) nf vf. vgo (Vldr w t n m) R r z c p h nf vf =
    if !i. i < w ==> R (WADD (WADD (r n) (r m)) i)
    then Mach (setv r t (\i. if i < w then h (WADD (WADD (r n) (r m)) i) else 0)) z c (WADD p 4) h nf vf
    else Mach r z c p h nf vf) /\
  (!d n m R r z c p h nf vf. vgo (Vceq d n m) R r z c p h nf vf =
    Mach (setv r d (\i. if lanes r n i = lanes r m i then 255 else 0)) z c (WADD p 4) h nf vf) /\
  (!d n m R r z c p h nf vf. vgo (Vmin d n m) R r z c p h nf vf =
    Mach (setv r d (\i. MIN (lanes r n i) (lanes r m i))) z c (WADD p 4) h nf vf) /\
  (!d n R r z c p h nf vf. vgo (Vminv d n) R r z c p h nf vf =
    Mach (setv r d (\i. if i = 0 then MINV (lanes r n) else 0)) z c (WADD p 4) h nf vf) /\
  (!d n R r z c p h nf vf. vgo (Vmov d n) R r z c p h nf vf =
    Mach (UPDATE r d (lanes r n 0)) z c (WADD p 4) h nf vf);

define alim sf = if sf = 0 then 4294967296 else WORD;

define abits sf = if sf = 0 then 32 else 64;

define aget sf (r:num -> num) n = MOD (if n = 31 then 0 else r n) (alim sf);

define agetsp sf (r:num -> num) n = MOD (r n) (alim sf);

define aput sf (r:num -> num) d v = if d = 31 then r else UPDATE r d (MOD v (alim sf));

define aputsp sf (r:num -> num) d v = UPDATE r d (MOD v (alim sf));

define anot sf x = DIFF (DIFF (alim sf) 1) (MOD x (alim sf));

define afield x lo k = MOD (DIV x (pow2 lo)) (pow2 k);

define ains x lo k v = DIFF x (afield x lo k * pow2 lo) + MOD v (pow2 k) * pow2 lo;

define aneg sf x = DIV (alim sf) 2 <= x;

define arot e x a = MOD (x * pow2 (DIFF e a)) (pow2 e) + DIV x (pow2 a);

define aasr sf x a = if aneg sf x then DIFF (DIFF (alim sf) 1) (DIV (DIFF (DIFF (alim sf) 1) x) (pow2 a)) else DIV x (pow2 a);

define ashift sf t x a =
  if t = 0 then MOD (x * pow2 a) (alim sf) else if t = 1 then DIV x (pow2 a)
  else if t = 2 then aasr sf x a else arot (abits sf) x a;

define asum sf op x y ci = x + (if op = 0 then y else anot sf y) + (if ci then 1 else 0);

define aov sf op x y ci =
  ((aneg sf (MOD x (alim sf)) <=> aneg sf (MOD (if op = 0 then y else anot sf y) (alim sf))) /\
   ~(aneg sf (MOD (asum sf op x y ci) (alim sf)) <=> aneg sf (MOD x (alim sf))));

define aadd sf op s sp d x y ci (r:num -> num) z c p (h:num -> num) nf vf =
  if s = 0 then Mach (if sp then aputsp sf r d (asum sf op x y ci) else aput sf r d (asum sf op x y ci)) z c (WADD p 4) h nf vf
  else Mach (aput sf r d (asum sf op x y ci)) (MOD (asum sf op x y ci) (alim sf) = 0)
    (alim sf <= asum sf op x y ci) (WADD p 4) h (aneg sf (MOD (asum sf op x y ci) (alim sf))) (aov sf op x y ci);

define alog opc x y = if opc = 1 then BOR x y else if opc = 2 then BXOR x y else BAND x y;

define alogic sf opc sp d x y (r:num -> num) z c p (h:num -> num) nf vf =
  if opc = 3 then Mach (aput sf r d (BAND x y)) (BAND x y = 0) F (WADD p 4) h (aneg sf (BAND x y)) F
  else Mach (if sp then aputsp sf r d (alog opc x y) else aput sf r d (alog opc x y)) z c (WADD p 4) h nf vf;

define aesize nb s =
  if nb = 1 then 64 else if s < 32 then 32 else if s < 48 then 16 else if s < 56 then 8 else if s < 60 then 4 else 2;

define arep sf e x = x * DIV (DIFF (alim sf) 1) (DIFF (pow2 e) 1);

define amask sf nb ir is =
  arep sf (aesize nb is) (arot (aesize nb is) (DIFF (pow2 (MOD is (aesize nb is) + 1)) 1) (MOD ir (aesize nb is)));

define abfk r s = if r <= s then DIFF (s + 1) r else s + 1;

define abfpos sf r s = if r <= s then 0 else DIFF (abits sf) r;

define abfsrc r s = if r <= s then r else 0;

define abfm sf opc r s dst src =
  if opc = 1 then ains dst (abfpos sf r s) (abfk r s) (afield src (abfsrc r s) (abfk r s))
  else afield src (abfsrc r s) (abfk r s) * pow2 (abfpos sf r s) +
    (if opc = 0 /\ afield src s 1 = 1 then DIFF (alim sf) (pow2 (abfpos sf r s + abfk r s)) else 0);

define aextr sf hi lo a = MOD (hi * pow2 (DIFF (abits sf) a)) (alim sf) + DIV lo (pow2 a);

define asx k v = if v < pow2 (DIFF k 1) then v else v + DIFF WORD (pow2 k);

define aext opt v =
  if opt < 4 then MOD v (pow2 (8 * pow2 opt))
  else asx (8 * pow2 (DIFF opt 4)) (MOD v (pow2 (8 * pow2 (DIFF opt 4))));

define aholds cnd z c nf vf =
  if cnd = 0 then z else if cnd = 1 then ~z else if cnd = 2 then c else if cnd = 3 then ~c
  else if cnd = 4 then nf else if cnd = 5 then ~nf else if cnd = 6 then vf else if cnd = 7 then ~vf
  else if cnd = 8 then c /\ ~z else if cnd = 9 then ~(c /\ ~z)
  else if cnd = 10 then (nf <=> vf) else if cnd = 11 then ~(nf <=> vf)
  else if cnd = 12 then ~z /\ (nf <=> vf) else if cnd = 13 then ~(~z /\ (nf <=> vf)) else T;

define acs sf op o2 y =
  if op = 0 then (if o2 = 0 then y else y + 1) else if o2 = 0 then anot sf y else DIFF (alim sf) y;

theorem arev_exists: ?g. (!(b:num) (x:num) (a:num). g 0 b x a = a) /\
  (!k b x a. g (SUC k) b x a = g k b (DIV x b) (a * b + MOD x b))
proof
  use num_rec "\(b:num) (x:num) (a:num). a" "\(g:num -> num -> num -> num) (k:num) b x a. g b (DIV x b) (a * b + MOD x b)"
  exists "g"; split >> intro >> simp
qed

specify arev_def arev arev_exists;

theorem alen_exists: ?g. (!(x:num). g 0 x = 0) /\
  (!k x. g (SUC k) x = if x = 0 then 0 else 1 + g k (DIV x 2))
proof
  use num_rec "\(x:num). 0" "\(g:num -> num) (k:num) x. if x = 0 then 0 else 1 + g (DIV x 2)"
  exists "g"; split >> intro >> simp
qed

specify alen_def alen alen_exists;

define aclz sf x = DIFF (abits sf) (alen (abits sf) x);

define aone sf opc x =
  if opc = 0 then arev (abits sf) 2 x 0
  else if opc = 1 then arev (DIV (abits sf) 16) 65536 (arev (DIV (abits sf) 8) 256 x 0) 0
  else if opc = 2 /\ sf = 1 then arev 2 4294967296 (arev 8 256 x 0) 0
  else if opc = 2 \/ opc = 3 then arev (DIV (abits sf) 8) 256 x 0
  else if opc = 4 then aclz sf x
  else DIFF (aclz sf (if aneg sf x then anot sf x else x)) 1;

define amag sf x = if aneg sf x then DIFF (alim sf) x else x;

define asgn sf x y = ~(aneg sf x = aneg sf y);

define asdiv sf x y =
  if y = 0 then 0 else if asgn sf x y then DIFF (alim sf) (DIV (amag sf x) (amag sf y))
  else DIV (amag sf x) (amag sf y);

define atwo sf opc x y =
  if opc = 2 then WDIV x y else if opc = 3 then asdiv sf x y else ashift sf (DIFF opc 8) x (MOD y (abits sf));

define adp3 sf op o0 a x y =
  if op = 0 then (if o0 = 0 then a + x * y else a + DIFF (alim sf) (MOD (x * y) (alim sf)))
  else if op = 1 then
    a + (if asgn 0 (MOD x 4294967296) (MOD y 4294967296) = (o0 = 0)
         then DIFF WORD (amag 0 (MOD x 4294967296) * amag 0 (MOD y 4294967296))
         else amag 0 (MOD x 4294967296) * amag 0 (MOD y 4294967296))
  else if op = 5 then
    a + (if o0 = 0 then MOD x 4294967296 * MOD y 4294967296 else DIFF WORD (MOD x 4294967296 * MOD y 4294967296))
  else if op = 2 then
    (if asgn 1 x y then DIFF WORD (DIV (amag 1 x * amag 1 y + DIFF WORD 1) WORD) else DIV (amag 1 x * amag 1 y) WORD)
  else DIV (x * y) WORD;

define aok (R:num -> bool) (r:num -> num) n a k =
  (~(n = 31) \/ MOD (r 31) 16 = 0) /\ a + k <= WORD /\ (!j. j < k ==> R (a + j));

define aldv kd k v = if kd = 2 then asx (8 * k) v else if kd = 3 then MOD (asx (8 * k) v) 4294967296 else v;

define aaddr (r:num -> num) n am off = if am = 2 then r n else WADD (r n) off;

define awb (r:num -> num) n am off = if am = 0 then r else UPDATE r n (WADD (r n) off);

define amem k kd t n a (r:num -> num) (s:num -> num) R W z c p (h:num -> num) nf vf =
  if kd = 0 then
    (if aok W r n a k then Mach s z c (WADD p 4) (store k h a (aget 1 r t)) nf vf else Mach r z c p h nf vf)
  else if aok R r n a k then Mach (aput 1 s t (aldv kd k (load k h a))) z c (WADD p 4) h nf vf
  else Mach r z c p h nf vf;

define apair k kd l t u n a (r:num -> num) (s:num -> num) R W z c p (h:num -> num) nf vf =
  if l = 0 then
    (if aok W r n a (2 * k)
     then Mach s z c (WADD p 4) (store k (store k h a (aget 1 r t)) (a + k) (aget 1 r u)) nf vf
     else Mach r z c p h nf vf)
  else if aok R r n a (2 * k)
  then Mach (aput 1 (aput 1 s t (aldv kd k (load k h a))) u (aldv kd k (load k h (a + k)))) z c (WADD p 4) h nf vf
  else Mach r z c p h nf vf;

primrec ago:
  (!sf opc d hw v R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Movw sf opc d hw v) R W r z c p h nf vf =
    Mach (aput sf r d (if opc = 0 then anot sf (v * pow2 (16 * hw)) else if opc = 2 then v * pow2 (16 * hw)
      else ains (aget sf r d) (16 * hw) 16 v)) z c (WADD p 4) h nf vf) /\
  (!sf op s d n v R W (r:num -> num) z c p (h:num -> num) nf vf. ago (AddI sf op s d n v) R W r z c p h nf vf =
    aadd sf op s T d (agetsp sf r n) v (op = 1) r z c p h nf vf) /\
  (!sf opc d n nb ir is R W (r:num -> num) z c p (h:num -> num) nf vf. ago (LogI sf opc d n nb ir is) R W r z c p h nf vf =
    alogic sf opc T d (aget sf r n) (amask sf nb ir is) r z c p h nf vf) /\
  (!sf opc d n ir is R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Bfm sf opc d n ir is) R W r z c p h nf vf =
    Mach (aput sf r d (abfm sf opc ir is (aget sf r d) (aget sf r n))) z c (WADD p 4) h nf vf) /\
  (!sf d n m a R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Extr sf d n m a) R W r z c p h nf vf =
    Mach (aput sf r d (aextr sf (aget sf r n) (aget sf r m) a)) z c (WADD p 4) h nf vf) /\
  (!op d off R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Pcrel op d off) R W r z c p h nf vf =
    Mach (aput 1 r d (if op = 0 then WADD p off else WADD (DIFF p (MOD p 4096)) off)) z c (WADD p 4) h nf vf) /\
  (!sf opc ng t d n m a R W (r:num -> num) z c p (h:num -> num) nf vf. ago (LogR sf opc ng t d n m a) R W r z c p h nf vf =
    alogic sf opc F d (aget sf r n)
      (if ng = 0 then ashift sf t (aget sf r m) a else anot sf (ashift sf t (aget sf r m) a)) r z c p h nf vf) /\
  (!sf op s t d n m a R W (r:num -> num) z c p (h:num -> num) nf vf. ago (AddR sf op s t d n m a) R W r z c p h nf vf =
    aadd sf op s F d (aget sf r n) (ashift sf t (aget sf r m) a) (op = 1) r z c p h nf vf) /\
  (!sf op s d n m opt a R W (r:num -> num) z c p (h:num -> num) nf vf. ago (AddX sf op s d n m opt a) R W r z c p h nf vf =
    aadd sf op s T d (agetsp sf r n) (MOD (aext opt (aget 1 r m) * pow2 a) (alim sf)) (op = 1) r z c p h nf vf) /\
  (!sf op s d n m R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Adc sf op s d n m) R W r z c p h nf vf =
    aadd sf op s F d (aget sf r n) (aget sf r m) c r z c p h nf vf) /\
  (!sf op im n v cnd f R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Ccmp sf op im n v cnd f) R W r z c p h nf vf =
    if aholds cnd z c nf vf
    then Mach r (MOD (asum sf op (aget sf r n) (if im = 1 then v else aget sf r v) (op = 1)) (alim sf) = 0)
      (alim sf <= asum sf op (aget sf r n) (if im = 1 then v else aget sf r v) (op = 1)) (WADD p 4) h
      (aneg sf (MOD (asum sf op (aget sf r n) (if im = 1 then v else aget sf r v) (op = 1)) (alim sf)))
      (aov sf op (aget sf r n) (if im = 1 then v else aget sf r v) (op = 1))
    else Mach r (afield f 2 1 = 1) (afield f 1 1 = 1) (WADD p 4) h (afield f 3 1 = 1) (afield f 0 1 = 1)) /\
  (!sf op o2 d n m cnd R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Csel sf op o2 d n m cnd) R W r z c p h nf vf =
    Mach (aput sf r d (if aholds cnd z c nf vf then aget sf r n else acs sf op o2 (aget sf r m))) z c (WADD p 4) h nf vf) /\
  (!sf opc d n R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Dp1 sf opc d n) R W r z c p h nf vf =
    Mach (aput sf r d (aone sf opc (aget sf r n))) z c (WADD p 4) h nf vf) /\
  (!sf opc d n m R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Dp2 sf opc d n m) R W r z c p h nf vf =
    Mach (aput sf r d (atwo sf opc (aget sf r n) (aget sf r m))) z c (WADD p 4) h nf vf) /\
  (!sf op o0 d n m a R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Dp3 sf op o0 d n m a) R W r z c p h nf vf =
    Mach (aput sf r d (adp3 sf op o0 (aget sf r a) (aget sf r n) (aget sf r m))) z c (WADD p 4) h nf vf) /\
  (!cnd off R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Bcond cnd off) R W r z c p h nf vf =
    Mach r z c (if aholds cnd z c nf vf then WADD p off else WADD p 4) h nf vf) /\
  (!off R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Bl off) R W r z c p h nf vf =
    Mach (UPDATE r 30 (WADD p 4)) z c (WADD p off) h nf vf) /\
  (!op n R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Breg op n) R W r z c p h nf vf =
    Mach (if op = 1 then UPDATE r 30 (WADD p 4) else r) z c (aget 1 r n) h nf vf) /\
  (!sf op t off R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Cbr sf op t off) R W r z c p h nf vf =
    Mach r z c (if (aget sf r t = 0) = (op = 0) then WADD p off else WADD p 4) h nf vf) /\
  (!op t b off R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Tbr op t b off) R W r z c p h nf vf =
    Mach r z c (if (afield (aget 1 r t) b 1 = 0) = (op = 0) then WADD p off else WADD p 4) h nf vf) /\
  (!sz kd t n am off R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Ldst sz kd t n am off) R W r z c p h nf vf =
    amem (pow2 sz) kd t n (aaddr r n am off) r (awb r n am off) R W z c p h nf vf) /\
  (!sz kd t n m opt sh R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Ldsr sz kd t n m opt sh) R W r z c p h nf vf =
    amem (pow2 sz) kd t n (WADD (r n) (MOD (aext opt (aget 1 r m) * pow2 (sh * sz)) WORD)) r r R W z c p h nf vf) /\
  (!sz kd t off R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Ldlit sz kd t off) R W r z c p h nf vf =
    amem (pow2 sz) kd t 0 (WADD p off) r r R W z c p h nf vf) /\
  (!opc l t u n am off R W (r:num -> num) z c p (h:num -> num) nf vf. ago (Ldp opc l t u n am off) R W r z c p h nf vf =
    apair (if opc = 2 then 8 else 4) (if opc = 1 then 2 else 1) l t u n (aaddr r n am off) r (awb r n am off) R W z c p h nf vf);

primrec go:
  (!d n R W (r:num -> num) z c p (h:num -> num) nf vf. go (Movz d n) R W r z c p h nf vf = 
    Mach (UPDATE r d n) z c (WADD p 4) h nf vf) /\
  (!d n R W (r:num -> num) z c p (h:num -> num) nf vf. go (Mov d n) R W r z c p h nf vf = 
    Mach (UPDATE r d (r n)) z c (WADD p 4) h nf vf) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Add d n m) R W r z c p h nf vf = 
    Mach (UPDATE r d (WADD (r n) (r m))) z c (WADD p 4) h nf vf) /\
  (!d n R W (r:num -> num) z c p (h:num -> num) nf vf. go (Lsr8 d n) R W r z c p h nf vf = 
    Mach (UPDATE r d (DIV (r n) 256)) z c (WADD p 4) h nf vf) /\
  (!n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Cmp n m) R W r z c p h nf vf = 
    Mach r (r n = r m) (r m <= r n) (WADD p 4) h (aneg 1 (MOD (asum 1 1 (r n) (r m) T) (alim 1))) (aov 1 1 (r n) (r m) T)) /\
  (!d R W (r:num -> num) z c p (h:num -> num) nf vf. go (CsetEq d) R W r z c p h nf vf = 
    Mach (UPDATE r d (if z then 1 else 0)) z c (WADD p 4) h nf vf) /\
  (!d R W (r:num -> num) z c p (h:num -> num) nf vf. go (CsetLo d) R W r z c p h nf vf = 
    Mach (UPDATE r d (if c then 0 else 1)) z c (WADD p 4) h nf vf) /\
  (!t n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Ldrb t n m) R W r z c p h nf vf = 
    if R (WADD (r n) (r m)) then Mach (UPDATE r t (h (WADD (r n) (r m)))) z c (WADD p 4) h nf vf
    else Mach r z c p h nf vf) /\
  (!t n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Strb t n m) R W r z c p h nf vf = 
    if W (WADD (r n) (r m))
    then Mach r z c (WADD p 4) (UPDATE h (WADD (r n) (r m)) (MOD (r t) 256)) nf vf
    else Mach r z c p h nf vf) /\
  (!n off R W (r:num -> num) z c p (h:num -> num) nf vf. go (Cbz n off) R W r z c p h nf vf = 
    Mach r z c (if r n = 0 then WADD p off else WADD p 4) h nf vf) /\
  (!off R W (r:num -> num) z c p (h:num -> num) nf vf. go (Branch off) R W r z c p h nf vf = Mach r z c (WADD p off) h nf vf) /\
  (!R W (r:num -> num) z c p (h:num -> num) nf vf. go Ret R W r z c p h nf vf = Mach r z c (r 30) h nf vf) /\
  (!R W (r:num -> num) z c p (h:num -> num) nf vf. go Undefined R W r z c p h nf vf = Mach r z c p h nf vf) /\
  (!d n i R W r z c p h nf vf. go (Addi d n i) R W r z c p h nf vf =
    Mach (UPDATE r d (WADD (r n) i)) z c (WADD p 4) h nf vf) /\
  (!d n i R W r z c p h nf vf. go (Subi d n i) R W r z c p h nf vf =
    Mach (UPDATE r d (WSUB (r n) i)) z c (WADD p 4) h nf vf) /\
  (!off R W r z c p h nf vf. go (Bne off) R W r z c p h nf vf =
    Mach r z c (if z then WADD p 4 else WADD p off) h nf vf) /\
  (!off R W r z c p h nf vf. go (Blo off) R W r z c p h nf vf =
    Mach r z c (if c then WADD p 4 else WADD p off) h nf vf) /\
  (!v R W r z c p h nf vf. go (Vector v) R W r z c p h nf vf = vgo v R r z c p h nf vf) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Mul d n m) R W r z c p h nf vf =
    Mach (UPDATE r d (WMUL (r n) (r m))) z c (WADD p 4) h nf vf) /\
  (!i R W (r:num -> num) z c p (h:num -> num) nf vf. go (Subsp i) R W r z c p h nf vf =
    Mach (UPDATE r 31 (WSUB (r 31) i)) z c (WADD p 4) h nf vf) /\
  (!i R W (r:num -> num) z c p (h:num -> num) nf vf. go (Addsp i) R W r z c p h nf vf =
    Mach (UPDATE r 31 (WADD (r 31) i)) z c (WADD p 4) h nf vf) /\
  (!t i R W (r:num -> num) z c p (h:num -> num) nf vf. go (Strx t i) R W r z c p h nf vf =
    if MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ (!j. j < 8 ==> W (r 31 + i + j))
    then Mach r z c (WADD p 4) (store 8 h (r 31 + i) (r t)) nf vf
    else Mach r z c p h nf vf) /\
  (!t i R W (r:num -> num) z c p (h:num -> num) nf vf. go (Ldrx t i) R W r z c p h nf vf =
    if MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ (!j. j < 8 ==> R (r 31 + i + j))
    then Mach (UPDATE r t (load 8 h (r 31 + i))) z c (WADD p 4) h nf vf
    else Mach r z c p h nf vf) /\
  (!d off R W (r:num -> num) z c p (h:num -> num) nf vf. go (Adr d off) R W r z c p h nf vf =
    Mach (UPDATE r d (WADD p off)) z c (WADD p 4) h nf vf) /\
  (!n R W (r:num -> num) z c p (h:num -> num) nf vf. go (Blr n) R W r z c p h nf vf =
    Mach (UPDATE r 30 (WADD p 4)) z c (r n) h nf vf) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Sub d n m) R W r z c p h nf vf =
    Mach (UPDATE r d (WSUB (r n) (r m))) z c (WADD p 4) h nf vf) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Udiv d n m) R W r z c p h nf vf =
    Mach (UPDATE r d (WDIV (r n) (r m))) z c (WADD p 4) h nf vf) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Andx d n m) R W r z c p h nf vf =
    Mach (UPDATE r d (BAND (r n) (r m))) z c (WADD p 4) h nf vf) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Orr d n m) R W r z c p h nf vf =
    Mach (UPDATE r d (BOR (r n) (r m))) z c (WADD p 4) h nf vf) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Eor d n m) R W r z c p h nf vf =
    Mach (UPDATE r d (BXOR (r n) (r m))) z c (WADD p 4) h nf vf) /\
  (!d i R W (r:num -> num) z c p (h:num -> num) nf vf. go (Spadd d i) R W r z c p h nf vf =
    Mach (UPDATE r d (WADD (r 31) i)) z c (WADD p 4) h nf vf) /\
  (!t n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Ldrq t n m) R W r z c p h nf vf =
    if r n + 8 * r m + 8 < WORD /\ (!j. j < 8 ==> R (r n + 8 * r m + j))
    then Mach (UPDATE r t (load 8 h (r n + 8 * r m))) z c (WADD p 4) h nf vf
    else Mach r z c p h nf vf) /\
  (!t n m R W (r:num -> num) z c p (h:num -> num) nf vf. go (Strq t n m) R W r z c p h nf vf =
    if r n + 8 * r m + 8 < WORD /\ (!j. j < 8 ==> W (r n + 8 * r m + j))
    then Mach r z c (WADD p 4) (store 8 h (r n + 8 * r m) (r t)) nf vf
    else Mach r z c p h nf vf) /\
  (!off R W r z c p h nf vf. go (Bhs off) R W r z c p h nf vf =
    Mach r z c (if c then WADD p off else WADD p 4) h nf vf) /\
  (!x R W (r:num -> num) z c p (h:num -> num) nf vf. go (Ext x) R W r z c p h nf vf = ago x R W r z c p h nf vf);

primrec step:
  (!r z c p h (f:num -> instr) R W nf vf. step (Mach r z c p h nf vf) f R W = go (f p) R W r z c p h nf vf);

inductive reaches:
  (!(f:num -> instr) (R:num -> bool) (W:num -> bool) (s:mach). reaches f R W s s) /\
  (!f R W s t. reaches f R W (step s f R W) t ==> reaches f R W s t);

theorem reaches_trans: !f R W s t. reaches f R W s t ==> !u. reaches f R W t u ==> reaches f R W s u
proof
  apply reaches_induct
  { intro; assumption }
  { intro; apply reaches_rule2; apply h1; assumption }
qed

theorem wmul_small: !a b q. a * b = q ==> q < WORD ==> WMUL a b = q
proof
  intro; unfold [WMUL_def]; apply arith_mod "a * b" "WORD" "0" "q" { simp [mult_def] } { assumption }
qed

theorem wadd_small: !a b q. a + b = q ==> q < WORD ==> WADD a b = q
proof
  intro; unfold [WADD_def]; apply arith_mod "a + b" "WORD" "0" "q" { arith } { assumption }
qed

theorem wadd_off: !q n k c m. n + k = c ==> c <= m ==> q + m < WORD ==> WADD (q + n) k = q + c
proof intro; apply wadd_small >> arith qed

datatype code = Nil | Cons instr code;

primrec app:
  (!d. app Nil d = d) /\
  (!i c d. app (Cons i c) d = Cons i (app c d));

primrec size:
  size Nil = 0 /\
  (!i c. size (Cons i c) = 4 + size c);

primrec installed:
  (!(f:num -> instr) p. installed Nil f p <=> T) /\
  (!i c f p. installed (Cons i c) f p <=> f p = i /\ installed c f (p + 4));

theorem size_app [simp]: !c d. size (app c d) = size c + size d
proof
  intro; gen "c"; apply code_induct
  { simp }
  { intro; simp [add_assoc] }
qed

theorem installed_app [simp]: !c d f p.
  installed (app c d) f p <=> installed c f p /\ installed d f (p + size c)
proof
  intro; gen "p"; gen "c"; apply code_induct
  { simp }
  { intro; simp [add_assoc]; split { intro; simp } { intro; simp } }
qed

theorem wdiv_pos: !a b. 0 < b ==> WDIV a b = DIV a b
proof
  intro; unfold [WDIV_def]
  have nz "~(b = 0)" { arith }
  simp [nz]
qed

theorem div_mul_le: !a b. 0 < b ==> DIV a b * b <= a
proof
  intro; note d div_mod "a" "b"
  have e "a = b * DIV a b + MOD a b /\ MOD a b < b" { apply d; assumption }
  have c "b * DIV a b = DIV a b * b" { apply arith_mult_comm }
  arith
qed

theorem div_le: !a b. 0 < b ==> DIV a b <= a
proof
  intro; have o "1 <= b" { arith }
  note m arith_le_mul "DIV a b" "1" "b"
  have t "DIV a b * 1 <= DIV a b * b" { apply m; assumption }
  have u "DIV a b * b <= a" { apply div_mul_le; assumption }
  arith
qed

theorem band_word: !a b. BAND a b < WORD
proof intro; note t band_facts "a" "b"; unfold [WORD_def]; cases t; assumption qed

theorem bor_word: !a b. BOR a b < WORD
proof intro; note t bor_facts "a" "b"; unfold [WORD_def]; cases t; assumption qed

theorem bxor_word: !a b. BXOR a b < WORD
proof intro; note t bxor_facts "a" "b"; unfold [WORD_def]; cases t; assumption qed

theorem wdiv_less: !a b. a < WORD ==> WDIV a b < WORD
proof
  intro; unfold [WDIV_def]
  cases "0 < b"
  { have pos "0 < b" { assumption }; have nz "~(b = 0)" { intro; have z "b = 0" { assumption }; simp_at pos [z] }
    have le "DIV a b <= a" { apply div_le; assumption }
    simp [nz]; arith }
  { have z "b = 0" { arith }; simp [z]; arith [WORD_def] }
qed

primrec acomp:
  (!n k. acomp (Lit n) k = Cons (Movz k n) Nil) /\
  (!x k. acomp (Var x) k = Cons (Mov k x) Nil) /\
  (!x k. acomp (Len x) k = Cons (Mov k (x + 1)) Nil) /\
  (!a b k. acomp (Plus a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Add k k (k + 1)) Nil))) /\
  (!a k. acomp (Shr8 a) k = app (acomp a k) (Cons (Lsr8 k k) Nil)) /\
  (!x a k. acomp (Read x a) k = app (acomp a k) (Cons (Ldrb k x k) Nil)) /\
  (!a b k. acomp (Times a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Mul k k (k + 1)) Nil))) /\
  (!a b k. acomp (Minus a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Sub k k (k + 1)) Nil))) /\
  (!a b k. acomp (Quot a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Udiv k k (k + 1)) Nil))) /\
  (!a b k. acomp (Rem a b) k =
    app (acomp a k) (app (acomp b (k + 1))
      (Cons (Udiv (k + 2) k (k + 1)) (Cons (Mul (k + 2) (k + 2) (k + 1)) (Cons (Sub k k (k + 2)) Nil))))) /\
  (!a b k. acomp (Band a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Andx k k (k + 1)) Nil))) /\
  (!a b k. acomp (Bor a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Orr k k (k + 1)) Nil))) /\
  (!a b k. acomp (Bxor a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Eor k k (k + 1)) Nil))) /\
  (!x a k. acomp (Readq x a) k = app (acomp a k) (Cons (Ldrq k x k) Nil));

define same k (r:num -> num) s = !y. y < k \/ 16 <= y ==> r y = s y;

define scalar (S:num -> bool) v = v < 10 /\ ~S v /\ (!x. S x ==> ~(v = x + 1));

define agree S (r:num -> num) (s:num -> num) (l:num -> num) (g:num -> num) =
  (!x. S x ==> x + 1 < 10 /\ ~S (x + 1)) /\
  (!v. scalar S v ==> r v = s v) /\
  (!x. S x ==> r x = g x /\ r (x + 1) = l x);

primrec bcomp:
  (!a b k. bcomp (Less a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Cmp k (k + 1)) (Cons (CsetLo k) Nil)))) /\
  (!a b k. bcomp (Equal a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Cmp k (k + 1)) (Cons (CsetEq k) Nil)))) /\
  (!b k. bcomp (Not b) k =
    app (bcomp b k) (Cons (Movz (k + 1) 0) (Cons (Cmp k (k + 1)) (Cons (CsetEq k) Nil)))) /\
  (!a b k. bcomp (And a b) k =
    app (bcomp a k) (app (bcomp b (k + 1))
      (Cons (Add k k (k + 1)) (Cons (Movz (k + 1) 2) (Cons (Cmp k (k + 1)) (Cons (CsetEq k) Nil))))));

theorem succ_ne [simp]: !k. ~(k = k + 1) /\ ~(k + 1 = k)
proof intro; split >> intro >> arith qed

define BACK n = @d. d + n = WORD;

theorem back_spec: !n. n <= WORD ==> BACK n + n = WORD
proof
  intro; unfold_at h1 [le_def]
  unfold [BACK_def]
  have w "k + n = WORD" { arith }
  use select_ax "\d. d + n = WORD" "k"
  assumption
qed

theorem wadd_back: !a n p. a = p + n ==> n <= WORD ==> p < WORD ==> WADD a (BACK n) = p
proof
  intro; use back_spec "n"
  unfold [WADD_def]; apply arith_mod "a + BACK n" "WORD" "1" "p" { arith } { assumption }
qed

primrec ccomp:
  ccomp Skip = Nil /\
  (!x a. ccomp (Assign x a) = app (acomp a 10) (Cons (Mov x 10) Nil)) /\
  (!x i a. ccomp (Write x i a) = app (acomp i 10) (app (acomp a 11) (Cons (Strb 11 x 10) Nil))) /\
  (!c d. ccomp (Seq c d) = app (ccomp c) (ccomp d)) /\
  (!b c d. ccomp (If b c d) =
    app (bcomp b 10) (Cons (Cbz 10 (8 + size (ccomp c)))
      (app (ccomp c) (Cons (Branch (4 + size (ccomp d))) (ccomp d))))) /\
  (!b inv m c. ccomp (While b inv m c) =
    app (bcomp b 10) (Cons (Cbz 10 (8 + size (ccomp c)))
      (app (ccomp c) (Cons (Branch (BACK (size (bcomp b 10) + 4 + size (ccomp c)))) Nil)))) /\
  (!y x e n c. ccomp (BorrowMut y x e n c) =
    app (acomp e 10) (app (acomp n 11) (Cons (Add y x 10) (Cons (Mov (y + 1) 11) (ccomp c))))) /\
  (!y x e n c. ccomp (BorrowShared y x e n c) =
    app (acomp e 10) (app (acomp n 11) (Cons (Add y x 10) (Cons (Mov (y + 1) 11) (ccomp c))))) /\
  (!P. ccomp (Assert P) = Nil) /\
  (!x i a. ccomp (Writeq x i a) = app (acomp i 10) (app (acomp a 11) (Cons (Strq 11 x 10) Nil)));

define saved (m:num -> num) (r:num -> num) = !y. 16 <= y ==> m y = r y;

define abi (k:num -> num) r = !y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = r y;

define lens (r:num -> num) = \x. r (x + 1);

define layout (S:num -> bool) = !x. S x ==> x + 1 < 10 /\ ~S (x + 1);
