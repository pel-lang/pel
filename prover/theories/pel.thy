define MIN a b = if a <= b then a else b;

define fbits n = (@k. n < pow2 k /\ (k = 0 \/ pow2 (DIFF k 1) <= n));

define fsign b = DIV b 9223372036854775808;

define fexp b = MOD (DIV b 4503599627370496) 2048;

define ffrac b = MOD b 4503599627370496;

define fmag b = MOD b 9223372036854775808;

define fman b = if fexp b = 0 then ffrac b else ffrac b + 4503599627370496;

define fpos b = if fexp b = 0 then 0 else DIFF (fexp b) 1;

define fnan b = (fexp b = 2047 /\ ~(ffrac b = 0));

define fsnan b = (fnan b /\ MOD (DIV b 2251799813685248) 2 = 0);

define fquiet b = if MOD (DIV b 2251799813685248) 2 = 1 then b else b + 2251799813685248;

define fnans a b = if fsnan a then fquiet a else if fsnan b then fquiet b else if fnan a then a else b;

define frne n k =
  if 120 < k then 0
  else if pow2 k < 2 * MOD n (pow2 k) \/ (2 * MOD n (pow2 k) = pow2 k /\ MOD (DIV n (pow2 k)) 2 = 1)
  then DIV n (pow2 k) + 1 else DIV n (pow2 k);

define fpex n p g = if g + 53 <= p + fbits n then DIFF (p + fbits n) (g + 53) else 0;

define fpq n p g e = if g + e <= p then n * pow2 (DIFF p (g + e)) else frne n (DIFF (g + e) p);

define fpk n p g = if n = 0 then 0 else MIN (fpex n p g * 4503599627370496 + fpq n p g (fpex n p g)) 9218868437227405312;

define fbig a b = if fmag b <= fmag a then a else b;

define fsmall a b = if fmag b <= fmag a then b else a;

define fhi a b = fman (fbig a b) * 1152921504606846976;

define flo a b =
  if DIFF (fpos (fbig a b)) (fpos (fsmall a b)) <= 60 then fman (fsmall a b) * pow2 (DIFF 60 (DIFF (fpos (fbig a b)) (fpos (fsmall a b))))
  else if fman (fsmall a b) = 0 then 0 else 1;

define fadd a b =
  if fnan a \/ fnan b then fnans a b
  else if fexp a = 2047 then (if fexp b = 2047 /\ ~(fsign a = fsign b) then 9221120237041090560 else a)
  else if fexp b = 2047 then b
  else if fsign a = fsign b then fsign a * 9223372036854775808 + fpk (fhi a b + flo a b) (fpos (fbig a b)) 60
  else if fhi a b = flo a b then 0
  else fsign (fbig a b) * 9223372036854775808 + fpk (DIFF (fhi a b) (flo a b)) (fpos (fbig a b)) 60;

define fmul a b =
  if fnan a \/ fnan b then fnans a b
  else if fexp a = 2047 \/ fexp b = 2047
  then (if fmag a = 0 \/ fmag b = 0 then 9221120237041090560 else MOD (fsign a + fsign b) 2 * 9223372036854775808 + 9218868437227405312)
  else MOD (fsign a + fsign b) 2 * 9223372036854775808 + fpk (fman a * fman b) (fpos a + fpos b) 1074;

datatype aexp =
    Lit num
  | Var num
  | Len num
  | Plus aexp aexp
  | Shr8 aexp
  | Read num aexp
  | Times aexp aexp
  | Minus aexp aexp
  | Quot aexp aexp
  | Rem aexp aexp
  | Band aexp aexp
  | Bor aexp aexp
  | Bxor aexp aexp
  | Readq num aexp
  | Fplus aexp aexp
  | Ftimes aexp aexp;

datatype bexp = Less aexp aexp | Equal aexp aexp | Not bexp | And bexp bexp;

datatype com =
    Skip
  | Assign num aexp
  | Write num aexp aexp
  | Seq com com
  | If bexp com com
  | While bexp ((num -> num) -> (num -> num) -> (num -> num -> num) -> bool) ((num -> num) -> (num -> num) -> (num -> num -> num) -> num) com
  | BorrowMut num num aexp aexp com
  | BorrowShared num num aexp aexp com
  | Assert ((num -> num) -> (num -> num) -> (num -> num -> num) -> bool)
  | Writeq num aexp aexp;

define UPDATE (s:num -> 'a) x v = \y. if y = x then v else s y;

define splice (f:num -> num) e n g = \i. if e <= i /\ i < e + n then g (DIFF i e) else f i;

define slice (f:num -> num) e = \i. f (e + i);

primrec aval:
  (!n (s:num -> num) (l:num -> num) (a:num -> num -> num). aval (Lit n) s l a = n) /\
  (!x s l a. aval (Var x) s l a = s x) /\
  (!x s l a. aval (Len x) s l a = l x) /\
  (!d e s l a. aval (Plus d e) s l a = aval d s l a + aval e s l a) /\
  (!e s l a. aval (Shr8 e) s l a = DIV (aval e s l a) 256) /\
  (!x e s l a. aval (Read x e) s l a = a x (aval e s l a)) /\
  (!d e s l a. aval (Times d e) s l a = aval d s l a * aval e s l a) /\
  (!d e s l a. aval (Minus d e) s l a = DIFF (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Quot d e) s l a = DIV (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Rem d e) s l a = MOD (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Band d e) s l a = BAND (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Bor d e) s l a = BOR (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Bxor d e) s l a = BXOR (aval d s l a) (aval e s l a)) /\
  (!x e s l a. aval (Readq x e) s l a = a x (aval e s l a)) /\
  (!d e s l a. aval (Fplus d e) s l a = fadd (aval d s l a) (aval e s l a)) /\
  (!d e s l a. aval (Ftimes d e) s l a = fmul (aval d s l a) (aval e s l a));

primrec bval:
  (!d e s l a. bval (Less d e) s l a <=> aval d s l a < aval e s l a) /\
  (!d e s l a. bval (Equal d e) s l a <=> aval d s l a = aval e s l a) /\
  (!b s l a. bval (Not b) s l a <=> ~bval b s l a) /\
  (!b d s l a. bval (And b d) s l a <=> bval b s l a /\ bval d s l a);

define WORD = 18446744073709551616;

primrec asafe:
  (!n (s:num -> num) (l:num -> num) (a:num -> num -> num). asafe (Lit n) s l a <=> n < WORD) /\
  (!x s l a. asafe (Var x) s l a <=> T) /\
  (!x s l a. asafe (Len x) s l a <=> T) /\
  (!d e s l a. asafe (Plus d e) s l a <=>
    asafe d s l a /\ asafe e s l a /\ aval d s l a + aval e s l a < WORD) /\
  (!e s l a. asafe (Shr8 e) s l a <=> asafe e s l a) /\
  (!x e s l a. asafe (Read x e) s l a <=> asafe e s l a /\ aval e s l a < l x) /\
  (!d e s l a. asafe (Times d e) s l a <=>
    asafe d s l a /\ asafe e s l a /\ aval d s l a * aval e s l a < WORD) /\
  (!d e s l a. asafe (Minus d e) s l a <=>
    asafe d s l a /\ asafe e s l a /\ aval e s l a <= aval d s l a /\ aval d s l a < WORD) /\
  (!d e s l a. asafe (Quot d e) s l a <=>
    asafe d s l a /\ asafe e s l a /\ 0 < aval e s l a /\ aval d s l a < WORD /\ aval e s l a < WORD) /\
  (!d e s l a. asafe (Rem d e) s l a <=>
    asafe d s l a /\ asafe e s l a /\ 0 < aval e s l a /\ aval d s l a < WORD /\ aval e s l a < WORD) /\
  (!d e s l a. asafe (Band d e) s l a <=> asafe d s l a /\ asafe e s l a) /\
  (!d e s l a. asafe (Bor d e) s l a <=> asafe d s l a /\ asafe e s l a) /\
  (!d e s l a. asafe (Bxor d e) s l a <=> asafe d s l a /\ asafe e s l a) /\
  (!x e s l a. asafe (Readq x e) s l a <=> asafe e s l a /\ aval e s l a < l x) /\
  (!d e s l a. asafe (Fplus d e) s l a <=> asafe d s l a /\ asafe e s l a) /\
  (!d e s l a. asafe (Ftimes d e) s l a <=> asafe d s l a /\ asafe e s l a);

primrec bsafe:
  (!d e s l a. bsafe (Less d e) s l a <=> asafe d s l a /\ asafe e s l a) /\
  (!d e s l a. bsafe (Equal d e) s l a <=> asafe d s l a /\ asafe e s l a) /\
  (!b s l a. bsafe (Not b) s l a <=> bsafe b s l a) /\
  (!b d s l a. bsafe (And b d) s l a <=> bsafe b s l a /\ bsafe d s l a);

define fits e n x s l a =
  asafe e s l a /\ asafe n s l a /\ aval e s l a + aval n s l a <= l x;

primrec wp:
  (!Q s l a. wp Skip Q s l a <=> Q s l a) /\
  (!x e Q s l a. wp (Assign x e) Q s l a <=>
    asafe e s l a /\ Q (UPDATE s x (aval e s l a)) l a) /\
  (!x i e Q s l a. wp (Write x i e) Q s l a <=>
    asafe i s l a /\ asafe e s l a /\ aval i s l a < l x /\
    Q s l (UPDATE a x (UPDATE (a x) (aval i s l a) (MOD (aval e s l a) 256)))) /\
  (!c d Q s l a. wp (Seq c d) Q s l a <=> wp c (wp d Q) s l a) /\
  (!b c d Q s l a. wp (If b c d) Q s l a <=>
    bsafe b s l a /\ (if bval b s l a then wp c Q s l a else wp d Q s l a)) /\
  (!b inv m c Q s l a. wp (While b inv m c) Q s l a <=> inv s l a) /\
  (!y x e n c Q s l a. wp (BorrowMut y x e n c) Q s l a <=>
    fits e n x s l a /\
    wp c (\s1 l1 a1. Q s1 l1
        (UPDATE a1 x (splice (a x) (aval e s l a) (aval n s l a) (a1 y))))
      s (UPDATE l y (aval n s l a)) (UPDATE a y (slice (a x) (aval e s l a)))) /\
  (!y x e n c Q s l a. wp (BorrowShared y x e n c) Q s l a <=>
    fits e n x s l a /\
    wp c Q s (UPDATE l y (aval n s l a)) (UPDATE a y (slice (a x) (aval e s l a)))) /\
  (!P Q s l a. wp (Assert P) Q s l a <=> P s l a /\ (P s l a ==> Q s l a)) /\
  (!x i e Q s l a. wp (Writeq x i e) Q s l a <=>
    asafe i s l a /\ asafe e s l a /\ aval i s l a < l x /\
    Q s l (UPDATE a x (UPDATE (a x) (aval i s l a) (MOD (aval e s l a) WORD))));
