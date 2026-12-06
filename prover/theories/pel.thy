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
  | Readq num aexp;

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
  (!x e s l a. aval (Readq x e) s l a = a x (aval e s l a));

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
  (!x e s l a. asafe (Readq x e) s l a <=> asafe e s l a /\ aval e s l a < l x);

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
