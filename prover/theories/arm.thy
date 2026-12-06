datatype vinstr =
    Vldr num num num num
  | Vceq num num num
  | Vmin num num num
  | Vminv num num
  | Vmov num num;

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
  | Bhs num;

datatype mach = Mach (num -> num) bool bool num (num -> num);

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
  (!w t n m R (r:num -> num) z c p (h:num -> num). vgo (Vldr w t n m) R r z c p h =
    if !i. i < w ==> R (WADD (WADD (r n) (r m)) i)
    then Mach (setv r t (\i. if i < w then h (WADD (WADD (r n) (r m)) i) else 0)) z c (WADD p 4) h
    else Mach r z c p h) /\
  (!d n m R r z c p h. vgo (Vceq d n m) R r z c p h =
    Mach (setv r d (\i. if lanes r n i = lanes r m i then 255 else 0)) z c (WADD p 4) h) /\
  (!d n m R r z c p h. vgo (Vmin d n m) R r z c p h =
    Mach (setv r d (\i. MIN (lanes r n i) (lanes r m i))) z c (WADD p 4) h) /\
  (!d n R r z c p h. vgo (Vminv d n) R r z c p h =
    Mach (setv r d (\i. if i = 0 then MINV (lanes r n) else 0)) z c (WADD p 4) h) /\
  (!d n R r z c p h. vgo (Vmov d n) R r z c p h =
    Mach (UPDATE r d (lanes r n 0)) z c (WADD p 4) h);

primrec go:
  (!d n R W (r:num -> num) z c p (h:num -> num). go (Movz d n) R W r z c p h = 
    Mach (UPDATE r d n) z c (WADD p 4) h) /\
  (!d n R W (r:num -> num) z c p (h:num -> num). go (Mov d n) R W r z c p h = 
    Mach (UPDATE r d (r n)) z c (WADD p 4) h) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num). go (Add d n m) R W r z c p h = 
    Mach (UPDATE r d (WADD (r n) (r m))) z c (WADD p 4) h) /\
  (!d n R W (r:num -> num) z c p (h:num -> num). go (Lsr8 d n) R W r z c p h = 
    Mach (UPDATE r d (DIV (r n) 256)) z c (WADD p 4) h) /\
  (!n m R W (r:num -> num) z c p (h:num -> num). go (Cmp n m) R W r z c p h = 
    Mach r (r n = r m) (r m <= r n) (WADD p 4) h) /\
  (!d R W (r:num -> num) z c p (h:num -> num). go (CsetEq d) R W r z c p h = 
    Mach (UPDATE r d (if z then 1 else 0)) z c (WADD p 4) h) /\
  (!d R W (r:num -> num) z c p (h:num -> num). go (CsetLo d) R W r z c p h = 
    Mach (UPDATE r d (if c then 0 else 1)) z c (WADD p 4) h) /\
  (!t n m R W (r:num -> num) z c p (h:num -> num). go (Ldrb t n m) R W r z c p h = 
    if R (WADD (r n) (r m)) then Mach (UPDATE r t (h (WADD (r n) (r m)))) z c (WADD p 4) h
    else Mach r z c p h) /\
  (!t n m R W (r:num -> num) z c p (h:num -> num). go (Strb t n m) R W r z c p h = 
    if W (WADD (r n) (r m))
    then Mach r z c (WADD p 4) (UPDATE h (WADD (r n) (r m)) (MOD (r t) 256))
    else Mach r z c p h) /\
  (!n off R W (r:num -> num) z c p (h:num -> num). go (Cbz n off) R W r z c p h = 
    Mach r z c (if r n = 0 then WADD p off else WADD p 4) h) /\
  (!off R W (r:num -> num) z c p (h:num -> num). go (Branch off) R W r z c p h = Mach r z c (WADD p off) h) /\
  (!R W (r:num -> num) z c p (h:num -> num). go Ret R W r z c p h = Mach r z c (r 30) h) /\
  (!R W (r:num -> num) z c p (h:num -> num). go Undefined R W r z c p h = Mach r z c p h) /\
  (!d n i R W r z c p h. go (Addi d n i) R W r z c p h =
    Mach (UPDATE r d (WADD (r n) i)) z c (WADD p 4) h) /\
  (!d n i R W r z c p h. go (Subi d n i) R W r z c p h =
    Mach (UPDATE r d (WSUB (r n) i)) z c (WADD p 4) h) /\
  (!off R W r z c p h. go (Bne off) R W r z c p h =
    Mach r z c (if z then WADD p 4 else WADD p off) h) /\
  (!off R W r z c p h. go (Blo off) R W r z c p h =
    Mach r z c (if c then WADD p 4 else WADD p off) h) /\
  (!v R W r z c p h. go (Vector v) R W r z c p h = vgo v R r z c p h) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num). go (Mul d n m) R W r z c p h =
    Mach (UPDATE r d (WMUL (r n) (r m))) z c (WADD p 4) h) /\
  (!i R W (r:num -> num) z c p (h:num -> num). go (Subsp i) R W r z c p h =
    Mach (UPDATE r 31 (WSUB (r 31) i)) z c (WADD p 4) h) /\
  (!i R W (r:num -> num) z c p (h:num -> num). go (Addsp i) R W r z c p h =
    Mach (UPDATE r 31 (WADD (r 31) i)) z c (WADD p 4) h) /\
  (!t i R W (r:num -> num) z c p (h:num -> num). go (Strx t i) R W r z c p h =
    if MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ (!j. j < 8 ==> W (r 31 + i + j))
    then Mach r z c (WADD p 4) (store 8 h (r 31 + i) (r t))
    else Mach r z c p h) /\
  (!t i R W (r:num -> num) z c p (h:num -> num). go (Ldrx t i) R W r z c p h =
    if MOD (r 31) 16 = 0 /\ r 31 + i + 8 < WORD /\ (!j. j < 8 ==> R (r 31 + i + j))
    then Mach (UPDATE r t (load 8 h (r 31 + i))) z c (WADD p 4) h
    else Mach r z c p h) /\
  (!d off R W (r:num -> num) z c p (h:num -> num). go (Adr d off) R W r z c p h =
    Mach (UPDATE r d (WADD p off)) z c (WADD p 4) h) /\
  (!n R W (r:num -> num) z c p (h:num -> num). go (Blr n) R W r z c p h =
    Mach (UPDATE r 30 (WADD p 4)) z c (r n) h) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num). go (Sub d n m) R W r z c p h =
    Mach (UPDATE r d (WSUB (r n) (r m))) z c (WADD p 4) h) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num). go (Udiv d n m) R W r z c p h =
    Mach (UPDATE r d (WDIV (r n) (r m))) z c (WADD p 4) h) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num). go (Andx d n m) R W r z c p h =
    Mach (UPDATE r d (BAND (r n) (r m))) z c (WADD p 4) h) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num). go (Orr d n m) R W r z c p h =
    Mach (UPDATE r d (BOR (r n) (r m))) z c (WADD p 4) h) /\
  (!d n m R W (r:num -> num) z c p (h:num -> num). go (Eor d n m) R W r z c p h =
    Mach (UPDATE r d (BXOR (r n) (r m))) z c (WADD p 4) h) /\
  (!d i R W (r:num -> num) z c p (h:num -> num). go (Spadd d i) R W r z c p h =
    Mach (UPDATE r d (WADD (r 31) i)) z c (WADD p 4) h) /\
  (!t n m R W (r:num -> num) z c p (h:num -> num). go (Ldrq t n m) R W r z c p h =
    if r n + 8 * r m + 8 < WORD /\ (!j. j < 8 ==> R (r n + 8 * r m + j))
    then Mach (UPDATE r t (load 8 h (r n + 8 * r m))) z c (WADD p 4) h
    else Mach r z c p h) /\
  (!t n m R W (r:num -> num) z c p (h:num -> num). go (Strq t n m) R W r z c p h =
    if r n + 8 * r m + 8 < WORD /\ (!j. j < 8 ==> W (r n + 8 * r m + j))
    then Mach r z c (WADD p 4) (store 8 h (r n + 8 * r m) (r t))
    else Mach r z c p h) /\
  (!off R W r z c p h. go (Bhs off) R W r z c p h =
    Mach r z c (if c then WADD p off else WADD p 4) h);

primrec step:
  (!r z c p h (f:num -> instr) R W. step (Mach r z c p h) f R W = go (f p) R W r z c p h);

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
