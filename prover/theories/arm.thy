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
  | Eor num num num;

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
    Mach (UPDATE r d (BXOR (r n) (r m))) z c (WADD p 4) h);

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

theorem reach_one: !f R W p i r z c h m. f p = i ==> go i R W r z c p h = m ==> reaches f R W (Mach r z c p h) m
proof
  intro; apply reaches_rule2; simp [step_def]; apply reaches_rule1
qed

theorem wmul_small: !a b q. a * b = q ==> q < WORD ==> WMUL a b = q
proof
  intro; unfold [WMUL_def]; apply arith_mod "a * b" "WORD" "0" "q" { simp [mult_def] } { assumption }
qed

theorem wadd_small: !a b q. a + b = q ==> q < WORD ==> WADD a b = q
proof
  intro; unfold [WADD_def]; apply arith_mod "a + b" "WORD" "0" "q" { arith } { assumption }
qed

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

theorem wsub_le: !a b. b <= a ==> a < WORD ==> WSUB a b = DIFF a b
proof
  intro; unfold [WSUB_def]
  have le "b <= WORD" { arith [arith_zero_le] }
  note d diff_spec "WORD" "b"
  note e diff_spec "a" "b"
  apply arith_mod "a + DIFF WORD b" "WORD" "1" "DIFF a b" { arith } { arith }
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

theorem diff_div: !a b. 0 < b ==> DIFF a (DIV a b * b) = MOD a b
proof
  intro; note d div_mod "a" "b"
  have e "a = b * DIV a b + MOD a b /\ MOD a b < b" { apply d; assumption }
  have le "DIV a b * b <= a" { apply div_mul_le; assumption }
  have c "b * DIV a b = DIV a b * b" { apply arith_mult_comm }
  note s diff_spec "a" "DIV a b * b"
  have f "a = DIV a b * b + DIFF a (DIV a b * b)" { apply s; assumption }
  arith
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
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Eor k k (k + 1)) Nil)));

define same k (r:num -> num) s = !y. y < k \/ 16 <= y ==> r y = s y;

theorem same_update: !r k v. 10 <= k /\ k < 16 ==> same k (UPDATE r k v) r
proof
  intro; unfold [same_def]; intro; apply update_same
  cases h3 >> intro >> cases h3 >> arith
qed

theorem same_trans: !k a b c. same k a b /\ same k b c ==> same k a c
proof
  intro; unfold_at h1 [same_def]; unfold_at h2 [same_def]
  unfold [same_def]; intro; use h2 "y"; use h1 "y"; simp
qed

theorem same_weaken: !k a b. same (k + 1) a b ==> same k a b
proof
  intro; unfold_at h1 [same_def]
  unfold [same_def]; intro; apply h1
  cases h2 { left; arith } { right; assumption }
qed

theorem same_at: !k a b. same (k + 1) a b ==> a k = b k
proof intro; unfold_at h1 [same_def]; apply h1; left; arith qed

define scalar (S:num -> bool) v = v < 10 /\ ~S v /\ (!x. S x ==> ~(v = x + 1));

define agree S (r:num -> num) (s:num -> num) (l:num -> num) (g:num -> num) =
  (!x. S x ==> x + 1 < 10 /\ ~S (x + 1)) /\
  (!v. scalar S v ==> r v = s v) /\
  (!x. S x ==> r x = g x /\ r (x + 1) = l x);

theorem agree_low: !S m r s l g. (!y. y < 10 ==> m y = r y) /\ agree S r s l g ==> agree S m s l g
proof
  intro; unfold_at h2 [agree_def]
  unfold [agree_def]; conjs
  { assumption }
  { intro; have t "scalar S v" { assumption }
    unfold_at h5 [scalar_def]
    note e h1 "v"; note k h3 "v"; rewrite [e, k] }
  { intro; note k h2 "x"; note t h4 "x"
    have lo "x < 10" { arith }
    have lo1 "x + 1 < 10" { simp }
    note e h1 "x"; note e1 h1 "x + 1"
    rewrite [e, e1]; assumption }
qed

theorem agree_var: !S r s l g v. agree S r s l g /\ scalar S v ==> r v = s v
proof intro; unfold_at h1 [agree_def]; apply h3; assumption qed

theorem agree_slice: !S r s l g x. agree S r s l g /\ S x ==>
  r x = g x /\ r (x + 1) = l x /\ x + 1 < 10
proof
  intro; unfold_at h1 [agree_def]
  note one h1 "x"; note two h4 "x"; simp
qed

theorem same_vars: !k S m r s l g. same k m r /\ 10 <= k /\ agree S r s l g ==> agree S m s l g
proof
  intro; unfold_at h1 [same_def]
  apply agree_low "S" "m" "r"
  { intro; apply h1; left; arith }
  { assumption }
qed

primrec afits:
  (!n k S. afits (Lit n) k S <=> n < 65536 /\ 10 <= k /\ k < 16) /\
  (!x k S. afits (Var x) k S <=> scalar S x /\ 10 <= k /\ k < 16) /\
  (!x k S. afits (Len x) k S <=> S x /\ 10 <= k /\ k < 16) /\
  (!a b k S. afits (Plus a b) k S <=> afits a k S /\ afits b (k + 1) S) /\
  (!a k S. afits (Shr8 a) k S <=> afits a k S) /\
  (!x a k S. afits (Read x a) k S <=> afits a k S /\ S x) /\
  (!a b k S. afits (Times a b) k S <=> afits a k S /\ afits b (k + 1) S) /\
  (!a b k S. afits (Minus a b) k S <=> afits a k S /\ afits b (k + 1) S) /\
  (!a b k S. afits (Quot a b) k S <=> afits a k S /\ afits b (k + 1) S) /\
  (!a b k S. afits (Rem a b) k S <=> afits a k S /\ afits b (k + 1) S /\ k + 2 < 16) /\
  (!a b k S. afits (Band a b) k S <=> afits a k S /\ afits b (k + 1) S) /\
  (!a b k S. afits (Bor a b) k S <=> afits a k S /\ afits b (k + 1) S) /\
  (!a b k S. afits (Bxor a b) k S <=> afits a k S /\ afits b (k + 1) S);

theorem afits_range: !a k S. afits a k S ==> 10 <= k /\ k < 16
proof
  apply aexp_induct
  { intro; unfold_at h1 [afits_def]; conjs >> assumption }
  { intro; unfold_at h1 [afits_def]; conjs >> assumption }
  { intro; unfold_at h1 [afits_def]; conjs >> assumption }
  { intro; unfold_at h3 [afits_def]; apply h1 "k" "S"; assumption }
  { intro; unfold_at h2 [afits_def]; apply h1 "k" "S"; assumption }
  { intro; unfold_at h2 [afits_def]; apply h1 "k" "S"; assumption }
  { intro; unfold_at h3 [afits_def]; apply h1 "k" "S"; assumption }
  { intro; unfold_at h3 [afits_def]; apply h1 "k" "S"; assumption }
  { intro; unfold_at h3 [afits_def]; apply h1 "k" "S"; assumption }
  { intro; unfold_at h3 [afits_def]; apply h1 "k" "S"; assumption }
  { intro; unfold_at h3 [afits_def]; apply h1 "k" "S"; assumption }
  { intro; unfold_at h3 [afits_def]; apply h1 "k" "S"; assumption }
  { intro; unfold_at h3 [afits_def]; apply h1 "k" "S"; assumption }
qed

theorem reach_step: !f R W p i r z c h m u.
  f p = i ==> go i R W r z c p h = m ==> reaches f R W m u ==> reaches f R W (Mach r z c p h) u
proof
  intro; apply reaches_rule2; simp [step_def]
qed

theorem acomp_correct: !a k S s l g f R W p q r z c h.
  afits a k S /\ amem a R s l g h /\ agree S r s l g /\
  installed (acomp a k) f p /\ q = p + size (acomp a k) /\ q < WORD ==>
  ?m. reaches f R W (Mach r z c p h) (Mach m z c q h) /\ m k = aval a s l (view g h) /\ same k m r
proof
  apply aexp_induct
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Lit x0" "k" "S"; assumption }
    unfold_at h4 [acomp_def, installed_def]
    unfold_at h5 [acomp_def, size_def]
    exists "UPDATE r k x0"; conjs
    { apply reach_one "f" "R" "W" "p" "Movz k x0" { assumption }
      rewrite [go_def]
      have w "WADD p 4 = q" { apply wadd_small { arith } { assumption } }
      rewrite [w] }
    { simp }
    { apply same_update >> arith } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Var x0" "k" "S"; assumption }
    unfold_at h1 [afits_def]
    unfold_at h4 [acomp_def, installed_def]
    unfold_at h5 [acomp_def, size_def]
    note vv agree_var "S" "r" "s" "l" "g" "x0"
    exists "UPDATE r k (s x0)"; conjs
    { apply reach_one "f" "R" "W" "p" "Mov k x0" { assumption }
      rewrite [go_def, vv]
      have w "WADD p 4 = q" { apply wadd_small { arith } { assumption } }
      rewrite [w] }
    { simp }
    { apply same_update >> arith } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Len x0" "k" "S"; assumption }
    unfold_at h1 [afits_def]
    unfold_at h4 [acomp_def, installed_def]
    unfold_at h5 [acomp_def, size_def]
    note sl agree_slice "S" "r" "s" "l" "g" "x0"
    have vv "r (x0 + 1) = l x0" { simp }
    exists "UPDATE r k (l x0)"; conjs
    { apply reach_one "f" "R" "W" "p" "Mov k (x0 + 1)" { assumption }
      rewrite [go_def, vv]
      have w "WADD p 4 = q" { apply wadd_small { arith } { assumption } }
      rewrite [w] }
    { simp }
    { apply same_update >> arith } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Plus x0 x1" "k" "S"; assumption }
    unfold_at h3 [afits_def]
    unfold_at h4 [amem_def]
    unfold_at h6 [acomp_def, installed_app, installed_def]
    unfold_at h7 [acomp_def, size_app, size_def]
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp x0 k)) h) /\ m k = aval x0 s l (view g h) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have vars "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
    obtain "?n. reaches f R W (Mach m z c (p + size (acomp x0 k)) h) (Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h) /\ n (k + 1) = aval x1 s l (view g h) /\ same (k + 1) n m"
      { apply h2 "k + 1" "S" >> assumption | arith }
    use same_at "k" "n" "m"
    exists "UPDATE n k (aval x0 s l (view g h) + aval x1 s l (view g h))"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp x0 k)) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach m z c (p + size (acomp x0 k)) h" "Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h" { assumption }
      apply reach_one "f" "R" "W" "p + size (acomp x0 k) + size (acomp x1 (k + 1))" "Add k k (k + 1)" { assumption }
      rewrite [go_def]
      have v "WADD (n k) (n (k + 1)) = aval x0 s l (view g h) + aval x1 s l (view g h)" { apply wadd_small { arith } { assumption } }
      have w "WADD (p + size (acomp x0 k) + size (acomp x1 (k + 1))) 4 = q" { apply wadd_small { arith } { assumption } }
      rewrite [v, w] }
    { rewrite [update_at, aval_def] }
    { apply same_trans "k" "UPDATE n k (aval x0 s l (view g h) + aval x1 s l (view g h))" "n" "r"
      { apply same_update >> arith }
      { apply same_trans "k" "n" "m" "r" { apply same_weaken; assumption } { assumption } } } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Shr8 x0" "k" "S"; assumption }
    unfold_at h2 [afits_def]
    unfold_at h3 [amem_def]
    unfold_at h5 [acomp_def, installed_app, installed_def]
    unfold_at h6 [acomp_def, size_app, size_def]
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp x0 k)) h) /\ m k = aval x0 s l (view g h) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have v "m k = aval x0 s l (view g h)" { assumption }
    have i1 "f (p + size (acomp x0 k)) = Lsr8 k k" { assumption }
    have w "WADD (p + size (acomp x0 k)) 4 = q" { apply wadd_small { arith } { assumption } }
    exists "UPDATE m k (DIV (aval x0 s l (view g h)) 256)"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp x0 k)) h" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w, v]
      apply reaches_rule1 }
    { rewrite [update_at, aval_def] }
    { apply same_trans "k" "UPDATE m k (DIV (aval x0 s l (view g h)) 256)" "m" "r"
      { apply same_update >> arith } { assumption } } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Read x0 x1" "k" "S"; assumption }
    unfold_at h2 [afits_def]
    unfold_at h3 [amem_def]
    unfold_at h5 [acomp_def, installed_app, installed_def]
    unfold_at h6 [acomp_def, size_app, size_def]
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp x1 k)) h) /\ m k = aval x1 s l (view g h) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have v "m k = aval x1 s l (view g h)" { assumption }
    have i1 "f (p + size (acomp x1 k)) = Ldrb k x0 k" { assumption }
    have w "WADD (p + size (acomp x1 k)) 4 = q" { apply wadd_small { arith } { assumption } }
    have ag "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
    note sl agree_slice "S" "m" "s" "l" "g" "x0"
    have bb "m x0 = g x0" { simp }
    have ad "WADD (g x0) (aval x1 s l (view g h)) = g x0 + aval x1 s l (view g h)" { apply wadd_small { simp } { assumption } }
    have ok "R (g x0 + aval x1 s l (view g h)) <=> T" { simp }
    exists "UPDATE m k (h (g x0 + aval x1 s l (view g h)))"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp x1 k)) h" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w, v, bb, ad, ok, cond_true]
      apply reaches_rule1 }
    { rewrite [update_at, aval_def, view_def] }
    { apply same_trans "k" "UPDATE m k (h (g x0 + aval x1 s l (view g h)))" "m" "r"
      { apply same_update >> arith } { assumption } } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Times x0 x1" "k" "S"; assumption }
    unfold_at h3 [afits_def]
    unfold_at h4 [amem_def]
    unfold_at h6 [acomp_def, installed_app, installed_def]
    unfold_at h7 [acomp_def, size_app, size_def]
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp x0 k)) h) /\ m k = aval x0 s l (view g h) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have vars "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
    obtain "?n. reaches f R W (Mach m z c (p + size (acomp x0 k)) h) (Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h) /\ n (k + 1) = aval x1 s l (view g h) /\ same (k + 1) n m"
      { apply h2 "k + 1" "S" >> assumption | arith }
    use same_at "k" "n" "m"
    exists "UPDATE n k (aval x0 s l (view g h) * aval x1 s l (view g h))"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp x0 k)) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach m z c (p + size (acomp x0 k)) h" "Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h" { assumption }
      apply reach_one "f" "R" "W" "p + size (acomp x0 k) + size (acomp x1 (k + 1))" "Mul k k (k + 1)" { assumption }
      rewrite [go_def]
      have v "WMUL (n k) (n (k + 1)) = aval x0 s l (view g h) * aval x1 s l (view g h)" { apply wmul_small { simp } { assumption } }
      have w "WADD (p + size (acomp x0 k) + size (acomp x1 (k + 1))) 4 = q" { apply wadd_small { arith } { assumption } }
      rewrite [v, w] }
    { rewrite [update_at, aval_def] }
    { apply same_trans "k" "UPDATE n k (aval x0 s l (view g h) * aval x1 s l (view g h))" "n" "r"
      { apply same_update >> arith }
      { apply same_trans "k" "n" "m" "r" { apply same_weaken; assumption } { assumption } } } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Minus x0 x1" "k" "S"; assumption }
    unfold_at h3 [afits_def]
    unfold_at h4 [amem_def]
    unfold_at h6 [acomp_def, installed_app, installed_def]
    unfold_at h7 [acomp_def, size_app, size_def]
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp x0 k)) h) /\ m k = aval x0 s l (view g h) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have vars "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
    obtain "?n. reaches f R W (Mach m z c (p + size (acomp x0 k)) h) (Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h) /\ n (k + 1) = aval x1 s l (view g h) /\ same (k + 1) n m"
      { apply h2 "k + 1" "S" >> assumption | arith }
    use same_at "k" "n" "m"
    exists "UPDATE n k (DIFF (aval x0 s l (view g h)) (aval x1 s l (view g h)))"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp x0 k)) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach m z c (p + size (acomp x0 k)) h" "Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h" { assumption }
      apply reach_one "f" "R" "W" "p + size (acomp x0 k) + size (acomp x1 (k + 1))" "Sub k k (k + 1)" { assumption }
      rewrite [go_def]
      have v "WSUB (n k) (n (k + 1)) = DIFF (aval x0 s l (view g h)) (aval x1 s l (view g h))" { have e1 "n k = aval x0 s l (view g h)" { arith }
        have e2 "n (k + 1) = aval x1 s l (view g h)" { assumption }
        rewrite [e1, e2]; apply wsub_le >> assumption }
      have w "WADD (p + size (acomp x0 k) + size (acomp x1 (k + 1))) 4 = q" { apply wadd_small { arith } { assumption } }
      rewrite [v, w] }
    { rewrite [update_at, aval_def] }
    { apply same_trans "k" "UPDATE n k (DIFF (aval x0 s l (view g h)) (aval x1 s l (view g h)))" "n" "r"
      { apply same_update >> arith }
      { apply same_trans "k" "n" "m" "r" { apply same_weaken; assumption } { assumption } } } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Quot x0 x1" "k" "S"; assumption }
    unfold_at h3 [afits_def]
    unfold_at h4 [amem_def]
    unfold_at h6 [acomp_def, installed_app, installed_def]
    unfold_at h7 [acomp_def, size_app, size_def]
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp x0 k)) h) /\ m k = aval x0 s l (view g h) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have vars "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
    obtain "?n. reaches f R W (Mach m z c (p + size (acomp x0 k)) h) (Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h) /\ n (k + 1) = aval x1 s l (view g h) /\ same (k + 1) n m"
      { apply h2 "k + 1" "S" >> assumption | arith }
    use same_at "k" "n" "m"
    exists "UPDATE n k (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)))"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp x0 k)) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach m z c (p + size (acomp x0 k)) h" "Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h" { assumption }
      apply reach_one "f" "R" "W" "p + size (acomp x0 k) + size (acomp x1 (k + 1))" "Udiv k k (k + 1)" { assumption }
      rewrite [go_def]
      have v "WDIV (n k) (n (k + 1)) = DIV (aval x0 s l (view g h)) (aval x1 s l (view g h))" { have e1 "n k = aval x0 s l (view g h)" { arith }
        have e2 "n (k + 1) = aval x1 s l (view g h)" { assumption }
        rewrite [e1, e2]; apply wdiv_pos; assumption }
      have w "WADD (p + size (acomp x0 k) + size (acomp x1 (k + 1))) 4 = q" { apply wadd_small { arith } { assumption } }
      rewrite [v, w] }
    { rewrite [update_at, aval_def] }
    { apply same_trans "k" "UPDATE n k (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)))" "n" "r"
      { apply same_update >> arith }
      { apply same_trans "k" "n" "m" "r" { apply same_weaken; assumption } { assumption } } } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Rem x0 x1" "k" "S"; assumption }
    unfold_at h3 [afits_def]
    unfold_at h4 [amem_def]
    unfold_at h6 [acomp_def, installed_app, installed_def]
    unfold_at h7 [acomp_def, size_app, size_def]
    have k2 "k + 2 < 16" { assumption }
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp x0 k)) h) /\ m k = aval x0 s l (view g h) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have vars "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
    obtain "?n. reaches f R W (Mach m z c (p + size (acomp x0 k)) h) (Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h) /\ n (k + 1) = aval x1 s l (view g h) /\ same (k + 1) n m"
      { apply h2 "k + 1" "S" >> assumption | arith }
    use same_at "k" "n" "m"
    have e1 "n k = aval x0 s l (view g h)" { arith }
    have e2 "n (k + 1) = aval x1 s l (view g h)" { assumption }
    have pos "0 < aval x1 s l (view g h)" { assumption }
    have big "aval x0 s l (view g h) < WORD" { assumption }
    have le "DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)) * aval x1 s l (view g h) <= aval x0 s l (view g h)" { apply div_mul_le; assumption }
    have dv "WDIV (n k) (n (k + 1)) = DIV (aval x0 s l (view g h)) (aval x1 s l (view g h))" { rewrite [e1, e2]; apply wdiv_pos; assumption }
    have ml "WMUL (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h))) (aval x1 s l (view g h)) = DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)) * aval x1 s l (view g h)" { apply wmul_small { simp } { arith } }
    have sb "WSUB (aval x0 s l (view g h)) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)) * aval x1 s l (view g h)) = MOD (aval x0 s l (view g h)) (aval x1 s l (view g h))"
      { have t "WSUB (aval x0 s l (view g h)) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)) * aval x1 s l (view g h)) = DIFF (aval x0 s l (view g h)) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)) * aval x1 s l (view g h))" { apply wsub_le >> assumption }
        rewrite [t]; apply diff_div; assumption }
    have n12 "~(k + 1 = k + 2)" { arith }
    have n02 "~(k = k + 2)" { arith }
    have i1 "f (p + size (acomp x0 k) + size (acomp x1 (k + 1))) = Udiv (k + 2) k (k + 1)" { assumption }
    have i2 "f (p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 4) = Mul (k + 2) (k + 2) (k + 1)" { assumption }
    have i3 "f (p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 4 + 4) = Sub k k (k + 2)" { assumption }
    have qq "q = p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 12" { arith }
    have w1 "WADD (p + size (acomp x0 k) + size (acomp x1 (k + 1))) 4 = p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 4" { apply wadd_small { arith } { arith } }
    have w2 "WADD (p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 4) 4 = p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 4 + 4" { apply wadd_small { arith } { arith } }
    have w3 "WADD (p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 4 + 4) 4 = q" { apply wadd_small { arith } { arith } }
    exists "UPDATE (UPDATE (UPDATE n (k + 2) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)))) (k + 2) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)) * aval x1 s l (view g h))) k (MOD (aval x0 s l (view g h)) (aval x1 s l (view g h)))"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp x0 k)) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach m z c (p + size (acomp x0 k)) h" "Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h" { assumption }
      apply reach_step "f" "R" "W" "p + size (acomp x0 k) + size (acomp x1 (k + 1))" "Udiv (k + 2) k (k + 1)" "n" "z" "c" "h" "Mach (UPDATE n (k + 2) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)))) z c (p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 4) h"
      { assumption }
      { rewrite [go_def, dv, w1] }
      apply reach_step "f" "R" "W" "p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 4" "Mul (k + 2) (k + 2) (k + 1)" "UPDATE n (k + 2) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)))" "z" "c" "h" "Mach (UPDATE (UPDATE n (k + 2) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)))) (k + 2) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)) * aval x1 s l (view g h))) z c (p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 4 + 4) h"
      { assumption }
      { rewrite [go_def, w2]; simp [UPDATE_def, n12, e2, ml] }
      apply reach_one "f" "R" "W" "p + size (acomp x0 k) + size (acomp x1 (k + 1)) + 4 + 4" "Sub k k (k + 2)" { assumption }
      rewrite [go_def, w3]; simp [UPDATE_def, n02, e1, sb] }
    { rewrite [update_at, aval_def] }
    { apply same_trans "k" "UPDATE (UPDATE (UPDATE n (k + 2) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)))) (k + 2) (DIV (aval x0 s l (view g h)) (aval x1 s l (view g h)) * aval x1 s l (view g h))) k (MOD (aval x0 s l (view g h)) (aval x1 s l (view g h)))" "n" "r"
      { unfold [same_def]; intro1; intro; have d "y < k \/ 16 <= y" { assumption }
        have ne "~(y = k)" { cases d >> arith }; have ne2 "~(y = k + 2)" { cases d >> arith }; simp [UPDATE_def, ne, ne2] }
      { apply same_trans "k" "n" "m" "r" { apply same_weaken; assumption } { assumption } } } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Band x0 x1" "k" "S"; assumption }
    unfold_at h3 [afits_def]
    unfold_at h4 [amem_def]
    unfold_at h6 [acomp_def, installed_app, installed_def]
    unfold_at h7 [acomp_def, size_app, size_def]
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp x0 k)) h) /\ m k = aval x0 s l (view g h) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have vars "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
    obtain "?n. reaches f R W (Mach m z c (p + size (acomp x0 k)) h) (Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h) /\ n (k + 1) = aval x1 s l (view g h) /\ same (k + 1) n m"
      { apply h2 "k + 1" "S" >> assumption | arith }
    use same_at "k" "n" "m"
    exists "UPDATE n k (BAND (aval x0 s l (view g h)) (aval x1 s l (view g h)))"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp x0 k)) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach m z c (p + size (acomp x0 k)) h" "Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h" { assumption }
      apply reach_one "f" "R" "W" "p + size (acomp x0 k) + size (acomp x1 (k + 1))" "Andx k k (k + 1)" { assumption }
      rewrite [go_def]
      have v "BAND (n k) (n (k + 1)) = BAND (aval x0 s l (view g h)) (aval x1 s l (view g h))" { have e1 "n k = aval x0 s l (view g h)" { arith }
        have e2 "n (k + 1) = aval x1 s l (view g h)" { assumption }
        rewrite [e1, e2] }
      have w "WADD (p + size (acomp x0 k) + size (acomp x1 (k + 1))) 4 = q" { apply wadd_small { arith } { assumption } }
      rewrite [v, w] }
    { rewrite [update_at, aval_def] }
    { apply same_trans "k" "UPDATE n k (BAND (aval x0 s l (view g h)) (aval x1 s l (view g h)))" "n" "r"
      { apply same_update >> arith }
      { apply same_trans "k" "n" "m" "r" { apply same_weaken; assumption } { assumption } } } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Bor x0 x1" "k" "S"; assumption }
    unfold_at h3 [afits_def]
    unfold_at h4 [amem_def]
    unfold_at h6 [acomp_def, installed_app, installed_def]
    unfold_at h7 [acomp_def, size_app, size_def]
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp x0 k)) h) /\ m k = aval x0 s l (view g h) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have vars "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
    obtain "?n. reaches f R W (Mach m z c (p + size (acomp x0 k)) h) (Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h) /\ n (k + 1) = aval x1 s l (view g h) /\ same (k + 1) n m"
      { apply h2 "k + 1" "S" >> assumption | arith }
    use same_at "k" "n" "m"
    exists "UPDATE n k (BOR (aval x0 s l (view g h)) (aval x1 s l (view g h)))"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp x0 k)) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach m z c (p + size (acomp x0 k)) h" "Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h" { assumption }
      apply reach_one "f" "R" "W" "p + size (acomp x0 k) + size (acomp x1 (k + 1))" "Orr k k (k + 1)" { assumption }
      rewrite [go_def]
      have v "BOR (n k) (n (k + 1)) = BOR (aval x0 s l (view g h)) (aval x1 s l (view g h))" { have e1 "n k = aval x0 s l (view g h)" { arith }
        have e2 "n (k + 1) = aval x1 s l (view g h)" { assumption }
        rewrite [e1, e2] }
      have w "WADD (p + size (acomp x0 k) + size (acomp x1 (k + 1))) 4 = q" { apply wadd_small { arith } { assumption } }
      rewrite [v, w] }
    { rewrite [update_at, aval_def] }
    { apply same_trans "k" "UPDATE n k (BOR (aval x0 s l (view g h)) (aval x1 s l (view g h)))" "n" "r"
      { apply same_update >> arith }
      { apply same_trans "k" "n" "m" "r" { apply same_weaken; assumption } { assumption } } } }
  { intro
    have fit "10 <= k /\ k < 16" { apply afits_range "Bxor x0 x1" "k" "S"; assumption }
    unfold_at h3 [afits_def]
    unfold_at h4 [amem_def]
    unfold_at h6 [acomp_def, installed_app, installed_def]
    unfold_at h7 [acomp_def, size_app, size_def]
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp x0 k)) h) /\ m k = aval x0 s l (view g h) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have vars "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
    obtain "?n. reaches f R W (Mach m z c (p + size (acomp x0 k)) h) (Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h) /\ n (k + 1) = aval x1 s l (view g h) /\ same (k + 1) n m"
      { apply h2 "k + 1" "S" >> assumption | arith }
    use same_at "k" "n" "m"
    exists "UPDATE n k (BXOR (aval x0 s l (view g h)) (aval x1 s l (view g h)))"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp x0 k)) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach m z c (p + size (acomp x0 k)) h" "Mach n z c (p + size (acomp x0 k) + size (acomp x1 (k + 1))) h" { assumption }
      apply reach_one "f" "R" "W" "p + size (acomp x0 k) + size (acomp x1 (k + 1))" "Eor k k (k + 1)" { assumption }
      rewrite [go_def]
      have v "BXOR (n k) (n (k + 1)) = BXOR (aval x0 s l (view g h)) (aval x1 s l (view g h))" { have e1 "n k = aval x0 s l (view g h)" { arith }
        have e2 "n (k + 1) = aval x1 s l (view g h)" { assumption }
        rewrite [e1, e2] }
      have w "WADD (p + size (acomp x0 k) + size (acomp x1 (k + 1))) 4 = q" { apply wadd_small { arith } { assumption } }
      rewrite [v, w] }
    { rewrite [update_at, aval_def] }
    { apply same_trans "k" "UPDATE n k (BXOR (aval x0 s l (view g h)) (aval x1 s l (view g h)))" "n" "r"
      { apply same_update >> arith }
      { apply same_trans "k" "n" "m" "r" { apply same_weaken; assumption } { assumption } } } }
qed


theorem acomp_pair: !S a b d k s l g f R W p q r z c h.
  afits a k S /\ afits b (k + 1) S /\ amem a R s l g h /\ amem b R s l g h /\ agree S r s l g /\
  installed (app (acomp a k) (app (acomp b (k + 1)) d)) f p /\
  q = p + (size (acomp a k) + size (acomp b (k + 1))) /\ q < WORD ==>
  ?m. reaches f R W (Mach r z c p h) (Mach m z c q h) /\ m k = aval a s l (view g h) /\ m (k + 1) = aval b s l (view g h) /\
    same k m r /\ installed d f q
proof
  intro
  have fit "10 <= k /\ k < 16" { apply afits_range "a" "k" "S"; assumption }
  unfold_at h6 [installed_app]
  obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + size (acomp a k)) h) /\ m k = aval a s l (view g h) /\ same k m r"
    { apply acomp_correct "a" "k" "S" >> assumption | arith }
  have vars "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
  obtain "?n. reaches f R W (Mach m z c (p + size (acomp a k)) h) (Mach n z c q h) /\ n (k + 1) = aval b s l (view g h) /\ same (k + 1) n m"
    { apply acomp_correct "b" "k + 1" "S" >> assumption | arith }
  use same_at "k" "n" "m"
  exists "n"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + size (acomp a k)) h" >> assumption }
  { simp }
  { assumption }
  { apply same_trans "k" "n" "m" "r" { apply same_weaken; assumption } { assumption } }
  { have e "q = p + size (acomp a k) + size (acomp b (k + 1))" { arith }
    rewrite [e]; assumption }
qed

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

primrec bfits:
  (!a b k S. bfits (Less a b) k S <=> afits a k S /\ afits b (k + 1) S) /\
  (!a b k S. bfits (Equal a b) k S <=> afits a k S /\ afits b (k + 1) S) /\
  (!b k S. bfits (Not b) k S <=> bfits b k S /\ k + 1 < 16) /\
  (!a b k S. bfits (And a b) k S <=> bfits a k S /\ bfits b (k + 1) S);

theorem bfits_range: !b k S. bfits b k S ==> 10 <= k /\ k < 16
proof
  apply bexp_induct
  { intro; unfold_at h1 [bfits_def]; apply afits_range "x0" "k" "S"; assumption }
  { intro; unfold_at h1 [bfits_def]; apply afits_range "x0" "k" "S"; assumption }
  { intro; unfold_at h2 [bfits_def]; apply h1 "k" "S"; assumption }
  { intro; unfold_at h3 [bfits_def]; apply h1 "k" "S"; assumption }
qed

theorem succ_ne [simp]: !k. ~(k = k + 1) /\ ~(k + 1 = k)
proof intro; split >> intro >> arith qed

theorem bit_lt: !m n. (if n <= m then 0 else 1) = (if m < n then 1 else 0)
proof
  intro; cases "(m:num) < n"
  { have a "~(n <= m)" { unfold [arith_not_le]; assumption }
    simp }
  { have a "n <= m" { unfold_at h1 [arith_not_lt]; assumption }
    simp }
qed

theorem bit_zero: !b. (if b then 1 else 0) = 0 <=> ~b
proof intro; cases "b:bool" >> simp qed

theorem bit_two: !a b. WADD (if a then 1 else 0) (if b then 1 else 0) = 2 <=> a /\ b
proof intro; cases "a:bool" >> cases "b:bool" >> simp [WADD_def, WORD_def] qed

theorem update_next: !r k v. UPDATE r (k + 1) v k = r k
proof intro; apply update_same; intro; arith qed

theorem same_update_next: !r k v. 10 <= k /\ k + 1 < 16 ==> same k (UPDATE r (k + 1) v) r
proof
  intro; apply same_weaken; apply same_update >> arith
qed

theorem bcomp_correct: !b k S s l g f R W p q r z c h.
  bfits b k S /\ bmem b R s l g h /\ agree S r s l g /\
  installed (bcomp b k) f p /\ q = p + size (bcomp b k) /\ q < WORD ==>
  ?m y d. reaches f R W (Mach r z c p h) (Mach m y d q h) /\
    m k = (if bval b s l (view g h) then 1 else 0) /\ same k m r
proof
  apply bexp_induct
  { intro
    unfold_at h1 [bfits_def]; unfold_at h2 [bmem_def]
    unfold_at h4 [bcomp_def]
    unfold_at h5 [bcomp_def, size_app, size_def]
    have fit "10 <= k /\ k < 16" { apply afits_range "x0" "k" "S"; assumption }
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) h) /\ m k = aval x0 s l (view g h) /\ m (k + 1) = aval x1 s l (view g h) /\ same k m r /\ installed (Cons (Cmp k (k + 1)) (Cons (CsetLo k) Nil)) f (p + (size (acomp x0 k) + size (acomp x1 (k + 1))))"
      { apply acomp_pair "S" "x0" "x1" >> assumption | arith }
    have i1 "f (p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) = Cmp k (k + 1)" { unfold_at h13 [installed_def]; assumption }
    have i2 "f ((p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) + 4) = CsetLo k" { unfold_at h13 [installed_def]; assumption }
    have w1 "WADD (p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) 4 = (p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD ((p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) + 4) 4 = q" { apply wadd_small { arith } { assumption } }
    exists "UPDATE m k (if aval x0 s l (view g h) < aval x1 s l (view g h) then 1 else 0)" "aval x0 s l (view g h) = aval x1 s l (view g h)" "aval x1 s l (view g h) <= aval x0 s l (view g h)"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) h" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w1, h10, h11]
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, bit_lt]
      apply reaches_rule1 }
    { rewrite [update_at, bval_def] }
    { apply same_trans "k" "UPDATE m k (if aval x0 s l (view g h) < aval x1 s l (view g h) then 1 else 0)" "m" "r"
      { apply same_update >> arith } { assumption } } }
  { intro
    unfold_at h1 [bfits_def]; unfold_at h2 [bmem_def]
    unfold_at h4 [bcomp_def]
    unfold_at h5 [bcomp_def, size_app, size_def]
    have fit "10 <= k /\ k < 16" { apply afits_range "x0" "k" "S"; assumption }
    obtain "?m. reaches f R W (Mach r z c p h) (Mach m z c (p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) h) /\ m k = aval x0 s l (view g h) /\ m (k + 1) = aval x1 s l (view g h) /\ same k m r /\ installed (Cons (Cmp k (k + 1)) (Cons (CsetEq k) Nil)) f (p + (size (acomp x0 k) + size (acomp x1 (k + 1))))"
      { apply acomp_pair "S" "x0" "x1" >> assumption | arith }
    have i1 "f (p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) = Cmp k (k + 1)" { unfold_at h13 [installed_def]; assumption }
    have i2 "f ((p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) + 4) = CsetEq k" { unfold_at h13 [installed_def]; assumption }
    have w1 "WADD (p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) 4 = (p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD ((p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) + 4) 4 = q" { apply wadd_small { arith } { assumption } }
    exists "UPDATE m k (if aval x0 s l (view g h) = aval x1 s l (view g h) then 1 else 0)" "aval x0 s l (view g h) = aval x1 s l (view g h)" "aval x1 s l (view g h) <= aval x0 s l (view g h)"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m z c (p + (size (acomp x0 k) + size (acomp x1 (k + 1)))) h" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w1, h10, h11]
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2]
      apply reaches_rule1 }
    { rewrite [update_at, bval_def] }
    { apply same_trans "k" "UPDATE m k (if aval x0 s l (view g h) = aval x1 s l (view g h) then 1 else 0)" "m" "r"
      { apply same_update >> arith } { assumption } } }
  { intro
    unfold_at h2 [bfits_def]; unfold_at h3 [bmem_def]
    unfold_at h5 [bcomp_def, installed_app]
    unfold_at h6 [bcomp_def, size_app, size_def]
    have fit "10 <= k /\ k < 16" { apply bfits_range "x0" "k" "S"; assumption }
    have small "k + 1 < 16" { assumption }
    obtain "?m y d. reaches f R W (Mach r z c p h) (Mach m y d (p + size (bcomp x0 k)) h) /\ m k = (if bval x0 s l (view g h) then 1 else 0) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have code "installed (Cons (Movz (k + 1) 0) (Cons (Cmp k (k + 1)) (Cons (CsetEq k) Nil))) f (p + size (bcomp x0 k))" { assumption }
    have i1 "f (p + size (bcomp x0 k)) = Movz (k + 1) 0" { unfold_at code [installed_def]; assumption }
    have i2 "f (p + size (bcomp x0 k) + 4) = Cmp k (k + 1)" { unfold_at code [installed_def]; assumption }
    have i3 "f (p + size (bcomp x0 k) + 4 + 4) = CsetEq k" { unfold_at code [installed_def]; assumption }
    have w1 "WADD (p + size (bcomp x0 k)) 4 = p + size (bcomp x0 k) + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (p + size (bcomp x0 k) + 4) 4 = p + size (bcomp x0 k) + 4 + 4" { apply wadd_small { simp } { arith } }
    have w3 "WADD (p + size (bcomp x0 k) + 4 + 4) 4 = q" { apply wadd_small { arith } { assumption } }
    have bit "m k = (if bval x0 s l (view g h) then 1 else 0)" { assumption }
    exists "UPDATE (UPDATE m (k + 1) 0) k (if ~bval x0 s l (view g h) then 1 else 0)" "~bval x0 s l (view g h)" "0 <= m (k:num)"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m y d (p + size (bcomp x0 k)) h" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w1]
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, update_at, update_next]
      rewrite [bit, bit_zero]
      apply reaches_rule2; rewrite [step_def, i3, go_def, w3]
      apply reaches_rule1 }
    { rewrite [update_at, bval_def] }
    { apply same_trans "k" "UPDATE (UPDATE m (k + 1) 0) k (if ~bval x0 s l (view g h) then 1 else 0)" "UPDATE m (k + 1) 0" "r"
      { apply same_update >> arith }
      { apply same_trans "k" "UPDATE m (k + 1) 0" "m" "r"
        { apply same_update_next >> arith } { assumption } } } }
  { intro
    unfold_at h3 [bfits_def]; unfold_at h4 [bmem_def]
    unfold_at h6 [bcomp_def, installed_app]
    unfold_at h7 [bcomp_def, size_app, size_def]
    have fit "10 <= k /\ k < 16" { apply bfits_range "x0" "k" "S"; assumption }
    have fit2 "10 <= k + 1 /\ k + 1 < 16" { apply bfits_range "x1" "k + 1" "S"; assumption }
    obtain "?m y d. reaches f R W (Mach r z c p h) (Mach m y d (p + size (bcomp x0 k)) h) /\ m k = (if bval x0 s l (view g h) then 1 else 0) /\ same k m r"
      { apply h1 "k" "S" >> assumption | arith }
    have vars "agree S m s l g" { apply same_vars "k" "S" "m" "r" >> assumption | arith }
    obtain "?n z1 c1. reaches f R W (Mach m y d (p + size (bcomp x0 k)) h) (Mach n z1 c1 (p + size (bcomp x0 k) + size (bcomp x1 (k + 1))) h) /\ n (k + 1) = (if bval x1 s l (view g h) then 1 else 0) /\ same (k + 1) n m"
      { apply h2 "k + 1" "S" >> assumption | arith }
    have code "installed (Cons (Add k k (k + 1)) (Cons (Movz (k + 1) 2) (Cons (Cmp k (k + 1)) (Cons (CsetEq k) Nil)))) f (p + size (bcomp x0 k) + size (bcomp x1 (k + 1)))" { assumption }
    have i1 "f (p + size (bcomp x0 k) + size (bcomp x1 (k + 1))) = Add k k (k + 1)" { unfold_at code [installed_def]; assumption }
    have i2 "f (p + size (bcomp x0 k) + size (bcomp x1 (k + 1)) + 4) = Movz (k + 1) 2" { unfold_at code [installed_def]; assumption }
    have i3 "f (p + size (bcomp x0 k) + size (bcomp x1 (k + 1)) + 4 + 4) = Cmp k (k + 1)" { unfold_at code [installed_def]; assumption }
    have i4 "f (p + size (bcomp x0 k) + size (bcomp x1 (k + 1)) + 4 + 4 + 4) = CsetEq k" { unfold_at code [installed_def]; assumption }
    have w1 "WADD (p + size (bcomp x0 k) + size (bcomp x1 (k + 1))) 4 = p + size (bcomp x0 k) + size (bcomp x1 (k + 1)) + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (p + size (bcomp x0 k) + size (bcomp x1 (k + 1)) + 4) 4 = p + size (bcomp x0 k) + size (bcomp x1 (k + 1)) + 4 + 4" { apply wadd_small { simp } { arith } }
    have w3 "WADD (p + size (bcomp x0 k) + size (bcomp x1 (k + 1)) + 4 + 4) 4 = p + size (bcomp x0 k) + size (bcomp x1 (k + 1)) + 4 + 4 + 4" { apply wadd_small { simp } { arith } }
    have w4 "WADD (p + size (bcomp x0 k) + size (bcomp x1 (k + 1)) + 4 + 4 + 4) 4 = q" { apply wadd_small { arith } { assumption } }
    use same_at "k" "n" "m"
    have left_bit "n k = (if bval x0 s l (view g h) then 1 else 0)" { rewrite [h19, h14] }
    have right_bit "n (k + 1) = (if bval x1 s l (view g h) then 1 else 0)" { assumption }
    exists "UPDATE (UPDATE (UPDATE n k (WADD (if bval x0 s l (view g h) then 1 else 0) (if bval x1 s l (view g h) then 1 else 0))) (k + 1) 2) k (if bval x0 s l (view g h) /\ bval x1 s l (view g h) then 1 else 0)" "bval x0 s l (view g h) /\ bval x1 s l (view g h)" "2 <= (WADD (if bval x0 s l (view g h) then 1 else 0) (if bval x1 s l (view g h) then 1 else 0))"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z c p h" "Mach m y d (p + size (bcomp x0 k)) h" { assumption }
      apply reaches_trans "f" "R" "W" "Mach m y d (p + size (bcomp x0 k)) h" "Mach n z1 c1 (p + size (bcomp x0 k) + size (bcomp x1 (k + 1))) h" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w1, left_bit, right_bit]
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2]
      apply reaches_rule2; rewrite [step_def, i3, go_def, w3, update_at, update_next]
      rewrite [bit_two]
      apply reaches_rule2; rewrite [step_def, i4, go_def, w4]
      apply reaches_rule1 }
    { rewrite [update_at, bval_def] }
    { apply same_trans "k" "UPDATE (UPDATE (UPDATE n k (WADD (if bval x0 s l (view g h) then 1 else 0) (if bval x1 s l (view g h) then 1 else 0))) (k + 1) 2) k (if bval x0 s l (view g h) /\ bval x1 s l (view g h) then 1 else 0)" "UPDATE (UPDATE n k (WADD (if bval x0 s l (view g h) then 1 else 0) (if bval x1 s l (view g h) then 1 else 0))) (k + 1) 2" "r"
      { apply same_update >> arith }
      { apply same_trans "k" "UPDATE (UPDATE n k (WADD (if bval x0 s l (view g h) then 1 else 0) (if bval x1 s l (view g h) then 1 else 0))) (k + 1) 2" "UPDATE n k (WADD (if bval x0 s l (view g h) then 1 else 0) (if bval x1 s l (view g h) then 1 else 0))" "r"
        { apply same_update_next >> arith }
        { apply same_trans "k" "UPDATE n k (WADD (if bval x0 s l (view g h) then 1 else 0) (if bval x1 s l (view g h) then 1 else 0))" "n" "r"
          { apply same_update >> arith }
          { apply same_trans "k" "n" "m" "r" { apply same_weaken; assumption } { assumption } } } } } }
qed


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
  (!P. ccomp (Assert P) = Nil);

primrec cfits:
  (!S. cfits Skip S <=> T) /\
  (!x a S. cfits (Assign x a) S <=> scalar S x /\ afits a 10 S) /\
  (!x i a S. cfits (Write x i a) S <=> S x /\ afits i 10 S /\ afits a 11 S) /\
  (!c d S. cfits (Seq c d) S <=> cfits c S /\ cfits d S) /\
  (!b c d S. cfits (If b c d) S <=> bfits b 10 S /\ cfits c S /\ cfits d S) /\
  (!b inv m c S. cfits (While b inv m c) S <=> bfits b 10 S /\ cfits c S) /\
  (!y x e n c S. cfits (BorrowMut y x e n c) S <=>
    S y /\ S x /\ afits e 10 S /\ afits n 11 S /\ cfits c S) /\
  (!y x e n c S. cfits (BorrowShared y x e n c) S <=>
    S y /\ S x /\ afits e 10 S /\ afits n 11 S /\ cfits c S) /\
  (!P S. cfits (Assert P) S <=> T);

define saved (m:num -> num) (r:num -> num) = !y. 16 <= y ==> m y = r y;

define abi (k:num -> num) r = !y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = r y;

theorem saved_trans: !a b c. saved a b /\ saved b c ==> saved a c
proof
  intro; unfold_at h1 [saved_def]; unfold_at h2 [saved_def]
  unfold [saved_def]; intro; use h2 "y"; use h1 "y"; simp
qed

theorem same_saved: !m r. same 10 m r ==> saved m r
proof
  intro; unfold_at h1 [same_def]
  unfold [saved_def]; intro; apply h1; right; assumption
qed

theorem same_agree: !S m r s l g. same 10 m r /\ agree S r s l g ==> agree S m s l g
proof intro; apply same_vars "10" "S" "m" "r" >> assumption | arith qed

theorem agree_update: !S r s l g x v. scalar S x /\ agree S r s l g ==>
  agree S (UPDATE r x v) (UPDATE s x v) l g
proof
  intro
  have sx "scalar S x" { assumption }
  unfold_at h1 [scalar_def]; unfold_at h2 [agree_def]
  unfold [agree_def]; conjs
  { assumption }
  { intro; unfold [UPDATE_def]; cases "(v':num) = x"
    { simp } { simp } }
  { intro1; intro1
    have sl "S x'" { assumption }
    have n1 "~(x' = (x:num))" { intro; unfold_at sl [h8]; absurd }
    have n2 "~(x' + 1 = x)" { intro; note t h4 "x'"; have u "x = x' + 1" { simp }; absurd }
    note f1 update_same "r" "x" "v" "x'"
    note f2 update_same "r" "x" "v" "x' + 1"
    rewrite [f1, f2]; apply h6; assumption }
qed

theorem saved_update: !m x v. x < 10 ==> saved (UPDATE m x v) m
proof
  intro; unfold [saved_def]; intro; apply update_same; intro; arith
qed

theorem agree_borrow: !S r s l g y v n. S y /\ agree S r s l g ==>
  agree S (UPDATE (UPDATE r y v) (y + 1) n) s (UPDATE l y n) (UPDATE g y v)
proof
  intro; unfold_at h2 [agree_def]
  have lay "!x. S x ==> x + 1 < 10 /\ ~S (x + 1)" { assumption }
  note ly lay "y"
  have sy "S y" { assumption }
  have nsy "~S (y + 1)" { simp }
  unfold [agree_def]; conjs
  { assumption }
  { intro1; intro1
    have sc "scalar S v'" { assumption }
    note old h3 "v'"
    unfold_at sc [scalar_def]
    have n1 "~(v' = (y:num))" { intro; have t "S v'" { rewrite [h9]; assumption }; absurd }
    have n2 "~(v' = y + 1)" { apply h8; assumption }
    note f1 update_same "UPDATE r y v" "y + 1" "n" "v'"
    note f2 update_same "r" "y" "v" "v'"
    rewrite [f1, f2, old] }
  { intro1; intro1
    have sx "S x" { assumption }
    note lx lay "x"
    cases "(x:num) = y"
    { have xy "x = (y:num)" { assumption }
      rewrite [xy, update_at, update_next]; simp }
    { have nsx "~S (x + 1)" { simp }
      have n1 "~(x = y + 1)" { intro; unfold_at sx [h7]; absurd }
      have n2 "~(x + 1 = y)" { intro; unfold_at nsx [h7]; absurd }
      have n3 "~(x + 1 = y + 1)" { intro; have t "x = (y:num)" { arith }; absurd }
      note f1 update_same "UPDATE r y v" "y + 1" "n" "x"
      note f2 update_same "r" "y" "v" "x"
      note f3 update_same "UPDATE r y v" "y + 1" "n" "x + 1"
      note f4 update_same "r" "y" "v" "x + 1"
      note f5 update_same "l" "y" "n" "x"
      note f6 update_same "g" "y" "v" "x"
      rewrite [f1, f2, f3, f4, f5, f6]; apply h4; assumption } }
qed

theorem bcomp_run: !S b s l g f R W p r z w h.
  bfits b 10 S /\ bmem b R s l g h /\ agree S r s l g /\ installed (bcomp b 10) f p /\
  p + size (bcomp b 10) < WORD ==>
  ?k z1 w1. reaches f R W (Mach r z w p h) (Mach k z1 w1 (p + size (bcomp b 10)) h) /\
    k 10 = (if bval b s l (view g h) then 1 else 0) /\ agree S k s l g /\ saved k r
proof
  intro
  obtain "?k z1 w1. reaches f R W (Mach r z w p h) (Mach k z1 w1 (p + size (bcomp b 10)) h) /\ k 10 = (if bval b s l (view g h) then 1 else 0) /\ same 10 k r"
    { apply bcomp_correct "b" "10" "S" >> assumption | arith }
  exists "k" "z1" "w1"; conjs
  { assumption }
  { assumption }
  { apply same_agree "S" "k" "r" >> assumption }
  { apply same_saved; assumption }
qed

theorem one_ne: (1 = 0) <=> F
proof simp qed

theorem zero_eq: (0 = 0) <=> T
proof simp qed

theorem scalar_small: !S x. scalar S x ==> x < 10
proof intro; unfold_at h1 [scalar_def]; assumption qed

theorem acomp_two: !S a b d s l g f R W p q r z c h.
  afits a 10 S /\ afits b 11 S /\ amem a R s l g h /\ amem b R s l g h /\ agree S r s l g /\
  installed (app (acomp a 10) (app (acomp b 11) d)) f p /\
  q = p + (size (acomp a 10) + size (acomp b 11)) /\ q < WORD ==>
  ?k. reaches f R W (Mach r z c p h) (Mach k z c q h) /\ k 10 = aval a s l (view g h) /\
    k 11 = aval b s l (view g h) /\ same 10 k r /\ installed d f q
proof
  have nine "10 + 1 = 11" { simp }
  intro
  note t acomp_pair "S" "a" "b" "d" "10"
  unfold_at t [nine]
  apply h9 >> assumption
qed

theorem ccomp_correct: !R W c s l b m s1 l1 b1 m1. mexec R W c s l b m s1 l1 b1 m1 ==>
  !S f p q r z w.
  cfits c S /\ agree S r s l b /\ installed (ccomp c) f p /\
  q = p + size (ccomp c) /\ q < WORD ==>
  ?k z1 w1. reaches f R W (Mach r z w p m) (Mach k z1 w1 q m1) /\
    agree S k s1 l1 b1 /\ saved k r
proof
  apply mexec_induct
  { intro
    unfold_at h4 [ccomp_def, size_def]
    exists "r" "z" "w"; conjs
    { have e "q = p" { arith }
      rewrite [e]; apply reaches_rule1 }
    { assumption }
    { unfold [saved_def]; intro; simp } }
  { intro
    unfold_at h2 [cfits_def]
    unfold_at h4 [ccomp_def, installed_app, installed_def]
    unfold_at h5 [ccomp_def, size_app, size_def]
    obtain "?k. reaches f R W (Mach r z w p m) (Mach k z w (p + size (acomp e 10)) m) /\ k 10 = aval e s l (view b m) /\ same 10 k r"
      { apply acomp_correct "e" "10" "S" >> assumption | arith }
    have i1 "f (p + size (acomp e 10)) = Mov x 10" { assumption }
    have w1 "WADD (p + size (acomp e 10)) 4 = q" { apply wadd_small { arith } { assumption } }
    have v "k 10 = aval e s l (view b m)" { assumption }
    exists "UPDATE k x (aval e s l (view b m))" "z" "w"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z w p m" "Mach k z w (p + size (acomp e 10)) m" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w1, v]
      apply reaches_rule1 }
    { apply agree_update { assumption } { apply same_agree "S" "k" "r" >> assumption } }
    { apply saved_trans "UPDATE k x (aval e s l (view b m))" "k" "r"
      { apply saved_update; apply scalar_small "S"; assumption } { apply same_saved; assumption } } }
  { intro
    unfold_at h5 [cfits_def]
    unfold_at h7 [ccomp_def]
    unfold_at h8 [ccomp_def, size_app, size_def]
    obtain "?k. reaches f R W (Mach r z w p m) (Mach k z w (p + (size (acomp i 10) + size (acomp e 11))) m) /\ k 10 = aval i s l (view b m) /\ k 11 = aval e s l (view b m) /\ same 10 k r /\ installed (Cons (Strb 11 x 10) Nil) f (p + (size (acomp i 10) + size (acomp e 11)))"
      { apply acomp_two "S" "i" "e" >> assumption | arith }
    have code "installed (Cons (Strb 11 x 10) Nil) f (p + (size (acomp i 10) + size (acomp e 11)))" { assumption }
    have i1 "f (p + (size (acomp i 10) + size (acomp e 11))) = Strb 11 x 10" { unfold_at code [installed_def]; assumption }
    have w1 "WADD (p + (size (acomp i 10) + size (acomp e 11))) 4 = q" { apply wadd_small { arith } { assumption } }
    have v8 "k 10 = aval i s l (view b m)" { assumption }
    have v9 "k 11 = aval e s l (view b m)" { assumption }
    have ag "agree S k s l b" { apply same_agree "S" "k" "r" >> assumption }
    note sl agree_slice "S" "k" "s" "l" "b" "x"
    have bx "k x = b x" { simp }
    have ad "WADD (b x) (aval i s l (view b m)) = b x + aval i s l (view b m)" { apply wadd_small { simp } { assumption } }
    have ok "W (b x + aval i s l (view b m)) <=> T" { simp }
    exists "k" "z" "w"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z w p m" "Mach k z w (p + (size (acomp i 10) + size (acomp e 11))) m" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w1, v8, v9, bx, ad, ok, cond_true]
      apply reaches_rule1 }
    { assumption }
    { apply same_saved; assumption } }
  { intro
    unfold_at h3 [cfits_def]
    unfold_at h5 [ccomp_def, installed_app]
    unfold_at h6 [ccomp_def, size_app]
    obtain "?k z1 w1. reaches f R W (Mach r z w p m) (Mach k z1 w1 (p + size (ccomp c)) m1) /\ agree S k s1 l1 b1 /\ saved k r"
      { apply h1 "S" >> assumption | arith }
    obtain "?n z2 w2. reaches f R W (Mach k z1 w1 (p + size (ccomp c)) m1) (Mach n z2 w2 q m2) /\ agree S n s2 l2 b2 /\ saved n k"
      { apply h2 "S" >> assumption | arith }
    exists "n" "z2" "w2"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z w p m" "Mach k z1 w1 (p + size (ccomp c)) m1" >> assumption }
    { assumption }
    { apply saved_trans "n" "k" "r" >> assumption } }
  { intro
    unfold_at h4 [cfits_def]
    unfold_at h6 [ccomp_def, installed_app, installed_def]
    unfold_at h7 [ccomp_def, size_app, size_def]
    obtain "?k z1 w1. reaches f R W (Mach r z w p m) (Mach k z1 w1 (p + size (bcomp g 10)) m) /\ k 10 = (if bval g s l (view b m) then 1 else 0) /\ agree S k s l b /\ saved k r"
      { apply bcomp_run "S" >> assumption | arith }
    have i1 "f (p + size (bcomp g 10)) = Cbz 10 (8 + size (ccomp c))" { assumption }
    have v "k 10 = 1" { have t "k 10 = (if bval g s l (view b m) then 1 else 0)" { assumption }; rewrite [t]; simp }
    have i2 "f (p + size (bcomp g 10) + 4 + size (ccomp c)) = Branch (4 + size (ccomp d))" { assumption }
    have w1 "WADD (p + size (bcomp g 10)) 4 = p + size (bcomp g 10) + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (p + size (bcomp g 10) + 4 + size (ccomp c)) (4 + size (ccomp d)) = q" { apply wadd_small { arith } { assumption } }
    obtain "?n z2 w2. reaches f R W (Mach k z1 w1 (p + size (bcomp g 10) + 4) m) (Mach n z2 w2 (p + size (bcomp g 10) + 4 + size (ccomp c)) m1) /\ agree S n s1 l1 b1 /\ saved n k"
      { apply h3 "S" >> assumption | arith }
    exists "n" "z2" "w2"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z w p m" "Mach k z1 w1 (p + size (bcomp g 10)) m" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, v, one_ne, cond_false, w1]
      apply reaches_trans "f" "R" "W" "Mach k z1 w1 (p + size (bcomp g 10) + 4) m" "Mach n z2 w2 (p + size (bcomp g 10) + 4 + size (ccomp c)) m1" { assumption }
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2]
      apply reaches_rule1 }
    { assumption }
    { apply saved_trans "n" "k" "r" >> assumption } }
  { intro
    unfold_at h4 [cfits_def]
    unfold_at h6 [ccomp_def, installed_app, installed_def]
    unfold_at h7 [ccomp_def, size_app, size_def]
    obtain "?k z1 w1. reaches f R W (Mach r z w p m) (Mach k z1 w1 (p + size (bcomp g 10)) m) /\ k 10 = (if bval g s l (view b m) then 1 else 0) /\ agree S k s l b /\ saved k r"
      { apply bcomp_run "S" >> assumption | arith }
    have i1 "f (p + size (bcomp g 10)) = Cbz 10 (8 + size (ccomp c))" { assumption }
    have v "k 10 = 0" { have t "k 10 = (if bval g s l (view b m) then 1 else 0)" { assumption }; rewrite [t]; simp }
    have w1 "WADD (p + size (bcomp g 10)) (8 + size (ccomp c)) = p + size (bcomp g 10) + 4 + size (ccomp c) + 4" { apply wadd_small { arith } { arith } }
    obtain "?n z2 w2. reaches f R W (Mach k z1 w1 (p + size (bcomp g 10) + 4 + size (ccomp c) + 4) m) (Mach n z2 w2 q m1) /\ agree S n s1 l1 b1 /\ saved n k"
      { apply h3 "S" >> assumption | arith }
    exists "n" "z2" "w2"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z w p m" "Mach k z1 w1 (p + size (bcomp g 10)) m" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, v, zero_eq, cond_true, w1]
      assumption }
    { assumption }
    { apply saved_trans "n" "k" "r" >> assumption } }
  { intro
    unfold_at h3 [cfits_def]
    unfold_at h5 [ccomp_def, installed_app, installed_def]
    unfold_at h6 [ccomp_def, size_app, size_def]
    obtain "?k z1 w1. reaches f R W (Mach r z w p m) (Mach k z1 w1 (p + size (bcomp g 10)) m) /\ k 10 = (if bval g s l (view b m) then 1 else 0) /\ agree S k s l b /\ saved k r"
      { apply bcomp_run "S" >> assumption | arith }
    have i1 "f (p + size (bcomp g 10)) = Cbz 10 (8 + size (ccomp c))" { assumption }
    have v "k 10 = 0" { have t "k 10 = (if bval g s l (view b m) then 1 else 0)" { assumption }; rewrite [t]; simp }
    have w1 "WADD (p + size (bcomp g 10)) (8 + size (ccomp c)) = q" { apply wadd_small { arith } { assumption } }
    exists "k" "z1" "w1"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z w p m" "Mach k z1 w1 (p + size (bcomp g 10)) m" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, v, zero_eq, cond_true, w1]
      apply reaches_rule1 }
    { assumption }
    { assumption } }
  { intro
    have fits "cfits (While g inv v c) S" { assumption }
    have inst "installed (ccomp (While g inv v c)) f p" { assumption }
    have len "q = p + size (ccomp (While g inv v c))" { assumption }
    unfold_at h5 [cfits_def]
    unfold_at h7 [ccomp_def, installed_app, installed_def]
    unfold_at h8 [ccomp_def, size_app, size_def]
    obtain "?k z1 w1. reaches f R W (Mach r z w p m) (Mach k z1 w1 (p + size (bcomp g 10)) m) /\ k 10 = (if bval g s l (view b m) then 1 else 0) /\ agree S k s l b /\ saved k r"
      { apply bcomp_run "S" >> assumption | arith }
    have i1 "f (p + size (bcomp g 10)) = Cbz 10 (8 + size (ccomp c))" { assumption }
    have one "k 10 = 1" { have t "k 10 = (if bval g s l (view b m) then 1 else 0)" { assumption }; rewrite [t]; simp }
    have i2 "f (p + size (bcomp g 10) + 4 + size (ccomp c)) = Branch (BACK (size (bcomp g 10) + 4 + size (ccomp c)))" { assumption }
    have w1 "WADD (p + size (bcomp g 10)) 4 = p + size (bcomp g 10) + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (p + size (bcomp g 10) + 4 + size (ccomp c)) (BACK (size (bcomp g 10) + 4 + size (ccomp c))) = p" { apply wadd_back >> arith }
    obtain "?n z2 w2. reaches f R W (Mach k z1 w1 (p + size (bcomp g 10) + 4) m) (Mach n z2 w2 (p + size (bcomp g 10) + 4 + size (ccomp c)) m1) /\ agree S n s1 l1 b1 /\ saved n k"
      { apply h3 "S" >> assumption | arith }
    obtain "?o z3 w3. reaches f R W (Mach n z2 w2 p m1) (Mach o z3 w3 q m2) /\ agree S o s2 l2 b2 /\ saved o n"
      { apply h4 "S" >> assumption }
    exists "o" "z3" "w3"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z w p m" "Mach k z1 w1 (p + size (bcomp g 10)) m" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, one, one_ne, cond_false, w1]
      apply reaches_trans "f" "R" "W" "Mach k z1 w1 (p + size (bcomp g 10) + 4) m" "Mach n z2 w2 (p + size (bcomp g 10) + 4 + size (ccomp c)) m1" { assumption }
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2]
      assumption }
    { assumption }
    { apply saved_trans "o" "n" "r" { assumption }
      { apply saved_trans "n" "k" "r" >> assumption } } }
  { intro
    unfold_at h5 [cfits_def]
    unfold_at h7 [ccomp_def]
    unfold_at h8 [ccomp_def, size_app, size_def]
    obtain "?k. reaches f R W (Mach r z w p m) (Mach k z w (p + (size (acomp e 10) + size (acomp n 11))) m) /\ k 10 = aval e s l (view b m) /\ k 11 = aval n s l (view b m) /\ same 10 k r /\ installed (Cons (Add y x 10) (Cons (Mov (y + 1) 11) (ccomp c))) f (p + (size (acomp e 10) + size (acomp n 11)))"
      { apply acomp_two "S" "e" "n" >> assumption | arith }
    have code "installed (Cons (Add y x 10) (Cons (Mov (y + 1) 11) (ccomp c))) f (p + (size (acomp e 10) + size (acomp n 11)))" { assumption }
    unfold_at code [installed_def]
    have i1 "f (p + (size (acomp e 10) + size (acomp n 11))) = Add y x 10" { assumption }
    have i2 "f (p + (size (acomp e 10) + size (acomp n 11)) + 4) = Mov (y + 1) 11" { assumption }
    have w1 "WADD (p + (size (acomp e 10) + size (acomp n 11))) 4 = p + (size (acomp e 10) + size (acomp n 11)) + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (p + (size (acomp e 10) + size (acomp n 11)) + 4) 4 = p + (size (acomp e 10) + size (acomp n 11)) + 4 + 4" { apply wadd_small { simp } { arith } }
    have v8 "k 10 = aval e s l (view b m)" { assumption }
    have v9 "k 11 = aval n s l (view b m)" { assumption }
    have ag "agree S k s l b" { apply same_agree "S" "k" "r" >> assumption }
    note sl agree_slice "S" "k" "s" "l" "b" "x"
    note sy agree_slice "S" "k" "s" "l" "b" "y"
    have bx "k x = b x" { simp }
    have ad "WADD (b x) (aval e s l (view b m)) = b x + aval e s l (view b m)" { apply wadd_small { simp } { assumption } }
    have nine "~(11 = (y:num))" { intro; arith }
    note f9 update_same "k" "y" "b x + aval e s l (view b m)" "11"
    have ag2 "agree S (UPDATE (UPDATE k y (b x + aval e s l (view b m))) (y + 1) (aval n s l (view b m))) s (UPDATE l y (aval n s l (view b m))) (UPDATE b y (b x + aval e s l (view b m)))"
      { apply agree_borrow >> assumption }
    obtain "?o z1 u1. reaches f R W (Mach (UPDATE (UPDATE k y (b x + aval e s l (view b m))) (y + 1) (aval n s l (view b m))) z w (p + (size (acomp e 10) + size (acomp n 11)) + 4 + 4) m) (Mach o z1 u1 q m1) /\ agree S o s1 l1 b1 /\ saved o (UPDATE (UPDATE k y (b x + aval e s l (view b m))) (y + 1) (aval n s l (view b m)))"
      { apply h4 "S" >> assumption | arith }
    exists "o" "z1" "u1"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z w p m" "Mach k z w (p + (size (acomp e 10) + size (acomp n 11))) m" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w1, bx, v8, ad]
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, f9, v9]
      assumption }
    { assumption }
    { apply saved_trans "o" "UPDATE (UPDATE k y (b x + aval e s l (view b m))) (y + 1) (aval n s l (view b m))" "r" { assumption }
      { apply saved_trans "UPDATE (UPDATE k y (b x + aval e s l (view b m))) (y + 1) (aval n s l (view b m))" "UPDATE k y (b x + aval e s l (view b m))" "r" { apply saved_update; arith }
        { apply saved_trans "UPDATE k y (b x + aval e s l (view b m))" "k" "r" { apply saved_update; arith }
          { apply same_saved; assumption } } } } }
  { intro
    unfold_at h5 [cfits_def]
    unfold_at h7 [ccomp_def]
    unfold_at h8 [ccomp_def, size_app, size_def]
    obtain "?k. reaches f R W (Mach r z w p m) (Mach k z w (p + (size (acomp e 10) + size (acomp n 11))) m) /\ k 10 = aval e s l (view b m) /\ k 11 = aval n s l (view b m) /\ same 10 k r /\ installed (Cons (Add y x 10) (Cons (Mov (y + 1) 11) (ccomp c))) f (p + (size (acomp e 10) + size (acomp n 11)))"
      { apply acomp_two "S" "e" "n" >> assumption | arith }
    have code "installed (Cons (Add y x 10) (Cons (Mov (y + 1) 11) (ccomp c))) f (p + (size (acomp e 10) + size (acomp n 11)))" { assumption }
    unfold_at code [installed_def]
    have i1 "f (p + (size (acomp e 10) + size (acomp n 11))) = Add y x 10" { assumption }
    have i2 "f (p + (size (acomp e 10) + size (acomp n 11)) + 4) = Mov (y + 1) 11" { assumption }
    have w1 "WADD (p + (size (acomp e 10) + size (acomp n 11))) 4 = p + (size (acomp e 10) + size (acomp n 11)) + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (p + (size (acomp e 10) + size (acomp n 11)) + 4) 4 = p + (size (acomp e 10) + size (acomp n 11)) + 4 + 4" { apply wadd_small { simp } { arith } }
    have v8 "k 10 = aval e s l (view b m)" { assumption }
    have v9 "k 11 = aval n s l (view b m)" { assumption }
    have ag "agree S k s l b" { apply same_agree "S" "k" "r" >> assumption }
    note sl agree_slice "S" "k" "s" "l" "b" "x"
    note sy agree_slice "S" "k" "s" "l" "b" "y"
    have bx "k x = b x" { simp }
    have ad "WADD (b x) (aval e s l (view b m)) = b x + aval e s l (view b m)" { apply wadd_small { simp } { assumption } }
    have nine "~(11 = (y:num))" { intro; arith }
    note f9 update_same "k" "y" "b x + aval e s l (view b m)" "11"
    have ag2 "agree S (UPDATE (UPDATE k y (b x + aval e s l (view b m))) (y + 1) (aval n s l (view b m))) s (UPDATE l y (aval n s l (view b m))) (UPDATE b y (b x + aval e s l (view b m)))"
      { apply agree_borrow >> assumption }
    obtain "?o z1 u1. reaches f R W (Mach (UPDATE (UPDATE k y (b x + aval e s l (view b m))) (y + 1) (aval n s l (view b m))) z w (p + (size (acomp e 10) + size (acomp n 11)) + 4 + 4) m) (Mach o z1 u1 q m1) /\ agree S o s1 l1 b1 /\ saved o (UPDATE (UPDATE k y (b x + aval e s l (view b m))) (y + 1) (aval n s l (view b m)))"
      { apply h4 "S" >> assumption | arith }
    exists "o" "z1" "u1"; conjs
    { apply reaches_trans "f" "R" "W" "Mach r z w p m" "Mach k z w (p + (size (acomp e 10) + size (acomp n 11))) m" { assumption }
      apply reaches_rule2; rewrite [step_def, i1, go_def, w1, bx, v8, ad]
      apply reaches_rule2; rewrite [step_def, i2, go_def, w2, f9, v9]
      assumption }
    { assumption }
    { apply saved_trans "o" "UPDATE (UPDATE k y (b x + aval e s l (view b m))) (y + 1) (aval n s l (view b m))" "r" { assumption }
      { apply saved_trans "UPDATE (UPDATE k y (b x + aval e s l (view b m))) (y + 1) (aval n s l (view b m))" "UPDATE k y (b x + aval e s l (view b m))" "r" { apply saved_update; arith }
        { apply saved_trans "UPDATE k y (b x + aval e s l (view b m))" "k" "r" { apply saved_update; arith }
          { apply same_saved; assumption } } } } }
  { intro
    unfold_at h4 [ccomp_def, size_def]
    exists "r" "z" "w"; conjs
    { have e "q = p" { arith }
      rewrite [e]; apply reaches_rule1 }
    { assumption }
    { unfold [saved_def]; intro; simp } }
qed

define lens (r:num -> num) = \x. r (x + 1);

define layout (S:num -> bool) = !x. S x ==> x + 1 < 10 /\ ~S (x + 1);

theorem agree_start: !S r. layout S ==> agree S r r (lens r) r
proof
  intro; unfold_at h1 [layout_def]
  unfold [agree_def, lens_def]; conjs >> intro
  { apply h1; assumption }
  { simp }
  { simp }
qed

theorem compiled_total: !P c Q S E v.
  total P c Q /\ ccheck c E /\ cfits c S /\ layout S /\ scalar S v ==>
  !f R W p r z w h.
  P r (lens r) (view r h) /\ apart E (lens r) r /\ allowed R W E (lens r) r /\
  installed (app (ccomp c) (Cons (Mov 0 v) (Cons Ret Nil))) f p /\
  p + size (ccomp c) + 8 < WORD ==>
  ?k z1 w1 h1 s1 l1 a1. reaches f R W (Mach r z w p h) (Mach k z1 w1 (r 30) h1) /\
    Q s1 l1 a1 /\ k 0 = s1 v /\ saved k r /\
    (!x. ~(E x = Dead) ==> l1 x = r (x + 1)) /\
    (!x i. readable E x /\ i < r (x + 1) ==> a1 x i = h1 (r x + i)) /\
    (!q. ~owned E (lens r) r q ==> h1 q = h q)
proof
  intro
  unfold_at h1 [total_def]
  use h1 "r" "lens r" "view r h"
  have post "Q t k d" { apply h12; assumption }
  have eq "matches E (lens r) (view r h) r h" { unfold [matches_def, view_def]; intro; simp }
  note sound borrow_sound "c" "r" "lens r" "view r h" "t" "k" "d"
  obtain "?b1 h1. mexec R W c r (lens r) r h t k b1 h1 /\ matches E k d b1 h1 /\ kept E (lens r) r k b1 /\ (!q. ~owned E (lens r) r q ==> h1 q = h q)"
    { apply sound >> assumption }
  have start "agree S r r (lens r) r" { apply agree_start; assumption }
  unfold_at h9 [installed_app, installed_def]
  note correct ccomp_correct "R" "W" "c" "r" "lens r" "r" "h" "t" "k" "b1" "h1"
  obtain "?n z1 w1. reaches f R W (Mach r z w p h) (Mach n z1 w1 (p + size (ccomp c)) h1) /\ agree S n t k b1 /\ saved n r"
    { apply correct "S" >> assumption | arith }
  have i1 "f (p + size (ccomp c)) = Mov 0 v" { assumption }
  have i2 "f (p + size (ccomp c) + 4) = Ret" { assumption }
  have w1 "WADD (p + size (ccomp c)) 4 = p + size (ccomp c) + 4" { apply wadd_small { simp } { arith } }
  note out agree_var "S" "n" "t" "k" "b1" "v"
  have sn "saved n r" { assumption }
  have low "0 < 10" { simp }
  have up "saved (UPDATE n 0 (t v)) n" { apply saved_update; assumption }
  have all "saved (UPDATE n 0 (t v)) r" { apply saved_trans "UPDATE n 0 (t v)" "n" "r" >> assumption }
  have link "UPDATE n 0 (t v) 30 = r 30"
    { have a2 "saved (UPDATE n 0 (t v)) r" { assumption }
      have a3 "!y. 16 <= y ==> UPDATE n 0 (t v) y = r y" { unfold_at a2 [saved_def]; assumption }
      apply a3; arith }
  have keep "!x. ~(E x = Dead) ==> k x = r (x + 1) /\ b1 x = r x"
    { have a2 "kept E (lens r) r k b1" { assumption }; unfold_at a2 [kept_def, lens_def]; assumption }
  have same "!x i. readable E x /\ i < k x ==> d x i = h1 (b1 x + i)"
    { have a2 "matches E k d b1 h1" { assumption }; unfold_at a2 [matches_def]; assumption }
  exists "UPDATE n 0 (t v)" "z1" "w1" "h1" "t" "k" "d"; conjs
  { apply reaches_trans "f" "R" "W" "Mach r z w p h" "Mach n z1 w1 (p + size (ccomp c)) h1" { assumption }
    apply reaches_rule2; rewrite [step_def, i1, go_def, w1, out]
    apply reaches_rule2; rewrite [step_def, i2, go_def, link]
    apply reaches_rule1 }
  { assumption }
  { simp }
  { assumption }
  { intro; note e keep "x"; simp }
  { intro; note lv readable_live "E" "x"; note e keep "x"
    have li "i < k x" { rewrite [e]; assumption }
    note v1 same "x" "i"
    rewrite [v1, e] }
  { assumption }
qed
