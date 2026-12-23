datatype vinstr =
    Vldr num num num num
  | Vceq num num num
  | Vmin num num num
  | Vminv num num
  | Vmov num num
  | Vfadd num num num
  | Vfmul num num num
  | Vfmovd num num
  | Vfmovx num num
  | Vadd4 num num num
  | Veor num num num
  | Vshl4 num num num
  | Vsri4 num num num
  | Vext num num num num
  | Vinsh num num
  | Vmovh num num
  | Vand num num num
  | Vhi num num num
  | Vshrn num num;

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

define MINV (f:num -> num) =
  MIN (f 0) (MIN (f 1) (MIN (f 2) (MIN (f 3) (MIN (f 4) (MIN (f 5) (MIN (f 6) (MIN (f 7)
  (MIN (f 8) (MIN (f 9) (MIN (f 10) (MIN (f 11) (MIN (f 12) (MIN (f 13) (MIN (f 14)
  (f 15)))))))))))))));

define lanes (r:num -> num) n = slice r (64 + 16 * n);

define setv r d f = splice r (64 + 16 * d) 16 f;

define dget (r:num -> num) n =
  MOD (lanes r n 0) 256 + 256 * (MOD (lanes r n 1) 256 + 256 * (MOD (lanes r n 2) 256 + 256 * (MOD (lanes r n 3) 256 +
  256 * (MOD (lanes r n 4) 256 + 256 * (MOD (lanes r n 5) 256 + 256 * (MOD (lanes r n 6) 256 + 256 * MOD (lanes r n 7) 256))))));

define dput v i = if i < 8 then MOD (DIV v (pow2 (8 * i))) 256 else 0;

define vw4 (f:num -> num) j =
  MOD (f (4 * j)) 256 + 256 * (MOD (f (4 * j + 1)) 256 + 256 * (MOD (f (4 * j + 2)) 256 + 256 * MOD (f (4 * j + 3)) 256));

define vb4 v i = MOD (DIV v (pow2 (8 * MOD i 4))) 256;

define hget (r:num -> num) n =
  MOD (lanes r n 8) 256 + 256 * (MOD (lanes r n 9) 256 + 256 * (MOD (lanes r n 10) 256 + 256 * (MOD (lanes r n 11) 256 +
  256 * (MOD (lanes r n 12) 256 + 256 * (MOD (lanes r n 13) 256 + 256 * (MOD (lanes r n 14) 256 + 256 * MOD (lanes r n 15) 256))))));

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
    Mach (UPDATE r d (lanes r n 0)) z c (WADD p 4) h nf vf) /\
  (!d n m R r z c p h nf vf. vgo (Vfadd d n m) R r z c p h nf vf =
    Mach (setv r d (dput (fadd (dget r n) (dget r m)))) z c (WADD p 4) h nf vf) /\
  (!d n m R r z c p h nf vf. vgo (Vfmul d n m) R r z c p h nf vf =
    Mach (setv r d (dput (fmul (dget r n) (dget r m)))) z c (WADD p 4) h nf vf) /\
  (!d n R r z c p h nf vf. vgo (Vfmovd d n) R r z c p h nf vf =
    Mach (setv r d (dput (r n))) z c (WADD p 4) h nf vf) /\
  (!d n R r z c p h nf vf. vgo (Vfmovx d n) R r z c p h nf vf =
    Mach (UPDATE r d (dget r n)) z c (WADD p 4) h nf vf) /\
  (!d n m R r z c p h nf vf. vgo (Vadd4 d n m) R r z c p h nf vf =
    Mach (setv r d (\i. vb4 (MOD (vw4 (lanes r n) (DIV i 4) + vw4 (lanes r m) (DIV i 4)) 4294967296) i)) z c (WADD p 4) h nf vf) /\
  (!d n m R r z c p h nf vf. vgo (Veor d n m) R r z c p h nf vf =
    Mach (setv r d (\i. vb4 (BXOR (vw4 (lanes r n) (DIV i 4)) (vw4 (lanes r m) (DIV i 4))) i)) z c (WADD p 4) h nf vf) /\
  (!d n k R r z c p h nf vf. vgo (Vshl4 d n k) R r z c p h nf vf =
    Mach (setv r d (\i. vb4 (MOD (vw4 (lanes r n) (DIV i 4) * pow2 k) 4294967296) i)) z c (WADD p 4) h nf vf) /\
  (!d n k R r z c p h nf vf. vgo (Vsri4 d n k) R r z c p h nf vf =
    Mach (setv r d (\i. vb4 (pow2 k * DIV (vw4 (lanes r d) (DIV i 4)) (pow2 k) + DIV (vw4 (lanes r n) (DIV i 4)) (pow2 (DIFF 32 k))) i)) z c (WADD p 4) h nf vf) /\
  (!d n m k R r z c p h nf vf. vgo (Vext d n m k) R r z c p h nf vf =
    Mach (setv r d (\i. if i + k < 16 then MOD (lanes r n (i + k)) 256 else MOD (lanes r m (MOD (i + k) 16)) 256)) z c (WADD p 4) h nf vf) /\
  (!d n R r z c p h nf vf. vgo (Vinsh d n) R r z c p h nf vf =
    Mach (setv r d (\i. if i < 8 then lanes r d i else MOD (DIV (r n) (pow2 (8 * DIFF i 8))) 256)) z c (WADD p 4) h nf vf) /\
  (!d n R r z c p h nf vf. vgo (Vmovh d n) R r z c p h nf vf =
    Mach (UPDATE r d (hget r n)) z c (WADD p 4) h nf vf) /\
  (!d n m R r z c p h nf vf. vgo (Vand d n m) R r z c p h nf vf =
    Mach (setv r d (\i. vb4 (BAND (vw4 (lanes r n) (DIV i 4)) (vw4 (lanes r m) (DIV i 4))) i)) z c (WADD p 4) h nf vf) /\
  (!d n m R r z c p h nf vf. vgo (Vhi d n m) R r z c p h nf vf =
    Mach (setv r d (\i. if lanes r m i < lanes r n i then 255 else 0)) z c (WADD p 4) h nf vf) /\
  (!d n R r z c p h nf vf. vgo (Vshrn d n) R r z c p h nf vf =
    Mach (setv r d (\i. if i < 8 then MOD (DIV (MOD (lanes r n (2 * i)) 256 + 256 * MOD (lanes r n (2 * i + 1)) 256) 16) 256 else 0)) z c (WADD p 4) h nf vf);

theorem pow2_same: !a b. a = b ==> pow2 a = pow2 b
proof intro; rewrite [h1] qed

theorem pow2_grow: !d a. pow2 a <= pow2 (a + d)
proof
  apply num_induct
  { intro; simp []; arith }
  { intro; have s "a + SUC n = SUC (a + n)" { arith }; rewrite [s, pow2_suc]; have i "pow2 a <= pow2 (a + n)" { apply h1 }; arith }
qed

theorem pow2_mono: !a b. a <= b ==> pow2 a <= pow2 b
proof
  intro
  have e "?d. b = a + d" { exists "DIFF b a"; diffs; arith }
  cases e
  rewrite [h2]; apply pow2_grow
qed

theorem fbits_spec: !n. n < pow2 (fbits n) /\ (fbits n = 0 \/ pow2 (DIFF (fbits n) 1) <= n)
proof
  intro
  have ex "?k. n < pow2 k /\ (k = 0 \/ pow2 (DIFF k 1) <= n)" {
    have g "!n. ?k. n < pow2 k /\ (k = 0 \/ pow2 (DIFF k 1) <= n)" {
      apply num_induct
      { exists "0"; simp [] }
      { intro; cases h1
        have c "SUC n < pow2 k \/ SUC n = pow2 k" { arith }
        cases c
        { exists "k"; split { assumption } { cases h2 { left; assumption } { right; arith } } }
        { exists "SUC k"; split { rewrite [pow2_suc]; note pp pow2_pos "k"; arith } { right; have d "DIFF (SUC k) 1 = k" { diffs; arith }; rewrite [d]; arith } } } }
    apply g }
  cases ex
  unfold [fbits_def]
  use select_ax "\k. n < pow2 k /\ (k = 0 \/ pow2 (DIFF k 1) <= n)" "k"
  have e "n < pow2 k /\ (k = 0 \/ pow2 (DIFF k 1) <= n)" { split >> assumption }
  use h3
  split >> assumption
qed

theorem fbits_uniq: !n k. n < pow2 k /\ (k = 0 \/ pow2 (DIFF k 1) <= n) ==> fbits n = k
proof
  intro
  note s fbits_spec "n"
  cases s
  have a "~(fbits n < k)" {
    intro
    have kp "~(k = 0)" { arith }
    have le "fbits n <= DIFF k 1" { diffs; arith }
    have m "pow2 (fbits n) <= pow2 (DIFF k 1)" { apply pow2_mono; assumption }
    cases h2 { absurd } { arith } }
  have b "~(k < fbits n)" {
    intro
    have kp "~(fbits n = 0)" { arith }
    have le "k <= DIFF (fbits n) 1" { diffs; arith }
    have m "pow2 k <= pow2 (DIFF (fbits n) 1)" { apply pow2_mono; assumption }
    cases h4 { absurd } { arith } }
  arith
qed

theorem fbits_zero: fbits 0 = 0
proof apply fbits_uniq; simp [] qed

theorem fbits_num: !n. 0 < n ==> fbits n = SUC (fbits (DIV n 2))
proof
  intro
  note s fbits_spec "DIV n 2"
  cases s
  have dm "n = 2 * DIV n 2 + MOD n 2 /\ MOD n 2 < 2" { arith }
  cases dm
  have e "fbits n = SUC (fbits (DIV n 2))" {
    apply fbits_uniq
    { rewrite [pow2_suc]; arith }
    { right
      have d "DIFF (SUC (fbits (DIV n 2))) 1 = fbits (DIV n 2)" { diffs; arith }
      rewrite [d]
      have c "fbits (DIV n 2) = 0 \/ ~(fbits (DIV n 2) = 0)" { arith }
      cases c
      { rewrite [h6]; simp_at h2 [h6]; simp []; arith }
      { have big "pow2 (DIFF (fbits (DIV n 2)) 1) <= DIV n 2" { cases h3 { absurd } { assumption } }
        have su "fbits (DIV n 2) = SUC (DIFF (fbits (DIV n 2)) 1)" { diffs; arith }
        have pe "pow2 (SUC (DIFF (fbits (DIV n 2)) 1)) = 2 * pow2 (DIFF (fbits (DIV n 2)) 1)" { apply pow2_suc }
        have pf "pow2 (fbits (DIV n 2)) = pow2 (SUC (DIFF (fbits (DIV n 2)) 1))" { apply pow2_same; assumption }
        arith } } }
  assumption
qed

theorem dput_small: !v i. dput v i < 256
proof
  intro; unfold [dput_def]; cases "i < 8" { simp; arith } { simp }
qed

theorem dget_small: !r n. dget r n < WORD
proof
  intro; unfold [dget_def, WORD_def]; arith
qed

theorem hget_small: !r n. hget r n < WORD
proof
  intro; unfold [hget_def, WORD_def]; arith
qed

theorem vb4_small: !v i. vb4 v i < 256
proof
  intro; unfold [vb4_def]; arith
qed

theorem setv_other: !r d f y. y < 64 + 16 * d \/ 64 + 16 * d + 16 <= y ==> setv r d f y = r y
proof
  intro; unfold [setv_def, splice_def]
  have n "~(64 + 16 * d <= y /\ y < 64 + 16 * d + 16)" { cases h1 >> arith }
  simp [n]
qed

theorem setv_lane: !r d f i. i < 16 ==> lanes (setv r d f) d i = f i
proof
  intro; unfold [lanes_def, slice_def, setv_def, splice_def]
  have n "64 + 16 * d <= 64 + 16 * d + i /\ 64 + 16 * d + i < 64 + 16 * d + 16" { arith }
  have e "DIFF (64 + 16 * d + i) (64 + 16 * d) = i" { diffs; arith }
  simp [n, e]
qed

theorem dget_other: !r d f n. ~(n = d) ==> dget (setv r d f) n = dget r n
proof
  intro; unfold [dget_def, lanes_def, slice_def]
  have a "!i. i < 16 ==> setv r d f (64 + 16 * n + i) = r (64 + 16 * n + i)" { intro; apply setv_other; have c "n < d \/ d < n" { arith }; cases c { left; arith } { right; arith } }
  have a0 "setv r d f (64 + 16 * n + 0) = r (64 + 16 * n + 0)" { apply a; arith }
  have a1 "setv r d f (64 + 16 * n + 1) = r (64 + 16 * n + 1)" { apply a; arith }
  have a2 "setv r d f (64 + 16 * n + 2) = r (64 + 16 * n + 2)" { apply a; arith }
  have a3 "setv r d f (64 + 16 * n + 3) = r (64 + 16 * n + 3)" { apply a; arith }
  have a4 "setv r d f (64 + 16 * n + 4) = r (64 + 16 * n + 4)" { apply a; arith }
  have a5 "setv r d f (64 + 16 * n + 5) = r (64 + 16 * n + 5)" { apply a; arith }
  have a6 "setv r d f (64 + 16 * n + 6) = r (64 + 16 * n + 6)" { apply a; arith }
  have a7 "setv r d f (64 + 16 * n + 7) = r (64 + 16 * n + 7)" { apply a; arith }
  rewrite [a0, a1, a2, a3, a4, a5, a6, a7]
qed

theorem dget_dput: !r d v. v < WORD ==> dget (setv r d (dput v)) d = v
proof
  intro; unfold [dget_def]
  have l0 "lanes (setv r d (dput v)) d 0 = dput v 0" { apply setv_lane; arith }
  have l1 "lanes (setv r d (dput v)) d 1 = dput v 1" { apply setv_lane; arith }
  have l2 "lanes (setv r d (dput v)) d 2 = dput v 2" { apply setv_lane; arith }
  have l3 "lanes (setv r d (dput v)) d 3 = dput v 3" { apply setv_lane; arith }
  have l4 "lanes (setv r d (dput v)) d 4 = dput v 4" { apply setv_lane; arith }
  have l5 "lanes (setv r d (dput v)) d 5 = dput v 5" { apply setv_lane; arith }
  have l6 "lanes (setv r d (dput v)) d 6 = dput v 6" { apply setv_lane; arith }
  have l7 "lanes (setv r d (dput v)) d 7 = dput v 7" { apply setv_lane; arith }
  rewrite [l0, l1, l2, l3, l4, l5, l6, l7]
  simp [dput_def, pow2_num]
  unfold_at h1 [WORD_def]
  have e0 "DIV v 1 = v" { apply arith_div "v" "1" "v" "0" >> arith }
  have e2 "DIV v 65536 = DIV (DIV v 256) 256" { apply arith_div "v" "65536" "DIV (DIV v 256) 256" "256 * MOD (DIV v 256) 256 + MOD v 256" >> arith }
  have e3 "DIV v 16777216 = DIV (DIV v 65536) 256" { apply arith_div "v" "16777216" "DIV (DIV v 65536) 256" "65536 * MOD (DIV v 65536) 256 + MOD v 65536" >> arith }
  have e4 "DIV v 4294967296 = DIV (DIV v 16777216) 256" { apply arith_div "v" "4294967296" "DIV (DIV v 16777216) 256" "16777216 * MOD (DIV v 16777216) 256 + MOD v 16777216" >> arith }
  have e5 "DIV v 1099511627776 = DIV (DIV v 4294967296) 256" { apply arith_div "v" "1099511627776" "DIV (DIV v 4294967296) 256" "4294967296 * MOD (DIV v 4294967296) 256 + MOD v 4294967296" >> arith }
  have e6 "DIV v 281474976710656 = DIV (DIV v 1099511627776) 256" { apply arith_div "v" "281474976710656" "DIV (DIV v 1099511627776) 256" "1099511627776 * MOD (DIV v 1099511627776) 256 + MOD v 1099511627776" >> arith }
  have e7 "DIV v 72057594037927936 = DIV (DIV v 281474976710656) 256" { apply arith_div "v" "72057594037927936" "DIV (DIV v 281474976710656) 256" "281474976710656 * MOD (DIV v 281474976710656) 256 + MOD v 281474976710656" >> arith }
  have top "DIV (DIV v 72057594037927936) 256 = 0" { apply arith_div "DIV v 72057594037927936" "256" "0" "DIV v 72057594037927936" >> arith }
  rewrite [e0]
  arith
qed
theorem fpk_le: !n p g. fpk n p g <= 9218868437227405312
proof
  intro; unfold [fpk_def, MIN_def]
  cases "n = 0" { simp }
  { simp; cases "fpex n p g * 4503599627370496 + fpq n p g (fpex n p g) <= 9218868437227405312" { simp; assumption } { simp } }
qed

theorem fquiet_small: !a. a < WORD ==> fquiet a < WORD
proof
  intro; unfold [fquiet_def]; unfold_at h1 [WORD_def]; unfold [WORD_def]
  cases "MOD (DIV a 2251799813685248) 2 = 1" { simp; assumption } { simp; arith }
qed

theorem fnans_small: !a b. a < WORD /\ b < WORD ==> fnans a b < WORD
proof
  intro; unfold [fnans_def]
  cases "fsnan a" { simp; apply fquiet_small; assumption }
  { simp; cases "fsnan b" { simp; apply fquiet_small; assumption } { simp; cases "fnan a" { simp; assumption } { simp; assumption } } }
qed

theorem fsign_small: !a. a < WORD ==> fsign a <= 1
proof intro; unfold [fsign_def]; unfold_at h1 [WORD_def]; arith qed

theorem fadd_small: !a b. a < WORD /\ b < WORD ==> fadd a b < WORD
proof
  intro; unfold [fadd_def]
  have w "9221120237041090560 < WORD /\ 0 < WORD" { simp [WORD_def] }
  have nn "fnans a b < WORD" { apply fnans_small >> assumption }
  cases "fnan a" { simp; assumption }
  { cases "fnan b" { simp; assumption }
  { simp; cases "fexp a = 2047"
    { simp; cases "fexp b = 2047" { simp; cases "fsign a = fsign b" { simp; assumption } { simp; arith } } { simp; assumption } }
    { simp; cases "fexp b = 2047" { simp; assumption }
      { simp; cases "fsign a = fsign b"
        { simp; note s fsign_small "b"; note k fpk_le "fhi a b + flo a b" "fpos (fbig a b)" "60"; have s1 "fsign b <= 1" { apply s; assumption }; unfold [WORD_def]; arith }
        { simp; cases "fhi a b = flo a b" { simp; arith }
          { simp; note k fpk_le "DIFF (fhi a b) (flo a b)" "fpos (fbig a b)" "60"
            have s1 "fsign (fbig a b) <= 1" { unfold [fbig_def]; cases "fmag b <= fmag a" { simp; apply fsign_small; assumption } { simp; apply fsign_small; assumption } }
            unfold [WORD_def]; arith } } } } } }
qed

theorem fmul_small: !a b. a < WORD /\ b < WORD ==> fmul a b < WORD
proof
  intro; unfold [fmul_def]
  have w "9221120237041090560 < WORD" { simp [WORD_def] }
  have nn "fnans a b < WORD" { apply fnans_small >> assumption }
  have k "fpk (fman a * fman b) (fpos a + fpos b) 1074 <= 9218868437227405312" { apply fpk_le }
  have m "MOD (fsign a + fsign b) 2 < 2" { arith }
  cases "fnan a" { simp; assumption }
  { cases "fnan b" { simp; assumption }
  { simp; cases "fexp a = 2047"
    { simp; cases "fmag a = 0" { simp; assumption } { simp; cases "fmag b = 0" { simp; assumption } { simp; unfold [WORD_def]; arith } } }
    { simp; cases "fexp b = 2047"
      { simp; cases "fmag a = 0" { simp; assumption } { simp; cases "fmag b = 0" { simp; assumption } { simp; unfold [WORD_def]; arith } } }
      { simp; unfold [WORD_def]; arith } } } }
qed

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

theorem size_block: !i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 xs.
  size (Cons i0 (Cons i1 (Cons i2 (Cons i3 (Cons i4 (Cons i5 (Cons i6 (Cons i7 (Cons i8 (Cons i9 (Cons i10 (Cons i11 (Cons i12 (Cons i13 (Cons i14 (Cons i15 xs)))))))))))))))) = 64 + size xs
proof intro; simp [add_assoc]; arith qed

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

define Fmd d n = Vector (Vfmovd d n);

define Fmx d n = Vector (Vfmovx d n);

define Fad d n m = Vector (Vfadd d n m);

define Fml d n m = Vector (Vfmul d n m);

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
  (!x a k. acomp (Readq x a) k = app (acomp a k) (Cons (Ldrq k x k) Nil)) /\
  (!a b k. acomp (Fplus a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Fmd 0 k) (Cons (Fmd 1 (k + 1)) (Cons (Fad 0 0 1) (Cons (Fmx k 0) Nil)))))) /\
  (!a b k. acomp (Ftimes a b) k =
    app (acomp a k) (app (acomp b (k + 1)) (Cons (Fmd 0 k) (Cons (Fmd 1 (k + 1)) (Cons (Fml 0 0 1) (Cons (Fmx k 0) Nil))))));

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

define vquad a b c e = \i. vb4 (if i < 4 then a else if i < 8 then b else if i < 12 then c else e) i;

theorem vb4_word: !v. MOD (vb4 v 0) 256 + 256 * (MOD (vb4 v 1) 256 + 256 * (MOD (vb4 v 2) 256 + 256 * MOD (vb4 v 3) 256)) = MOD v 4294967296
proof
  intro; simp [vb4_def, pow2_num]; arith
qed

theorem vquad_word: !a b c e. vw4 (vquad a b c e) 0 = MOD a 4294967296 /\ vw4 (vquad a b c e) 1 = MOD b 4294967296 /\ vw4 (vquad a b c e) 2 = MOD c 4294967296 /\ vw4 (vquad a b c e) 3 = MOD e 4294967296
proof
  intro; simp [vw4_def, vquad_def, vb4_def, pow2_num]; conjs >> arith
qed

theorem setv_same: !(r:num -> num) d f g. (!i. i < 16 ==> f i = g i) ==> setv r d f = setv r d g
proof
  intro; unfold [setv_def, splice_def]; apply ext_eq; intro
  cases "64 + 16 * d <= x /\ x < 64 + 16 * d + 16"
  { have e "f (DIFF x (64 + 16 * d)) = g (DIFF x (64 + 16 * d))" { apply h1; note t diff_spec "x" "64 + 16 * d"; have u "x = 64 + 16 * d + DIFF x (64 + 16 * d)" { apply t; cases h2; assumption }; cases h2; arith }
    simp [e] }
  { simp [h2] }
qed

theorem vquad_lift: !(r:num -> num) d (F:num -> num). setv r d (\i. vb4 (F (DIV i 4)) i) = setv r d (vquad (F 0) (F 1) (F 2) (F 3))
proof
  intro; apply setv_same; intro; unfold [vquad_def]
  cases "i < 4" { have e "DIV i 4 = 0" { arith }; simp [h2, e] }
  { cases "i < 8" { have e "DIV i 4 = 1" { arith }; simp [h2, h3, e] }
    { cases "i < 12" { have e "DIV i 4 = 2" { arith }; simp [h2, h3, h4, e] }
      { have e "DIV i 4 = 3" { arith }; simp [h2, h3, h4, e] } } }
qed

theorem vadd_q: !(r:num -> num) d (f:num -> num) g. setv r d (\i. vb4 (MOD (vw4 f (DIV i 4) + vw4 g (DIV i 4)) 4294967296) i) =
  setv r d (vquad (MOD (vw4 f 0 + vw4 g 0) 4294967296) (MOD (vw4 f 1 + vw4 g 1) 4294967296) (MOD (vw4 f 2 + vw4 g 2) 4294967296) (MOD (vw4 f 3 + vw4 g 3) 4294967296))
proof
  intro; note t vquad_lift "r" "d" "\j. MOD (vw4 f j + vw4 g j) 4294967296"; simp_at t; assumption
qed

theorem veor_q: !(r:num -> num) d (f:num -> num) g. setv r d (\i. vb4 (BXOR (vw4 f (DIV i 4)) (vw4 g (DIV i 4))) i) =
  setv r d (vquad (BXOR (vw4 f 0) (vw4 g 0)) (BXOR (vw4 f 1) (vw4 g 1)) (BXOR (vw4 f 2) (vw4 g 2)) (BXOR (vw4 f 3) (vw4 g 3)))
proof
  intro; note t vquad_lift "r" "d" "\j. BXOR (vw4 f j) (vw4 g j)"; simp_at t; assumption
qed

theorem vshl_q: !(r:num -> num) d (f:num -> num) k. setv r d (\i. vb4 (MOD (vw4 f (DIV i 4) * pow2 k) 4294967296) i) =
  setv r d (vquad (MOD (vw4 f 0 * pow2 k) 4294967296) (MOD (vw4 f 1 * pow2 k) 4294967296) (MOD (vw4 f 2 * pow2 k) 4294967296) (MOD (vw4 f 3 * pow2 k) 4294967296))
proof
  intro; note t vquad_lift "r" "d" "\j. MOD (vw4 f j * pow2 k) 4294967296"; simp_at t; assumption
qed

theorem vsri_q: !(r:num -> num) d (f:num -> num) g k. setv r d (\i. vb4 (pow2 k * DIV (vw4 f (DIV i 4)) (pow2 k) + DIV (vw4 g (DIV i 4)) (pow2 (DIFF 32 k))) i) =
  setv r d (vquad (pow2 k * DIV (vw4 f 0) (pow2 k) + DIV (vw4 g 0) (pow2 (DIFF 32 k))) (pow2 k * DIV (vw4 f 1) (pow2 k) + DIV (vw4 g 1) (pow2 (DIFF 32 k))) (pow2 k * DIV (vw4 f 2) (pow2 k) + DIV (vw4 g 2) (pow2 (DIFF 32 k))) (pow2 k * DIV (vw4 f 3) (pow2 k) + DIV (vw4 g 3) (pow2 (DIFF 32 k))))
proof
  intro; note t vquad_lift "r" "d" "\j. pow2 k * DIV (vw4 f j) (pow2 k) + DIV (vw4 g j) (pow2 (DIFF 32 k))"; simp_at t; assumption
qed

theorem vext4_q: !(r:num -> num) d (f:num -> num). setv r d (\i. if i + 4 < 16 then MOD (f (i + 4)) 256 else MOD (f (MOD (i + 4) 16)) 256) =
  setv r d (vquad (vw4 f 1) (vw4 f 2) (vw4 f 3) (vw4 f 0))
proof
  intro; apply setv_same; intro
  cases "i < 8" { cases "i < 4" { cases "i < 2" { cases "i < 1" { have e "i = 0" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 1" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 3" { have e "i = 2" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 3" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } { cases "i < 6" { cases "i < 5" { have e "i = 4" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 5" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 7" { have e "i = 6" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 7" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } } { cases "i < 12" { cases "i < 10" { cases "i < 9" { have e "i = 8" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 9" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 11" { have e "i = 10" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 11" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } { cases "i < 14" { cases "i < 13" { have e "i = 12" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 13" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 15" { have e "i = 14" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 15" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } }
qed

theorem vext8_q: !(r:num -> num) d (f:num -> num). setv r d (\i. if i + 8 < 16 then MOD (f (i + 8)) 256 else MOD (f (MOD (i + 8) 16)) 256) =
  setv r d (vquad (vw4 f 2) (vw4 f 3) (vw4 f 0) (vw4 f 1))
proof
  intro; apply setv_same; intro
  cases "i < 8" { cases "i < 4" { cases "i < 2" { cases "i < 1" { have e "i = 0" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 1" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 3" { have e "i = 2" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 3" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } { cases "i < 6" { cases "i < 5" { have e "i = 4" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 5" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 7" { have e "i = 6" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 7" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } } { cases "i < 12" { cases "i < 10" { cases "i < 9" { have e "i = 8" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 9" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 11" { have e "i = 10" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 11" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } { cases "i < 14" { cases "i < 13" { have e "i = 12" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 13" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 15" { have e "i = 14" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 15" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } }
qed

theorem vext12_q: !(r:num -> num) d (f:num -> num). setv r d (\i. if i + 12 < 16 then MOD (f (i + 12)) 256 else MOD (f (MOD (i + 12) 16)) 256) =
  setv r d (vquad (vw4 f 3) (vw4 f 0) (vw4 f 1) (vw4 f 2))
proof
  intro; apply setv_same; intro
  cases "i < 8" { cases "i < 4" { cases "i < 2" { cases "i < 1" { have e "i = 0" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 1" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 3" { have e "i = 2" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 3" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } { cases "i < 6" { cases "i < 5" { have e "i = 4" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 5" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 7" { have e "i = 6" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 7" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } } { cases "i < 12" { cases "i < 10" { cases "i < 9" { have e "i = 8" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 9" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 11" { have e "i = 10" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 11" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } { cases "i < 14" { cases "i < 13" { have e "i = 12" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 13" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } { cases "i < 15" { have e "i = 14" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } { have e "i = 15" { arith }; rewrite [e]; simp [vquad_def, vb4_def, vw4_def, pow2_num]; arith } } } }
qed

theorem vw4_same: !(r:num -> num) d a b c e. vw4 (lanes (setv r d (vquad a b c e)) d) 0 = MOD a 4294967296 /\ vw4 (lanes (setv r d (vquad a b c e)) d) 1 = MOD b 4294967296 /\ vw4 (lanes (setv r d (vquad a b c e)) d) 2 = MOD c 4294967296 /\ vw4 (lanes (setv r d (vquad a b c e)) d) 3 = MOD e 4294967296
proof
  intro
  have l "!i. i < 16 ==> lanes (setv r d (vquad a b c e)) d i = vquad a b c e i" { intro; apply setv_lane; assumption }
  note t vquad_word "a" "b" "c" "e"
  unfold_at t [vw4_def]; unfold [vw4_def]
  have l0 "lanes (setv r d (vquad a b c e)) d 0 = vquad a b c e 0" { apply l; arith }
  have l1 "lanes (setv r d (vquad a b c e)) d 1 = vquad a b c e 1" { apply l; arith }
  have l2 "lanes (setv r d (vquad a b c e)) d 2 = vquad a b c e 2" { apply l; arith }
  have l3 "lanes (setv r d (vquad a b c e)) d 3 = vquad a b c e 3" { apply l; arith }
  have l4 "lanes (setv r d (vquad a b c e)) d 4 = vquad a b c e 4" { apply l; arith }
  have l5 "lanes (setv r d (vquad a b c e)) d 5 = vquad a b c e 5" { apply l; arith }
  have l6 "lanes (setv r d (vquad a b c e)) d 6 = vquad a b c e 6" { apply l; arith }
  have l7 "lanes (setv r d (vquad a b c e)) d 7 = vquad a b c e 7" { apply l; arith }
  have l8 "lanes (setv r d (vquad a b c e)) d 8 = vquad a b c e 8" { apply l; arith }
  have l9 "lanes (setv r d (vquad a b c e)) d 9 = vquad a b c e 9" { apply l; arith }
  have l10 "lanes (setv r d (vquad a b c e)) d 10 = vquad a b c e 10" { apply l; arith }
  have l11 "lanes (setv r d (vquad a b c e)) d 11 = vquad a b c e 11" { apply l; arith }
  have l12 "lanes (setv r d (vquad a b c e)) d 12 = vquad a b c e 12" { apply l; arith }
  have l13 "lanes (setv r d (vquad a b c e)) d 13 = vquad a b c e 13" { apply l; arith }
  have l14 "lanes (setv r d (vquad a b c e)) d 14 = vquad a b c e 14" { apply l; arith }
  have l15 "lanes (setv r d (vquad a b c e)) d 15 = vquad a b c e 15" { apply l; arith }
  simp [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15]; assumption
qed

theorem vw4_other: !(r:num -> num) d f n j. ~(n = d) ==> j < 4 ==> vw4 (lanes (setv r d f) n) j = vw4 (lanes r n) j
proof
  intro; unfold [vw4_def, lanes_def, slice_def]
  have a "!i. i < 16 ==> setv r d f (64 + 16 * n + i) = r (64 + 16 * n + i)" { intro; apply setv_other; have c "n < d \/ d < n" { arith }; cases c { left; arith } { right; arith } }
  have a0 "setv r d f (64 + 16 * n + 4 * j) = r (64 + 16 * n + 4 * j)" { apply a; arith }
  have a1 "setv r d f (64 + 16 * n + (4 * j + 1)) = r (64 + 16 * n + (4 * j + 1))" { apply a; arith }
  have a2 "setv r d f (64 + 16 * n + (4 * j + 2)) = r (64 + 16 * n + (4 * j + 2))" { apply a; arith }
  have a3 "setv r d f (64 + 16 * n + (4 * j + 3)) = r (64 + 16 * n + (4 * j + 3))" { apply a; arith }
  rewrite [a0, a1, a2, a3]
qed

theorem vw4_upd: !(r:num -> num) x v n j. x < 64 ==> vw4 (lanes (UPDATE r x v) n) j = vw4 (lanes r n) j
proof
  intro; unfold [vw4_def, lanes_def, slice_def, UPDATE_def]
  have a0 "~(64 + 16 * n + 4 * j = x)" { arith }
  have a1 "~(64 + 16 * n + (4 * j + 1) = x)" { arith }
  have a2 "~(64 + 16 * n + (4 * j + 2) = x)" { arith }
  have a3 "~(64 + 16 * n + (4 * j + 3) = x)" { arith }
  simp [a0, a1, a2, a3]
qed

theorem mod_mod32: !x. MOD (MOD x 4294967296) 4294967296 = MOD x 4294967296
proof intro; arith qed

theorem setv_low: !(r:num -> num) d f y. y < 64 ==> setv r d f y = r y
proof intro; apply setv_other; left; arith qed

theorem setv_setv: !(r:num -> num) d f g. setv (setv r d f) d g = setv r d g
proof
  intro; unfold [setv_def, splice_def]; apply ext_eq; intro
  cases "64 + 16 * d <= x /\ x < 64 + 16 * d + 16" { simp [h1] } { simp [h1] }
qed

theorem vins_q: !(r:num -> num) d x y. setv (setv r d (dput x)) d (\i. if i < 8 then lanes (setv r d (dput x)) d i else MOD (DIV y (pow2 (8 * DIFF i 8))) 256) = setv r d (vquad x (DIV x 4294967296) y (DIV y 4294967296))
proof
  intro; rewrite [setv_setv]; apply setv_same; intro
  have l "!j. j < 16 ==> lanes (setv r d (dput x)) d j = dput x j" { intro; apply setv_lane; assumption }
  have li "lanes (setv r d (dput x)) d i = dput x i" { apply l; assumption }
  rewrite [li]
  cases "i < 8" { cases "i < 4" { cases "i < 2" { cases "i < 1" { have e "i = 0" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } { have e "i = 1" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } } { cases "i < 3" { have e "i = 2" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } { have e "i = 3" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } } } { cases "i < 6" { cases "i < 5" { have e "i = 4" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } { have e "i = 5" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } } { cases "i < 7" { have e "i = 6" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } { have e "i = 7" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } } } } { cases "i < 12" { cases "i < 10" { cases "i < 9" { have e "i = 8" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } { have e "i = 9" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } } { cases "i < 11" { have e "i = 10" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } { have e "i = 11" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } } } { cases "i < 14" { cases "i < 13" { have e "i = 12" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } { have e "i = 13" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } } { cases "i < 15" { have e "i = 14" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } { have e "i = 15" { arith }; rewrite [e]; simp [dput_def, vquad_def, vb4_def, pow2_num]; diffs; arith } } } }
qed

theorem bytes4: !v. MOD (MOD (DIV v 1) 256) 256 + 256 * (MOD (MOD (DIV v 256) 256) 256 + 256 * (MOD (MOD (DIV v 65536) 256) 256 + 256 * MOD (MOD (DIV v 16777216) 256) 256)) = MOD v 4294967296
proof intro; arith qed

theorem dget_q: !(r:num -> num) d a b c e. dget (setv r d (vquad a b c e)) d = MOD a 4294967296 + 4294967296 * MOD b 4294967296
proof
  intro
  have l "!i. i < 16 ==> lanes (setv r d (vquad a b c e)) d i = vquad a b c e i" { intro; apply setv_lane; assumption }
  unfold [dget_def]
  have l0 "lanes (setv r d (vquad a b c e)) d 0 = vquad a b c e 0" { apply l; arith }
  have l1 "lanes (setv r d (vquad a b c e)) d 1 = vquad a b c e 1" { apply l; arith }
  have l2 "lanes (setv r d (vquad a b c e)) d 2 = vquad a b c e 2" { apply l; arith }
  have l3 "lanes (setv r d (vquad a b c e)) d 3 = vquad a b c e 3" { apply l; arith }
  have l4 "lanes (setv r d (vquad a b c e)) d 4 = vquad a b c e 4" { apply l; arith }
  have l5 "lanes (setv r d (vquad a b c e)) d 5 = vquad a b c e 5" { apply l; arith }
  have l6 "lanes (setv r d (vquad a b c e)) d 6 = vquad a b c e 6" { apply l; arith }
  have l7 "lanes (setv r d (vquad a b c e)) d 7 = vquad a b c e 7" { apply l; arith }
  rewrite [l0, l1, l2, l3, l4, l5, l6, l7]; simp [vquad_def, vb4_def, pow2_num]
  note ha bytes4 "a"
  note hb bytes4 "b"
  arith
qed

theorem hget_q: !(r:num -> num) d a b c e. hget (setv r d (vquad a b c e)) d = MOD c 4294967296 + 4294967296 * MOD e 4294967296
proof
  intro
  have l "!i. i < 16 ==> lanes (setv r d (vquad a b c e)) d i = vquad a b c e i" { intro; apply setv_lane; assumption }
  unfold [hget_def]
  have l8 "lanes (setv r d (vquad a b c e)) d 8 = vquad a b c e 8" { apply l; arith }
  have l9 "lanes (setv r d (vquad a b c e)) d 9 = vquad a b c e 9" { apply l; arith }
  have l10 "lanes (setv r d (vquad a b c e)) d 10 = vquad a b c e 10" { apply l; arith }
  have l11 "lanes (setv r d (vquad a b c e)) d 11 = vquad a b c e 11" { apply l; arith }
  have l12 "lanes (setv r d (vquad a b c e)) d 12 = vquad a b c e 12" { apply l; arith }
  have l13 "lanes (setv r d (vquad a b c e)) d 13 = vquad a b c e 13" { apply l; arith }
  have l14 "lanes (setv r d (vquad a b c e)) d 14 = vquad a b c e 14" { apply l; arith }
  have l15 "lanes (setv r d (vquad a b c e)) d 15 = vquad a b c e 15" { apply l; arith }
  rewrite [l8, l9, l10, l11, l12, l13, l14, l15]; simp [vquad_def, vb4_def, pow2_num]
  note ha bytes4 "c"
  note hb bytes4 "e"
  arith
qed

theorem hget_other: !(r:num -> num) d f n. ~(n = d) ==> hget (setv r d f) n = hget r n
proof
  intro; unfold [hget_def, lanes_def, slice_def]
  have a "!i. i < 16 ==> setv r d f (64 + 16 * n + i) = r (64 + 16 * n + i)" { intro; apply setv_other; have c "n < d \/ d < n" { arith }; cases c { left; arith } { right; arith } }
  have a8 "setv r d f (64 + 16 * n + 8) = r (64 + 16 * n + 8)" { apply a; arith }
  have a9 "setv r d f (64 + 16 * n + 9) = r (64 + 16 * n + 9)" { apply a; arith }
  have a10 "setv r d f (64 + 16 * n + 10) = r (64 + 16 * n + 10)" { apply a; arith }
  have a11 "setv r d f (64 + 16 * n + 11) = r (64 + 16 * n + 11)" { apply a; arith }
  have a12 "setv r d f (64 + 16 * n + 12) = r (64 + 16 * n + 12)" { apply a; arith }
  have a13 "setv r d f (64 + 16 * n + 13) = r (64 + 16 * n + 13)" { apply a; arith }
  have a14 "setv r d f (64 + 16 * n + 14) = r (64 + 16 * n + 14)" { apply a; arith }
  have a15 "setv r d f (64 + 16 * n + 15) = r (64 + 16 * n + 15)" { apply a; arith }
  rewrite [a8, a9, a10, a11, a12, a13, a14, a15]
qed

theorem dget_upd: !(r:num -> num) x v n. x < 64 ==> dget (UPDATE r x v) n = dget r n
proof
  intro; unfold [dget_def, lanes_def, slice_def, UPDATE_def]
  have a0 "~(64 + 16 * n = x)" { arith }
  have a1 "~(64 + 16 * n + 1 = x)" { arith }
  have a2 "~(64 + 16 * n + 2 = x)" { arith }
  have a3 "~(64 + 16 * n + 3 = x)" { arith }
  have a4 "~(64 + 16 * n + 4 = x)" { arith }
  have a5 "~(64 + 16 * n + 5 = x)" { arith }
  have a6 "~(64 + 16 * n + 6 = x)" { arith }
  have a7 "~(64 + 16 * n + 7 = x)" { arith }
  simp [a0, a1, a2, a3, a4, a5, a6, a7]
qed

theorem hget_upd: !(r:num -> num) x v n. x < 64 ==> hget (UPDATE r x v) n = hget r n
proof
  intro; unfold [hget_def, lanes_def, slice_def, UPDATE_def]
  have a8 "~(64 + 16 * n + 8 = x)" { arith }
  have a9 "~(64 + 16 * n + 9 = x)" { arith }
  have a10 "~(64 + 16 * n + 10 = x)" { arith }
  have a11 "~(64 + 16 * n + 11 = x)" { arith }
  have a12 "~(64 + 16 * n + 12 = x)" { arith }
  have a13 "~(64 + 16 * n + 13 = x)" { arith }
  have a14 "~(64 + 16 * n + 14 = x)" { arith }
  have a15 "~(64 + 16 * n + 15 = x)" { arith }
  simp [a8, a9, a10, a11, a12, a13, a14, a15]
qed
