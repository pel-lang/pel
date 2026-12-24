theorem bitw_low: !f n a b. bitw f n (MOD a (pow2 n)) b = bitw f n a b
proof
  intro1; apply num_induct
  { intro; simp }
  { intro
    have two "0 < 2" { arith }
    note pos pow2_pos "n"
    note whole div_mod "a" "2"
    have size "pow2 (SUC n) = 2 * pow2 n" { apply pow2_suc }
    note half div_mod "DIV a 2" "pow2 n"
    note turn arith_mult_comm "DIV (DIV a 2) (pow2 n)" "2 * pow2 n"
    note group arith_mult_assoc "2" "pow2 n" "DIV (DIV a 2) (pow2 n)"
    have order "DIV (DIV a 2) (pow2 n) * (2 * pow2 n) = 2 * (pow2 n * DIV (DIV a 2) (pow2 n))" { rewrite [turn, group] }
    have form "MOD a (2 * pow2 n) = 2 * MOD (DIV a 2) (pow2 n) + MOD a 2"
    { apply arith_mod "a" "2 * pow2 n" "DIV (DIV a 2) (pow2 n)" "2 * MOD (DIV a 2) (pow2 n) + MOD a 2" { rewrite [order]; arith } { arith } }
    have low "MOD (2 * MOD (DIV a 2) (pow2 n) + MOD a 2) 2 = MOD a 2"
    { apply arith_mod "2 * MOD (DIV a 2) (pow2 n) + MOD a 2" "2" "MOD (DIV a 2) (pow2 n)" "MOD a 2" >> arith }
    have high "DIV (2 * MOD (DIV a 2) (pow2 n) + MOD a 2) 2 = MOD (DIV a 2) (pow2 n)"
    { apply arith_div "2 * MOD (DIV a 2) (pow2 n) + MOD a 2" "2" "MOD (DIV a 2) (pow2 n)" "MOD a 2" >> arith }
    note past h1 "DIV a 2" "DIV b 2"
    rewrite [size, form, bitw_suc, low, high, past] }
qed

theorem word_size: WORD = pow2 64
proof rewrite [pow2_64, WORD_def] qed

theorem bitw_split: !f k n a b. bitw f (k + n) a b = bitw f k a b + pow2 k * bitw f n (DIV a (pow2 k)) (DIV b (pow2 k))
proof
  intro1; apply num_induct
  { intro; have one "!x. DIV x 1 = x" { intro; arith }; have z "0 + n = n" { arith }; rewrite [z, pow2_zero, bitw_zero, one]; arith }
  { intro
    have s "SUC n + n' = SUC (n + n')" { arith }
    have past "bitw f (n + n') (DIV a 2) (DIV b 2) = bitw f n (DIV a 2) (DIV b 2) + pow2 n * bitw f n' (DIV (DIV a 2) (pow2 n)) (DIV (DIV b 2) (pow2 n))" { apply h1 }
    note pos pow2_pos "n"
    have two "!x. DIV (DIV x 2) (pow2 n) = DIV x (2 * pow2 n)" { intro; apply table_divide { arith } { assumption } }
    note group arith_mult_assoc "2" "pow2 n" "bitw f n' (DIV a (2 * pow2 n)) (DIV b (2 * pow2 n))"
    unfold_at past [two]
    rewrite [s, bitw_suc, h2, pow2_suc, arith_mult_add, group]; arith }
qed

theorem xor_range: !x y. x < 2 /\ y < 2 ==> xor_bit x y < 2
proof intro; have c "x = 0 \/ x = 1" { arith }; have d "y = 0 \/ y = 1" { arith }; cases c >> { cases d >> simp [xor_bit_def] } qed

theorem differ_none: !n a b. a < pow2 n ==> b < pow2 n ==> (bitw xor_bit n a b = 0 <=> a = b)
proof
  apply num_induct
  { intro; unfold_at h1 [pow2_zero]; unfold_at h2 [pow2_zero]; have a0 "a = 0" { arith }; have b0 "b = 0" { arith }; simp }
  { intro; unfold_at h2 [pow2_suc]; unfold_at h3 [pow2_suc]
    have two "0 < 2" { arith }
    note da div_mod "a" "2"; note db div_mod "b" "2"
    have past "bitw xor_bit n (DIV a 2) (DIV b 2) = 0 <=> DIV a 2 = DIV b 2" { apply h1 >> arith }
    have low "xor_bit (MOD a 2) (MOD b 2) = 0 <=> MOD a 2 = MOD b 2"
    { have c "MOD a 2 = 0 \/ MOD a 2 = 1" { arith }; have d "MOD b 2 = 0 \/ MOD b 2 = 1" { arith }; cases c >> { cases d >> simp [xor_bit_def] } }
    rewrite [bitw_suc]; split
    { intro; have p "bitw xor_bit n (DIV a 2) (DIV b 2) = 0" { arith }; have q "xor_bit (MOD a 2) (MOD b 2) = 0" { arith }; have pp "DIV a 2 = DIV b 2" { unfold_at p [past]; assumption }; have qq "MOD a 2 = MOD b 2" { unfold_at q [low]; assumption }; arith }
    { intro; have same "a = b" { assumption }; have p "bitw xor_bit n (DIV a 2) (DIV b 2) = 0" { rewrite [past]; rewrite [same] }; have q "xor_bit (MOD a 2) (MOD b 2) = 0" { rewrite [low]; rewrite [same] }; rewrite [p, q]; arith } }
qed

define differ x y = bitw xor_bit 8 x y;

theorem differ_zero: !x y. x < 256 ==> y < 256 ==> (differ x y = 0) = (x = y)
proof intro; unfold [differ_def]; apply differ_none >> { rewrite [pow2_8]; assumption } qed

theorem differ_low: !x y. differ x y = differ (MOD x 256) (MOD y 256)
proof
  intro; unfold [differ_def]
  note swap bitw_comm "xor_bit"
  have turn "!a b. bitw xor_bit 8 a b = bitw xor_bit 8 b a" { intro; apply swap; intro; unfold [xor_bit_def]; have s "x + y = y + x" { arith }; rewrite [s] }
  note one bitw_low "xor_bit" "8" "x" "MOD y 256"; unfold_at one [pow2_8]
  note two bitw_low "xor_bit" "8" "y" "x"; unfold_at two [pow2_8]
  note t1 turn "x" "MOD y 256"; note t2 turn "y" "x"
  arith
qed

theorem differ_part: !a b k m. k + (8 + m) = 64 ==> MOD (DIV (BXOR a b) (pow2 k)) 256 = differ (DIV a (pow2 k)) (DIV b (pow2 k))
proof
  intro; unfold [BXOR_def, differ_def]
  note one bitw_split "xor_bit" "k" "8 + m" "a" "b"; unfold_at one [h1]
  note two bitw_split "xor_bit" "8" "m" "DIV a (pow2 k)" "DIV b (pow2 k)"; unfold_at two [pow2_8]
  note wide bitw_width "xor_bit"
  have low "bitw xor_bit k a b < pow2 k" { apply wide; intro; apply xor_range; assumption }
  have byte "bitw xor_bit 8 (DIV a (pow2 k)) (DIV b (pow2 k)) < 256" { have w "bitw xor_bit 8 (DIV a (pow2 k)) (DIV b (pow2 k)) < pow2 8" { apply wide; intro; apply xor_range; assumption }; unfold_at w [pow2_8]; assumption }
  note turn arith_mult_comm "bitw xor_bit (8 + m) (DIV a (pow2 k)) (DIV b (pow2 k))" "pow2 k"
  have high "DIV (bitw xor_bit 64 a b) (pow2 k) = bitw xor_bit (8 + m) (DIV a (pow2 k)) (DIV b (pow2 k))"
  { apply arith_div "bitw xor_bit 64 a b" "pow2 k" "bitw xor_bit (8 + m) (DIV a (pow2 k)) (DIV b (pow2 k))" "bitw xor_bit k a b" >> arith }
  rewrite [high]
  apply arith_mod "bitw xor_bit (8 + m) (DIV a (pow2 k)) (DIV b (pow2 k))" "256" "bitw xor_bit m (DIV (DIV a (pow2 k)) 256) (DIV (DIV b (pow2 k)) 256)" "bitw xor_bit 8 (DIV a (pow2 k)) (DIV b (pow2 k))" >> arith
qed

theorem run_exists: ?g. (!(P:num -> bool). g 0 P = 0) /\
  (!n P. g (SUC n) P = if P 0 then 1 + g n (\i. P (i + 1)) else 0)
proof
  use num_rec "\(P:num -> bool). 0" "\(g:(num -> bool) -> num) (n:num) P. if P 0 then 1 + g (\i. P (i + 1)) else 0"
  exists "g"; split >> intro >> simp
qed

specify run_def run run_exists;

theorem run_most: !n (P:num -> bool). run n P <= n
proof
  apply num_induct
  { intro; rewrite [run_def]; arith }
  { intro; rewrite [run_def]; cases "(P:num -> bool) 0"
    { note t h1 "\(i:num). P (i + 1)"; simp [h2]; arith }
    { simp [h2]; arith } }
qed

theorem run_each: !n (P:num -> bool) j. j < run n P ==> P j
proof
  apply num_induct
  { intro; unfold_at h1 [run_def]; arith }
  { intro; cases "(P:num -> bool) 0"
    { cases "j = 0"
      { rewrite [h4]; assumption }
      { have yes "P 0 = T" { simp }
        unfold_at h2 [run_def, yes]
        have less "j < 1 + run n (\i. P (i + 1))" { simp_at h2 []; assumption }
        have back "DIFF j 1 + 1 = j" { note d diff_spec "j" "1"; have u "j = 1 + DIFF j 1" { apply d; arith }; arith }
        note each h1 "\(i:num). P (i + 1)" "DIFF j 1"
        have low "DIFF j 1 < run n (\i. P (i + 1))" { arith }
        have part "P (DIFF j 1 + 1)" { apply each; assumption }
        unfold_at part [back]; assumption } }
    { have no "P 0 = F" { simp }
      unfold_at h2 [run_def, no]; simp_at h2 []; arith } }
qed

theorem length_of: !n k x. k <= n ==> x < pow2 k ==> (0 < k ==> pow2 (DIFF k 1) <= x) ==> alen n x = k
proof
  apply num_induct
  { intro; rewrite [alen_def]; arith }
  { intro; cases "k = 0"
    { have zero "k = 0" { assumption }
      unfold_at h3 [zero, pow2_zero]
      have none "x = 0" { arith }
      rewrite [alen_def, none, zero]; simp }
    { have back "SUC (DIFF k 1) = k" { note d diff_spec "k" "1"; have u "k = 1 + DIFF k 1" { apply d; arith }; arith }
      have low "pow2 (DIFF k 1) <= x" { apply h4; arith }
      note pos pow2_pos "DIFF k 1"
      have some "~(x = 0)" { arith }
      have two "0 < 2" { arith }
      note half div_mod "x" "2"
      note grow pow2_suc "DIFF k 1"; unfold_at grow [back]
      have rest "alen n (DIV x 2) = DIFF k 1"
      { apply h1
        { arith }
        { arith }
        { intro
          have again "SUC (DIFF (DIFF k 1) 1) = DIFF k 1" { note d diff_spec "DIFF k 1" "1"; have u "DIFF k 1 = 1 + DIFF (DIFF k 1) 1" { apply d; arith }; arith }
          note less pow2_suc "DIFF (DIFF k 1) 1"; unfold_at less [again]; arith } }
      rewrite [alen_def]; simp [some, rest]; arith } }
qed

theorem mirror_zeros: !t n y. arev (t + n) 2 (pow2 t * y) 0 = arev n 2 y 0
proof
  apply num_induct
  { intro; have a "0 + n = n" { arith }; have b "1 * y = y" { arith }; rewrite [a, pow2_zero, b] }
  { intro
    have a "SUC n + n' = SUC (n + n')" { arith }
    note g arith_mult_assoc "2" "pow2 n" "y"
    have low "MOD (2 * pow2 n * y) 2 = 0" { apply arith_mod "2 * pow2 n * y" "2" "pow2 n * y" "0" >> arith }
    have high "DIV (2 * pow2 n * y) 2 = pow2 n * y" { apply arith_div "2 * pow2 n * y" "2" "pow2 n * y" "0" >> arith }
    have z "0 * 2 + 0 = 0" { arith }
    rewrite [a, arev_def, pow2_suc, low, high, z]; apply h1 }
qed

theorem mirror_range: !k x a. pow2 k * a <= arev k 2 x a /\ arev k 2 x a < pow2 k * a + pow2 k
proof
  apply num_induct
  { intro; rewrite [arev_def, pow2_zero]; split >> arith }
  { intro
    note past h1 "DIV x 2" "a * 2 + MOD x 2"
    have two "0 < 2" { arith }
    note d div_mod "x" "2"
    note m arith_mult_add "pow2 n" "a * 2" "MOD x 2"
    note g arith_mult_assoc "pow2 n" "a" "2"
    note g2 arith_mult_assoc "2" "pow2 n" "a"
    rewrite [arev_def, pow2_suc]
    have c "MOD x 2 = 0 \/ MOD x 2 = 1" { arith }
    cases c
    { have z "MOD x 2 = 0" { assumption }; unfold_at past [z]; rewrite [z]; have e "pow2 n * (a * 2 + 0) = 2 * pow2 n * a" { have f "a * 2 + 0 = a * 2" { arith }; rewrite [f, g]; arith }; split >> arith }
    { have z "MOD x 2 = 1" { assumption }; unfold_at past [z]; rewrite [z]; have e "pow2 n * (a * 2 + 1) = 2 * pow2 n * a + pow2 n" { note m2 arith_mult_add "pow2 n" "a * 2" "1"; have o "pow2 n * 1 = pow2 n" { arith }; arith }; split >> arith } }
qed

theorem trailing_count: !t y. t < 64 ==> aone 1 4 (aone 1 0 (pow2 t * (1 + 2 * y))) = t
proof
  intro
  have d "t + SUC (DIFF 63 t) = 64" { note s diff_spec "63" "t"; have u "63 = t + DIFF 63 t" { apply s; arith }; arith }
  have z "arev 64 2 (pow2 t * (1 + 2 * y)) 0 = arev (SUC (DIFF 63 t)) 2 (1 + 2 * y) 0" { note v mirror_zeros "t" "SUC (DIFF 63 t)" "1 + 2 * y"; unfold_at v [d]; assumption }
  have low "MOD (1 + 2 * y) 2 = 1" { apply arith_mod "1 + 2 * y" "2" "y" "1" >> arith }
  have high "DIV (1 + 2 * y) 2 = y" { apply arith_div "1 + 2 * y" "2" "y" "1" >> arith }
  have one "0 * 2 + 1 = 1" { arith }
  have form "arev (SUC (DIFF 63 t)) 2 (1 + 2 * y) 0 = arev (DIFF 63 t) 2 y 1" { rewrite [arev_def, low, high, one] }
  note r mirror_range "DIFF 63 t" "y" "1"
  have o "pow2 (DIFF 63 t) * 1 = pow2 (DIFF 63 t)" { arith }
  unfold_at r [o]
  note top pow2_suc "DIFF 63 t"
  have len "alen 64 (arev (DIFF 63 t) 2 y 1) = SUC (DIFF 63 t)"
  { apply length_of { arith } { arith } { intro; have b "DIFF (SUC (DIFF 63 t)) 1 = DIFF 63 t" { diffs; arith }; rewrite [b]; arith } }
  simp [aone_def, aclz_def, abits_def]
  diffs; arith
qed

theorem nibs_exists: ?g. (!(P:num -> bool). g 0 P = 0) /\
  (!n P. g (SUC n) P = (if P 0 then 0 else 15) + 16 * g n (\i. P (i + 1)))
proof
  use num_rec "\(P:num -> bool). 0" "\(g:(num -> bool) -> num) (n:num) P. (if P 0 then 0 else 15) + 16 * g (\i. P (i + 1))"
  exists "g"; split >> intro >> simp
qed

specify nibs_def nibs nibs_exists;

theorem nibs_none: !n (P:num -> bool). run n P = n ==> nibs n P = 0
proof
  apply num_induct
  { intro; rewrite [nibs_def] }
  { intro; unfold_at h2 [run_def]; rewrite [nibs_def]; cases "(P:num -> bool) 0"
    { have yes "P 0 = T" { simp }; unfold_at h2 [yes]; simp_at h2 []
      have past "nibs n (\i. P (i + 1)) = 0" { apply h1; arith }
      rewrite [yes, past]; simp }
    { have no "P 0 = F" { simp }; unfold_at h2 [no]; simp_at h2 []; arith } }
qed

theorem nibs_some: !n (P:num -> bool). run n P < n ==> ?y. nibs n P = pow2 (4 * run n P) * (1 + 2 * y)
proof
  apply num_induct
  { intro; arith }
  { intro; cases "(P:num -> bool) 0"
    { have yes "P 0 = T" { simp }
      have form "run (SUC n) P = 1 + run n (\i. P (i + 1))" { rewrite [run_def, yes, select_yes] }
      unfold_at h2 [form]
      have past "?y. nibs n (\i. P (i + 1)) = pow2 (4 * run n (\i. P (i + 1))) * (1 + 2 * y)" { apply h1; arith }
      cases past
      exists "y"
      have up "pow2 (4 * (1 + run n (\i. P (i + 1)))) = 16 * pow2 (4 * run n (\i. P (i + 1)))"
      { have e "4 * (1 + run n (\i. P (i + 1))) = SUC (SUC (SUC (SUC (4 * run n (\i. P (i + 1))))))" { arith }; rewrite [e, pow2_suc]; arith }
      note g arith_mult_assoc "16" "pow2 (4 * run n (\i. P (i + 1)))" "1 + 2 * y"
      rewrite [form, nibs_def, yes, select_yes, up]; arith }
    { have no "P 0 = F" { simp }
      have form "run (SUC n) P = 0" { rewrite [run_def, no, select_no] }
      exists "7 + 8 * nibs n (\i. P (i + 1))"
      have z "4 * 0 = 0" { arith }
      rewrite [form, nibs_def, no, select_no, z, pow2_zero]; arith } }
qed

theorem nibs_count: !(P:num -> bool). aone 1 4 (aone 1 0 (nibs 16 P)) = 4 * run 16 P
proof
  intro
  note most run_most "16" "P"
  cases "run 16 P = 16"
  { have all "run 16 P = 16" { assumption }
    have none "nibs 16 P = 0" { apply nibs_none; assumption }
    have z "arev 64 2 0 0 = arev 0 2 0 0" { note v mirror_zeros "64" "0" "0"; have a "64 + 0 = 64" { arith }; have b "pow2 64 * 0 = 0" { arith }; unfold_at v [a, b]; assumption }
    have zero "arev 0 2 0 0 = 0" { rewrite [arev_def] }
    have len "alen 64 0 = 0" { apply length_of { arith } { rewrite [pow2_zero]; arith } { intro; arith } }
    rewrite [none, all]; simp [aone_def, aclz_def, abits_def]; diffs; arith }
  { have some "?y. nibs 16 P = pow2 (4 * run 16 P) * (1 + 2 * y)" { apply nibs_some; arith }
    cases some
    rewrite [h2]; apply trailing_count; arith }
qed

define octets a b c d e f g h =
  a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * (h:num)))))));

theorem lanes_at: !(r:num -> num) t j. lanes r t j = r (64 + 16 * t + j)
proof intro; unfold [lanes_def, slice_def]; simp qed

theorem low_lanes: !(r:num -> num) t b0 b1 b2 b3 b4 b5 b6 b7.
  b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==>
  r (64 + 16 * t) = b0 ==> r (64 + 16 * t + 1) = b1 ==> r (64 + 16 * t + 2) = b2 ==> r (64 + 16 * t + 3) = b3 ==>
  r (64 + 16 * t + 4) = b4 ==> r (64 + 16 * t + 5) = b5 ==> r (64 + 16 * t + 6) = b6 ==> r (64 + 16 * t + 7) = b7 ==>
  dget r t = octets b0 b1 b2 b3 b4 b5 b6 b7
proof
  intro; unfold [dget_def, lanes_at, octets_def]
  have z "64 + 16 * t + 0 = 64 + 16 * t" { arith }
  rewrite [z, h9, h10, h11, h12, h13, h14, h15, h16]
  simp [byte_value, h1, h2, h3, h4, h5, h6, h7, h8]
qed

define flagged (r:num -> num) t P = !j. j < 16 ==> r (64 + 16 * t + j) = (if P j then 0 else 255);

theorem lane_load: !t n m a q f R W r z c p h nf vf P.
  f p = Vector (Vldr 16 t n m) ==> WADD p 4 = q ==> r n + r m = a ==> a + 16 < WORD ==>
  (!j. j < 16 ==> R (a + j)) ==>
  (!k. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
    (!j. j < 16 ==> k (64 + 16 * t + j) = h (a + j)) ==> returns f R W (Mach k z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have base "WADD (r n) (r m) = a" { apply wadd_small { assumption } { arith } }
  have each "!j. j < 16 ==> WADD a j = a + j" { intro; apply wadd_small { simp } { arith } }
  have ok "(!i. i < 16 ==> R (WADD a i)) = T"
  { have yes "!i. i < 16 ==> R (WADD a i)" { intro; note e each "i"; rewrite [e]; apply h5; assumption }
    simp }
  have pc "WADD p 4 = q" { assumption }
  apply enter "Vector (Vldr 16 t n m)" { assumption }
  rewrite [go_def, vgo_def, base, ok, select_yes, pc]
  apply h6
  { intro; unfold [setv_def]; apply splice_out; assumption }
  { intro; unfold [setv_def]; note at splice_at "r" "64 + 16 * t" "16" "\i. if i < 16 then h (WADD a i) else 0" "j"
    have got "splice r (64 + 16 * t) 16 (\i. if i < 16 then h (WADD a i) else 0) (64 + 16 * t + j) = (if j < 16 then h (WADD a j) else 0)" { apply at; assumption }
    note e each "j"; have low "(j < 16) = T" { simp }
    rewrite [got, low, select_yes, e] }
qed

theorem lane_same: !t n m X Y q f R W r z c p h nf vf P.
  f p = Vector (Vceq t n m) ==> WADD p 4 = q ==>
  (!j. j < 16 ==> r (64 + 16 * n + j) = X j) ==> (!j. j < 16 ==> r (64 + 16 * m + j) = Y j) ==>
  (!k. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
    (!j. j < 16 ==> k (64 + 16 * t + j) = (if X j = Y j then 255 else 0)) ==> returns f R W (Mach k z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  apply enter "Vector (Vceq t n m)" { assumption }
  rewrite [go_def, vgo_def, pc]
  apply h5
  { intro; unfold [setv_def]; apply splice_out; assumption }
  { intro; unfold [setv_def]; note at splice_at "r" "64 + 16 * t" "16" "\i. if lanes r n i = lanes r m i then 255 else 0" "j"
    have got "splice r (64 + 16 * t) 16 (\i. if lanes r n i = lanes r m i then 255 else 0) (64 + 16 * t + j) = (if lanes r n j = lanes r m j then 255 else 0)" { apply at; assumption }
    have x "r (64 + 16 * n + j) = X j" { apply h3; assumption }
    have y "r (64 + 16 * m + j) = Y j" { apply h4; assumption }
    have val "(if lanes r n j = lanes r m j then 255 else 0) = (if X j = Y j then 255 else 0)" { rewrite [lanes_at, x, y] }
    rewrite [got, val] }
qed

theorem lane_least: !t n m X Y q f R W r z c p h nf vf P.
  f p = Vector (Vmin t n m) ==> WADD p 4 = q ==>
  (!j. j < 16 ==> r (64 + 16 * n + j) = X j) ==> (!j. j < 16 ==> r (64 + 16 * m + j) = Y j) ==>
  (!k. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
    (!j. j < 16 ==> k (64 + 16 * t + j) = (if X j <= Y j then X j else Y j)) ==> returns f R W (Mach k z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  apply enter "Vector (Vmin t n m)" { assumption }
  rewrite [go_def, vgo_def, pc]
  apply h5
  { intro; unfold [setv_def]; apply splice_out; assumption }
  { intro; unfold [setv_def]; note at splice_at "r" "64 + 16 * t" "16" "\i. MIN (lanes r n i) (lanes r m i)" "j"
    have got "splice r (64 + 16 * t) 16 (\i. MIN (lanes r n i) (lanes r m i)) (64 + 16 * t + j) = MIN (lanes r n j) (lanes r m j)" { apply at; assumption }
    have x "r (64 + 16 * n + j) = X j" { apply h3; assumption }
    have y "r (64 + 16 * m + j) = Y j" { apply h4; assumption }
    have val "MIN (lanes r n j) (lanes r m j) = (if X j <= Y j then X j else Y j)" { rewrite [lanes_at, x, y, MIN_def] }
    rewrite [got, val] }
qed

theorem word_part: !(f:num -> num) j i. i < 4 ==> (!i. i < 4 ==> f (4 * j + i) < 256) ==>
  MOD (DIV (vw4 f j) (pow2 (8 * i))) 256 = f (4 * j + i)
proof
  intro; unfold [vw4_def]
  have a0 "f (4 * j) < 256" { have t "f (4 * j + 0) < 256" { apply h2; arith }; have z "4 * j + 0 = 4 * j" { arith }; unfold_at t [z]; assumption }
  have a1 "f (4 * j + 1) < 256" { apply h2; arith }
  have a2 "f (4 * j + 2) < 256" { apply h2; arith }
  have a3 "f (4 * j + 3) < 256" { apply h2; arith }
  simp [byte_value, a0, a1, a2, a3]
  have c "i = 0 \/ i = 1 \/ i = 2 \/ i = 3" { arith }
  cases c
  { have one "DIV (f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))) 1 = f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))" { apply arith_div "f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))" "1" "f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))" "0" >> arith }
    have low "MOD (f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))) 256 = f (4 * j)" { apply arith_mod "f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))" "256" "f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3))" "f (4 * j)" >> arith }
    simp [pow2_num, pow2_zero, add_zero]; rewrite [one, low] }
  { have cut "DIV (f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))) 256 = f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3))" { apply arith_div "f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))" "256" "f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3))" "f (4 * j)" >> arith }
    have low "MOD (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3))) 256 = f (4 * j + 1)" { apply arith_mod "f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3))" "256" "f (4 * j + 2) + 256 * f (4 * j + 3)" "f (4 * j + 1)" >> arith }
    simp [pow2_num]; rewrite [cut, low] }
  { have cut "DIV (f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))) 65536 = f (4 * j + 2) + 256 * f (4 * j + 3)" { apply arith_div "f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))" "65536" "f (4 * j + 2) + 256 * f (4 * j + 3)" "f (4 * j) + 256 * f (4 * j + 1)" >> arith }
    have low "MOD (f (4 * j + 2) + 256 * f (4 * j + 3)) 256 = f (4 * j + 2)" { apply arith_mod "f (4 * j + 2) + 256 * f (4 * j + 3)" "256" "f (4 * j + 3)" "f (4 * j + 2)" >> arith }
    simp [pow2_num]; rewrite [cut, low] }
  { have cut "DIV (f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))) 16777216 = f (4 * j + 3)" { apply arith_div "f (4 * j) + 256 * (f (4 * j + 1) + 256 * (f (4 * j + 2) + 256 * f (4 * j + 3)))" "16777216" "f (4 * j + 3)" "f (4 * j) + 256 * (f (4 * j + 1) + 256 * f (4 * j + 2))" >> arith }
    have low "MOD (f (4 * j + 3)) 256 = f (4 * j + 3)" { apply arith_mod "f (4 * j + 3)" "256" "0" "f (4 * j + 3)" >> arith }
    simp [pow2_num]; rewrite [cut, low] }
qed

theorem lane_above: !t n m X Y q f R W r z c p h nf vf P.
  f p = Vector (Vhi t n m) ==> WADD p 4 = q ==>
  (!j. j < 16 ==> r (64 + 16 * n + j) = X j) ==> (!j. j < 16 ==> r (64 + 16 * m + j) = Y j) ==>
  (!k. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
    (!j. j < 16 ==> k (64 + 16 * t + j) = (if Y j < X j then 255 else 0)) ==> returns f R W (Mach k z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  apply enter "Vector (Vhi t n m)" { assumption }
  rewrite [go_def, vgo_def, pc]
  apply h5
  { intro; unfold [setv_def]; apply splice_out; assumption }
  { intro; unfold [setv_def]; note at splice_at "r" "64 + 16 * t" "16" "\i. if lanes r m i < lanes r n i then 255 else 0" "j"
    have got "splice r (64 + 16 * t) 16 (\i. if lanes r m i < lanes r n i then 255 else 0) (64 + 16 * t + j) = (if lanes r m j < lanes r n j then 255 else 0)" { apply at; assumption }
    have x "r (64 + 16 * n + j) = X j" { apply h3; assumption }
    have y "r (64 + 16 * m + j) = Y j" { apply h4; assumption }
    have val "(if lanes r m j < lanes r n j then 255 else 0) = (if Y j < X j then 255 else 0)" { rewrite [lanes_at, x, y] }
    rewrite [got, val] }
qed

theorem lane_differ: !t n m X Y q f R W r z c p h nf vf P.
  f p = Vector (Veor t n m) ==> WADD p 4 = q ==>
  (!j. j < 16 ==> r (64 + 16 * n + j) = X j) ==> (!j. j < 16 ==> r (64 + 16 * m + j) = Y j) ==>
  (!j. j < 16 ==> X j < 256) ==> (!j. j < 16 ==> Y j < 256) ==>
  (!k. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
    (!j. j < 16 ==> k (64 + 16 * t + j) = differ (X j) (Y j)) ==> returns f R W (Mach k z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  apply enter "Vector (Veor t n m)" { assumption }
  rewrite [go_def, vgo_def, pc]
  apply h7
  { intro; unfold [setv_def]; apply splice_out; assumption }
  { intro; unfold [setv_def]; note at splice_at "r" "64 + 16 * t" "16" "\i. vb4 (BXOR (vw4 (lanes r n) (DIV i 4)) (vw4 (lanes r m) (DIV i 4))) i" "j"
    have got "splice r (64 + 16 * t) 16 (\i. vb4 (BXOR (vw4 (lanes r n) (DIV i 4)) (vw4 (lanes r m) (DIV i 4))) i) (64 + 16 * t + j) = vb4 (BXOR (vw4 (lanes r n) (DIV j 4)) (vw4 (lanes r m) (DIV j 4))) j" { apply at; assumption }
    have four "0 < 4" { arith }
    note d div_mod "j" "4"
    have own "4 * DIV j 4 + MOD j 4 = j" { arith }
    have x "MOD (DIV (vw4 (lanes r n) (DIV j 4)) (pow2 (8 * MOD j 4))) 256 = X j"
    { have g "MOD (DIV (vw4 (lanes r n) (DIV j 4)) (pow2 (8 * MOD j 4))) 256 = lanes r n (4 * DIV j 4 + MOD j 4)"
      { apply word_part { arith } { intro; have low "4 * DIV j 4 + i < 16" { arith }; have a "r (64 + 16 * n + (4 * DIV j 4 + i)) = X (4 * DIV j 4 + i)" { apply h3; assumption }; rewrite [lanes_at, a]; apply h5; assumption } }
      have a "r (64 + 16 * n + j) = X j" { apply h3; assumption }
      rewrite [g, own, lanes_at, a] }
    have y "MOD (DIV (vw4 (lanes r m) (DIV j 4)) (pow2 (8 * MOD j 4))) 256 = Y j"
    { have g "MOD (DIV (vw4 (lanes r m) (DIV j 4)) (pow2 (8 * MOD j 4))) 256 = lanes r m (4 * DIV j 4 + MOD j 4)"
      { apply word_part { arith } { intro; have low "4 * DIV j 4 + i < 16" { arith }; have a "r (64 + 16 * m + (4 * DIV j 4 + i)) = Y (4 * DIV j 4 + i)" { apply h4; assumption }; rewrite [lanes_at, a]; apply h6; assumption } }
      have a "r (64 + 16 * m + j) = Y j" { apply h4; assumption }
      rewrite [g, own, lanes_at, a] }
    have part "MOD (DIV (BXOR (vw4 (lanes r n) (DIV j 4)) (vw4 (lanes r m) (DIV j 4))) (pow2 (8 * MOD j 4))) 256 = differ (DIV (vw4 (lanes r n) (DIV j 4)) (pow2 (8 * MOD j 4))) (DIV (vw4 (lanes r m) (DIV j 4)) (pow2 (8 * MOD j 4)))"
    { apply differ_part "vw4 (lanes r n) (DIV j 4)" "vw4 (lanes r m) (DIV j 4)" "8 * MOD j 4" "DIFF 56 (8 * MOD j 4)"; diffs; arith }
    note low differ_low "DIV (vw4 (lanes r n) (DIV j 4)) (pow2 (8 * MOD j 4))" "DIV (vw4 (lanes r m) (DIV j 4)) (pow2 (8 * MOD j 4))"
    have val "vb4 (BXOR (vw4 (lanes r n) (DIV j 4)) (vw4 (lanes r m) (DIV j 4))) j = differ (X j) (Y j)"
    { unfold [vb4_def]; rewrite [part, low, x, y] }
    rewrite [got, val] }
qed

theorem low_nibs: !(r:num -> num) t P. (!j. j < 16 ==> r (64 + 16 * t + j) = (if j < 8 then (if P (2 * j) then 0 else 15) + 16 * (if P (2 * j + 1) then 0 else 15) else 0)) ==> dget r t = nibs 16 P
proof
  intro
  have form "dget r t = octets ((if P 0 then 0 else 15) + 16 * (if P 1 then 0 else 15)) ((if P 2 then 0 else 15) + 16 * (if P 3 then 0 else 15)) ((if P 4 then 0 else 15) + 16 * (if P 5 then 0 else 15)) ((if P 6 then 0 else 15) + 16 * (if P 7 then 0 else 15)) ((if P 8 then 0 else 15) + 16 * (if P 9 then 0 else 15)) ((if P 10 then 0 else 15) + 16 * (if P 11 then 0 else 15)) ((if P 12 then 0 else 15) + 16 * (if P 13 then 0 else 15)) ((if P 14 then 0 else 15) + 16 * (if P 15 then 0 else 15))"
  { have small "!p q. (if p then 0 else 15) + 16 * (if q then 0 else 15) < 256" { intro; cases "p" >> { cases "q" >> simp } }
    have g0 "r (64 + 16 * t) = (if P 0 then 0 else 15) + 16 * (if P 1 then 0 else 15)" { have t "r (64 + 16 * t + 0) = (if 0 < 8 then (if P (2 * 0) then 0 else 15) + 16 * (if P (2 * 0 + 1) then 0 else 15) else 0)" { apply h1; arith }; simp_at t [add_zero]; assumption }
    have g1 "r (64 + 16 * t + 1) = (if P 2 then 0 else 15) + 16 * (if P 3 then 0 else 15)" { have t "r (64 + 16 * t + 1) = (if 1 < 8 then (if P (2 * 1) then 0 else 15) + 16 * (if P (2 * 1 + 1) then 0 else 15) else 0)" { apply h1; arith }; rewrite [t]; simp }
    have g2 "r (64 + 16 * t + 2) = (if P 4 then 0 else 15) + 16 * (if P 5 then 0 else 15)" { have t "r (64 + 16 * t + 2) = (if 2 < 8 then (if P (2 * 2) then 0 else 15) + 16 * (if P (2 * 2 + 1) then 0 else 15) else 0)" { apply h1; arith }; rewrite [t]; simp }
    have g3 "r (64 + 16 * t + 3) = (if P 6 then 0 else 15) + 16 * (if P 7 then 0 else 15)" { have t "r (64 + 16 * t + 3) = (if 3 < 8 then (if P (2 * 3) then 0 else 15) + 16 * (if P (2 * 3 + 1) then 0 else 15) else 0)" { apply h1; arith }; rewrite [t]; simp }
    have g4 "r (64 + 16 * t + 4) = (if P 8 then 0 else 15) + 16 * (if P 9 then 0 else 15)" { have t "r (64 + 16 * t + 4) = (if 4 < 8 then (if P (2 * 4) then 0 else 15) + 16 * (if P (2 * 4 + 1) then 0 else 15) else 0)" { apply h1; arith }; rewrite [t]; simp }
    have g5 "r (64 + 16 * t + 5) = (if P 10 then 0 else 15) + 16 * (if P 11 then 0 else 15)" { have t "r (64 + 16 * t + 5) = (if 5 < 8 then (if P (2 * 5) then 0 else 15) + 16 * (if P (2 * 5 + 1) then 0 else 15) else 0)" { apply h1; arith }; rewrite [t]; simp }
    have g6 "r (64 + 16 * t + 6) = (if P 12 then 0 else 15) + 16 * (if P 13 then 0 else 15)" { have t "r (64 + 16 * t + 6) = (if 6 < 8 then (if P (2 * 6) then 0 else 15) + 16 * (if P (2 * 6 + 1) then 0 else 15) else 0)" { apply h1; arith }; rewrite [t]; simp }
    have g7 "r (64 + 16 * t + 7) = (if P 14 then 0 else 15) + 16 * (if P 15 then 0 else 15)" { have t "r (64 + 16 * t + 7) = (if 7 < 8 then (if P (2 * 7) then 0 else 15) + 16 * (if P (2 * 7 + 1) then 0 else 15) else 0)" { apply h1; arith }; rewrite [t]; simp }
    apply low_lanes >> { { apply small } | assumption } }
  have n16 "SUC 15 = 16" { arith }
  rewrite [form]; unfold [octets_def]
  have step "!n (Q:num -> bool). 0 < n ==> nibs n Q = (if Q 0 then 0 else 15) + 16 * nibs (DIFF n 1) (\i. Q (i + 1))"
  { intro; have d "1 <= n" { arith }; note m diff_spec "n" "1"; have e "SUC (DIFF n 1) = n" { rewrite [arith_suc_add]; arith }; have g "nibs n Q = nibs (SUC (DIFF n 1)) Q" { rewrite [e] }; rewrite [g, nibs_def] }
  simp [step, nibs_def]; arith
qed

theorem lane_other: !(k:num -> num) r t u j. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
  ~(u = t) ==> j < 16 ==> k (64 + 16 * u + j) = r (64 + 16 * u + j)
proof
  intro; apply h1; intro
  have same "u = (t:num)" { arith }; absurd
qed

theorem write_form: !i s z' c' nf' vf' q f R W r z c p h nf vf P.
  f p = i ==> go i R W r z c p h nf vf = Mach s z' c' q h nf' vf' ==>
  returns f R W (Mach s z' c' q h nf' vf') P ==> returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply enter "i" { assumption }; rewrite [h2]; assumption
qed

theorem lane_nibs: !t P q f R W r z c p h nf vf G.
  f p = Vector (Vshrn t t) ==> WADD p 4 = q ==> flagged r t P ==>
  (!k. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==> dget k t = nibs 16 P ==>
    returns f R W (Mach k z c q h nf vf) G) ==>
  returns f R W (Mach r z c p h nf vf) G
proof
  intro
  unfold_at h3 [flagged_def]
  have flags "!j. j < 16 ==> r (64 + 16 * t + j) = (if P j then 0 else 255)" { assumption }
  have pc "WADD p 4 = q" { assumption }
  apply enter "Vector (Vshrn t t)" { assumption }
  rewrite [go_def, vgo_def, pc]
  apply h4
  { intro; unfold [setv_def]; apply splice_out; assumption }
  { apply low_nibs; intro; unfold [setv_def]
    note at splice_at "r" "64 + 16 * t" "16" "\i. if i < 8 then MOD (DIV (MOD (lanes r t (2 * i)) 256 + 256 * MOD (lanes r t (2 * i + 1)) 256) 16) 256 else 0" "j"
    have got "splice r (64 + 16 * t) 16 (\i. if i < 8 then MOD (DIV (MOD (lanes r t (2 * i)) 256 + 256 * MOD (lanes r t (2 * i + 1)) 256) 16) 256 else 0) (64 + 16 * t + j) = (if j < 8 then MOD (DIV (MOD (lanes r t (2 * j)) 256 + 256 * MOD (lanes r t (2 * j + 1)) 256) 16) 256 else 0)" { apply at; assumption }
    rewrite [got]; cases "j < 8"
    { have x "r (64 + 16 * t + 2 * j) = (if P (2 * j) then 0 else 255)" { apply flags; arith }
      have y "r (64 + 16 * t + (2 * j + 1)) = (if P (2 * j + 1) then 0 else 255)" { apply flags; arith }
      have yes "(j < 8) = T" { simp }
      rewrite [yes, select_yes, lanes_at, x, y]
      cases "(P:num -> bool) (2 * j)" >> { cases "(P:num -> bool) (2 * j + 1)" >> simp } }
    { simp } }
qed

theorem count_nibs: !t d P q f R W r z c p h nf vf G.
  f p = Vector (Vshrn t t) ==> f (p + 4) = Vector (Vfmovx d t) ==>
  f (p + 8) = Ext (Dp1 1 0 d d) ==> f (p + 12) = Ext (Dp1 1 4 d d) ==> f (p + 16) = Ext (Bfm 1 2 d d 2 63) ==>
  p + 20 = q ==> q < WORD ==> d < 16 ==> flagged r t P ==>
  (!k u. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> u y = r y) ==> (!y. ~(y = d) ==> k y = u y) ==> k d = run 16 P ==>
    returns f R W (Mach k z c q h nf vf) G) ==>
  returns f R W (Mach r z c p h nf vf) G
proof
  intro
  have p1 "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have p2 "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have p3 "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have p4 "WADD (p + 12) 4 = p + 16" { apply wadd_small >> arith }
  have pt "WADD (p + 16) 4 = q" { apply wadd_small >> arith }
  have nd "(d = 31) = F" { have u "~(d = 31)" { arith }; simp }
  note most run_most "16" "P"
  note tally nibs_count "P"
  apply lane_nibs "t" "P" "p + 4" { assumption } { assumption } { assumption }
  intro
  have value "dget k t = nibs 16 P" { assumption }
  note small dget_small "k" "t"
  have tiny "nibs 16 P < WORD" { unfold_at small [value]; assumption }
  have m0 "MOD (nibs 16 P) WORD = nibs 16 P" { apply within_word; assumption }
  have m1 "MOD (aone 1 0 (nibs 16 P)) WORD = aone 1 0 (nibs 16 P)"
  { apply within_word; simp [aone_def, abits_def]; note g mirror_range "64" "nibs 16 P" "0"; have o "pow2 64 * 0 = 0" { arith }; have w "WORD = pow2 64" { apply word_size }; rewrite [w]; unfold_at g [o]; arith }
  have m2 "MOD (4 * run 16 P) WORD = 4 * run 16 P" { apply within_word; unfold [WORD_def]; arith }
  have over "!a b. UPDATE (UPDATE k d a) d b = UPDATE k d b" { intro; unfold [UPDATE_def]; apply ext_eq; intro; cases "x = (d:num)" >> simp }
  have own "!a. UPDATE k d a d = a" { intro; simp [UPDATE_def] }
  apply write_form "Vector (Vfmovx d t)" "UPDATE k d (nibs 16 P)" "z" "c" "nf" "vf" "p + 8" { assumption } { rewrite [go_def, vgo_def, p2, value] }
  apply write_form "Ext (Dp1 1 0 d d)" "UPDATE k d (aone 1 0 (nibs 16 P))" "z" "c" "nf" "vf" "p + 12" { assumption } { rewrite [go_def, ago_def, aput_def, aget_def, nd, select_no, own, alim_def]; simp [m0, m1, over, p3] }
  apply write_form "Ext (Dp1 1 4 d d)" "UPDATE k d (4 * run 16 P)" "z" "c" "nf" "vf" "p + 16" { assumption } { rewrite [go_def, ago_def, aput_def, aget_def, nd, select_no, own, alim_def]; simp [m1, tally, m2, over, p4] }
  have last "MOD (abfm 1 2 2 63 (4 * run 16 P) (4 * run 16 P)) WORD = run 16 P"
  { simp [abfm_def, abfk_def, abfsrc_def, abfpos_def, afield_def, abits_def, pow2_num, pow2_def]
    have cut "DIV (4 * run 16 P) 4 = run 16 P" { apply arith_div "4 * run 16 P" "4" "run 16 P" "0" >> arith }
    rewrite [cut]; have m3 "MOD (run 16 P) WORD = run 16 P" { apply within_word; unfold [WORD_def]; arith }; have cap "MOD (run 16 P) 4611686018427387904 = run 16 P" { apply arith_mod "run 16 P" "4611686018427387904" "0" "run 16 P" >> arith }; have o "run 16 P * 1 = run 16 P" { arith }; rewrite [cap, o, m3] }
  apply write_form "Ext (Bfm 1 2 d d 2 63)" "UPDATE k d (run 16 P)" "z" "c" "nf" "vf" "q" { assumption } { rewrite [go_def, ago_def, aput_def, aget_def, nd, select_no, own, alim_def]; simp [m2, last, over, pt] }
  apply h10 "UPDATE k d (run 16 P)" "k"
  { assumption }
  { intro; simp [UPDATE_def] }
  { apply own }
qed

define least (a:num) b = if a <= b then a else b;

theorem least_zero: !a b. (least a b = 0) = (a = 0 \/ b = 0)
proof
  intro; unfold [least_def]; cases "a <= b"
  { have e "(if a <= b then a else b) = a" { simp }; rewrite [e]; split
    { intro; left; assumption }
    { intro; have o "a = 0 \/ b = 0" { assumption }; cases o >> arith } }
  { have e "(if a <= b then a else b) = b" { simp }; rewrite [e]; split
    { intro; right; assumption }
    { intro; have o "a = 0 \/ b = 0" { assumption }; cases o >> arith } }
qed

theorem above_zero: !n x. ((if n < x then 255 else 0) = 0) = (x <= n)
proof
  intro; cases "n < x"
  { have no "(x <= n) = F" { have u "~(x <= n)" { arith }; simp }; rewrite [no]; simp }
  { have yes "x <= n" { arith }; simp }
qed

theorem lane_keep: !t u (k:num -> num) r X. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
  ~(u = t) ==> (!j. j < 16 ==> r (64 + 16 * u + j) = X j) ==> !j. j < 16 ==> k (64 + 16 * u + j) = X j
proof
  intro
  have same "k (64 + 16 * u + j) = r (64 + 16 * u + j)" { apply lane_other "k" "r" "t" >> assumption }
  rewrite [same]; apply h3; assumption
qed

theorem lane_form: !t (k:num -> num) X Y. (!j. j < 16 ==> k (64 + 16 * t + j) = X j) ==>
  (!j. j < 16 ==> X j = Y j) ==> !j. j < 16 ==> k (64 + 16 * t + j) = Y j
proof
  intro
  have a "k (64 + 16 * t + j) = X j" { apply h1; assumption }
  have b "X j = Y j" { apply h2; assumption }
  rewrite [a, b]
qed

theorem flags_from: !t (r:num -> num) X. (!j. j < 16 ==> r (64 + 16 * t + j) = (if X j then 0 else 255)) ==> flagged r t X
proof intro; unfold [flagged_def]; assumption qed

theorem lanes_kept: !t (k:num -> num) r s. ~(t < 24) ==> t < 27 ==>
  (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> k y = r y) ==>
  (!y. ~(448 <= y /\ y < 496) ==> r y = s y) ==> !y. ~(448 <= y /\ y < 496) ==> k y = s y
proof
  intro
  have a "k y = r y" { apply h3; intro; have b "448 <= y /\ y < 496" { split >> arith }; absurd }
  have b "r y = s y" { apply h4; assumption }
  rewrite [a, b]
qed

theorem spread_byte: !n j. n < 256 ==> j < 8 ==> MOD (DIV (n * 72340172838076673) (pow2 (8 * j))) 256 = n
proof
  intro
  have each "j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7" { arith }
  cases each
  { rewrite [h3]
    have size "pow2 0 = 1" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 1 = n * 72340172838076673" { apply arith_div "n * 72340172838076673" "1" "n * 72340172838076673" "n * 0" >> arith }
    have low "MOD (n * 72340172838076673) 256 = n" { apply arith_mod "n * 72340172838076673" "256" "n * 282578800148737" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 8 = 256" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 256 = n * 282578800148737" { apply arith_div "n * 72340172838076673" "256" "n * 282578800148737" "n * 1" >> arith }
    have low "MOD (n * 282578800148737) 256 = n" { apply arith_mod "n * 282578800148737" "256" "n * 1103823438081" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 16 = 65536" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 65536 = n * 1103823438081" { apply arith_div "n * 72340172838076673" "65536" "n * 1103823438081" "n * 257" >> arith }
    have low "MOD (n * 1103823438081) 256 = n" { apply arith_mod "n * 1103823438081" "256" "n * 4311810305" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 24 = 16777216" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 16777216 = n * 4311810305" { apply arith_div "n * 72340172838076673" "16777216" "n * 4311810305" "n * 65793" >> arith }
    have low "MOD (n * 4311810305) 256 = n" { apply arith_mod "n * 4311810305" "256" "n * 16843009" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 32 = 4294967296" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 4294967296 = n * 16843009" { apply arith_div "n * 72340172838076673" "4294967296" "n * 16843009" "n * 16843009" >> arith }
    have low "MOD (n * 16843009) 256 = n" { apply arith_mod "n * 16843009" "256" "n * 65793" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 40 = 1099511627776" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 1099511627776 = n * 65793" { apply arith_div "n * 72340172838076673" "1099511627776" "n * 65793" "n * 4311810305" >> arith }
    have low "MOD (n * 65793) 256 = n" { apply arith_mod "n * 65793" "256" "n * 257" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 48 = 281474976710656" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 281474976710656 = n * 257" { apply arith_div "n * 72340172838076673" "281474976710656" "n * 257" "n * 1103823438081" >> arith }
    have low "MOD (n * 257) 256 = n" { apply arith_mod "n * 257" "256" "n * 1" "n" >> arith }
    rewrite [size, cut, low] }
  { rewrite [h3]
    have size "pow2 56 = 72057594037927936" { simp [pow2_num, pow2_zero] }
    have cut "DIV (n * 72340172838076673) 72057594037927936 = n * 1" { apply arith_div "n * 72340172838076673" "72057594037927936" "n * 1" "n * 282578800148737" >> arith }
    have low "MOD (n * 1) 256 = n" { apply arith_mod "n * 1" "256" "n * 0" "n" >> arith }
    rewrite [size, cut, low] }
qed

theorem lane_prime: !t b n v m q f R W r z c p h nf vf P.
  f p = Vector (Vfmovd t b) ==> f m = Vector (Vinsh t b) ==> WADD p 4 = m ==> WADD m 4 = q ==>
  b < 32 ==> r b = v ==> v = n * 72340172838076673 ==> n < 256 ==>
  (!w. (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> w y = r y) ==>
    (!j. j < 16 ==> w (64 + 16 * t + j) = n) ==> returns f R W (Mach w z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc1 "WADD p 4 = m" { assumption }
  have pc2 "WADD m 4 = q" { assumption }
  have value "r b = v" { assumption }
  have still "setv r t (dput v) b = v" { have away "setv r t (dput v) b = r b" { apply setv_other; left; arith }; rewrite [away, value] }
  apply write_form "Vector (Vfmovd t b)" "setv r t (dput v)" "z" "c" "nf" "vf" "m" { assumption } { rewrite [go_def, vgo_def, pc1, value] }
  apply write_form "Vector (Vinsh t b)" "hput (setv r t (dput v)) t v" "z" "c" "nf" "vf" "q" { assumption } { rewrite [go_def, vgo_hput, pc2, still] }
  apply h9
  { intro; have out "y < 64 + 16 * t \/ 64 + 16 * t + 16 <= y" { cases "y < 64 + 16 * t" { left; assumption } { right; cases "64 + 16 * t + 16 <= y" { assumption } { have in "64 + 16 * t <= y /\ y < 64 + 16 * t + 16" { split >> arith }; absurd } } }
    have a "hput (setv r t (dput v)) t v y = setv r t (dput v) y" { unfold [hput_def]; apply setv_other; assumption }
    have b "setv r t (dput v) y = r y" { apply setv_other; assumption }
    rewrite [a, b] }
  { intro
    have up "lanes (hput (setv r t (dput v)) t v) t j = n"
    { unfold [hput_def]
      have at "lanes (setv (setv r t (dput v)) t (\i. if i < 8 then lanes (setv r t (dput v)) t i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256)) t j = (if j < 8 then lanes (setv r t (dput v)) t j else MOD (DIV v (pow2 (8 * DIFF j 8))) 256)" { note g setv_lane "setv r t (dput v)" "t" "\i. if i < 8 then lanes (setv r t (dput v)) t i else MOD (DIV v (pow2 (8 * DIFF i 8))) 256" "j"; apply g; assumption }
      rewrite [at]
      cases "j < 8"
      { have low "lanes (setv r t (dput v)) t j = dput v j" { apply setv_lane; assumption }
        have yes "(j < 8) = T" { simp }
        rewrite [yes, select_yes, low]; rewrite [dput_def, yes, select_yes]; rewrite [h7]; apply spread_byte >> assumption }
      { have no "(j < 8) = F" { simp }
        have back "DIFF j 8 < 8" { diffs; arith }
        rewrite [no, select_no]; rewrite [h7]; apply spread_byte >> assumption } }
    unfold_at up [lanes_at]; assumption }
qed

define near (w:num -> num) r d b = !y. ~(y = d) ==> ~(y = b) ==> ~(448 <= y /\ y < 576) ==> w y = r y;

theorem near_low: !w r d b n v. near w r d b ==> d < 16 \/ d = 448 ==> b < 16 \/ b = 448 ==> n < 24 ==> dget r n = v ==> dget w n = v
proof
  intro; unfold_at h1 [near_def]; unfold_at h5 [dget_def, lanes_at, add_zero]; unfold [dget_def, lanes_at]
  have each "!j. j < 16 ==> w (64 + 16 * n + j) = r (64 + 16 * n + j)" { intro; apply h1 { intro; cases h2 >> arith } { intro; cases h3 >> arith } { intro; arith } }
  have l1 "w (64 + 16 * n + 1) = r (64 + 16 * n + 1)" { apply each; arith }
  have l2 "w (64 + 16 * n + 2) = r (64 + 16 * n + 2)" { apply each; arith }
  have l3 "w (64 + 16 * n + 3) = r (64 + 16 * n + 3)" { apply each; arith }
  have l4 "w (64 + 16 * n + 4) = r (64 + 16 * n + 4)" { apply each; arith }
  have l5 "w (64 + 16 * n + 5) = r (64 + 16 * n + 5)" { apply each; arith }
  have l6 "w (64 + 16 * n + 6) = r (64 + 16 * n + 6)" { apply each; arith }
  have l7 "w (64 + 16 * n + 7) = r (64 + 16 * n + 7)" { apply each; arith }
  have z "64 + 16 * n + 0 = 64 + 16 * n" { arith }
  have base "w (64 + 16 * n) = r (64 + 16 * n)" { apply h1 { intro; cases h2 >> arith } { intro; cases h3 >> arith } { intro; arith } }
  rewrite [z, base, l1, l2, l3, l4, l5, l6, l7]; assumption
qed

theorem near_high: !w r d b n v. near w r d b ==> d < 16 \/ d = 448 ==> b < 16 \/ b = 448 ==> n < 24 ==> hget r n = v ==> hget w n = v
proof
  intro; unfold_at h1 [near_def]; unfold_at h5 [hget_def, lanes_at]; unfold [hget_def, lanes_at]
  have each "!j. j < 16 ==> w (64 + 16 * n + j) = r (64 + 16 * n + j)" { intro; apply h1 { intro; cases h2 >> arith } { intro; cases h3 >> arith } { intro; arith } }
  have l0 "w (64 + 16 * n + 8) = r (64 + 16 * n + 8)" { apply each; arith }
  have l1 "w (64 + 16 * n + 9) = r (64 + 16 * n + 9)" { apply each; arith }
  have l2 "w (64 + 16 * n + 10) = r (64 + 16 * n + 10)" { apply each; arith }
  have l3 "w (64 + 16 * n + 11) = r (64 + 16 * n + 11)" { apply each; arith }
  have l4 "w (64 + 16 * n + 12) = r (64 + 16 * n + 12)" { apply each; arith }
  have l5 "w (64 + 16 * n + 13) = r (64 + 16 * n + 13)" { apply each; arith }
  have l6 "w (64 + 16 * n + 14) = r (64 + 16 * n + 14)" { apply each; arith }
  have l7 "w (64 + 16 * n + 15) = r (64 + 16 * n + 15)" { apply each; arith }
  rewrite [l0, l1, l2, l3, l4, l5, l6, l7]; assumption
qed

theorem near_reg: !w r d b n v. near w r d b ==> ~(n = d) ==> ~(n = b) ==> n < 32 ==> r n = v ==> w n = v
proof
  intro; unfold_at h1 [near_def]
  have same "w n = r n" { apply h1 { assumption } { assumption } { intro; arith } }
  rewrite [same]; assumption
qed

theorem near_saved: !w r d b s. near w r d b ==> d < 16 \/ d = 448 ==> b < 16 \/ b = 448 ==>
  (!j. 16 <= j ==> ~scratch j ==> r j = s j) ==> !j. 16 <= j ==> ~scratch j ==> w j = s j
proof
  intro; unfold_at h1 [near_def]
  have out "~(448 <= j /\ j < 576)" { intro; have in "scratch j" { unfold [scratch_def]; split { arith } { right; split >> arith } }; absurd }
  have nd "~(j = d)" { intro; cases h2 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have nb "~(j = b)" { intro; cases h3 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have now "w j = r j" { apply h1 >> assumption }
  rewrite [now]; apply h4 >> assumption
qed

theorem near_linked: !w r d b s. near w r d b ==> d < 16 \/ d = 448 ==> b < 16 \/ b = 448 ==>
  (!j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> r j = s j) ==> !j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> w j = s j
proof
  intro; unfold_at h1 [near_def]
  have out "~(448 <= j /\ j < 576)" { intro; have in "scratch j" { unfold [scratch_def]; split { arith } { right; split >> arith } }; absurd }
  have nd "~(j = d)" { intro; cases h2 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have nb "~(j = b)" { intro; cases h3 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have now "w j = r j" { apply h1 >> assumption }
  rewrite [now]; apply h4 >> assumption
qed

theorem near_lowered: !w r d b s. near w r d b ==> d < 16 \/ d = 448 ==> b < 16 \/ b = 448 ==>
  (!j. 16 <= j ==> ~scratch j ==> ~(j = 31) ==> r j = s j) ==> !j. 16 <= j ==> ~scratch j ==> ~(j = 31) ==> w j = s j
proof
  intro; unfold_at h1 [near_def]
  have out "~(448 <= j /\ j < 576)" { intro; have in "scratch j" { unfold [scratch_def]; split { arith } { right; split >> arith } }; absurd }
  have nd "~(j = d)" { intro; cases h2 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have nb "~(j = b)" { intro; cases h3 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have now "w j = r j" { apply h1 >> assumption }
  rewrite [now]; apply h4 >> assumption
qed

theorem near_deep: !w r d b s. near w r d b ==> d < 16 \/ d = 448 ==> b < 16 \/ b = 448 ==>
  (!j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> ~(j = 31) ==> r j = s j) ==> !j. 16 <= j ==> ~scratch j ==> ~(j = 30) ==> ~(j = 31) ==> w j = s j
proof
  intro; unfold_at h1 [near_def]
  have out "~(448 <= j /\ j < 576)" { intro; have in "scratch j" { unfold [scratch_def]; split { arith } { right; split >> arith } }; absurd }
  have nd "~(j = d)" { intro; cases h2 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have nb "~(j = b)" { intro; cases h3 { arith } { have low "448 <= j /\ j < 576" { split >> arith }; absurd } }
  have now "w j = r j" { apply h1 >> assumption }
  rewrite [now]; apply h4 >> assumption
qed

theorem near_lane: !t (w:num -> num) r. 24 <= t ==> t < 32 ==>
  (!y. ~(64 + 16 * t <= y /\ y < 64 + 16 * t + 16) ==> w y = r y) ==> near w r 448 448
proof
  intro; unfold [near_def]; intro; apply h3; intro
  have in "448 <= y /\ y < 576" { split >> arith }; absurd
qed

theorem near_count: !(w:num -> num) k r d b. (!y. ~(448 <= y /\ y < 496) ==> k y = r y) ==>
  (!y. ~(y = d) ==> ~(y = b) ==> w y = k y) ==> near w r d b
proof
  intro; unfold [near_def]; intro
  have one "w y = k y" { apply h2 >> assumption }
  have two "k y = r y" { apply h1; intro; have in "448 <= y /\ y < 576" { split >> arith }; absurd }
  rewrite [one, two]
qed

theorem lane_hold: !t (w:num -> num) k d b X. (!y. ~(y = d) ==> ~(y = b) ==> w y = k y) ==> d < 64 ==> b < 64 ==>
  (!j. j < 16 ==> k (64 + 16 * t + j) = X j) ==> !j. j < 16 ==> w (64 + 16 * t + j) = X j
proof
  intro
  have same "w (64 + 16 * t + j) = k (64 + 16 * t + j)" { apply h1 >> arith }
  rewrite [same]; apply h4; assumption
qed

define laned (u:num -> num) t n = !j. j < 16 ==> u (64 + 16 * t + j) = n;

theorem laned_open: !u t n. laned u t n ==> !j. j < 16 ==> u (64 + 16 * t + j) = n
proof intro; unfold_at h1 [laned_def]; apply h1; assumption qed

theorem laned_close: !u t n. (!j. j < 16 ==> u (64 + 16 * t + j) = n) ==> laned u t n
proof intro; unfold [laned_def]; assumption qed

theorem laned_spot: !u t n b. laned u t n ==> b = 64 + 16 * t ==> !j. j < 16 ==> u (b + j) = n
proof intro; rewrite [h2]; unfold_at h1 [laned_def]; apply h1; assumption qed
