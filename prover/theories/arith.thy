theorem add_left: !m n k. m + (n + k) = n + (m + k)
proof
  intro; gen "m"; apply num_induct { simp } { intro; simp }
qed

define BIT0 n = n + n;
define BIT1 n = SUC (n + n);

theorem arith_suc_0: SUC 0 = BIT1 0
proof simp [BIT1_def] qed

theorem arith_suc_b0: !n. SUC (BIT0 n) = BIT1 n
proof intro; simp [BIT1_def, BIT0_def] qed

theorem arith_suc_b1: !n. SUC (BIT1 n) = BIT0 (SUC n)
proof intro; simp [BIT1_def, BIT0_def] qed

theorem arith_add_0l: !n. 0 + n = n
proof intro; simp qed

theorem arith_add_0r: !n. n + 0 = n
proof intro; simp qed

theorem arith_add_00: !m n. BIT0 m + BIT0 n = BIT0 (m + n)
proof intro; simp [BIT0_def, add_assoc, add_left] qed

theorem arith_add_01: !m n. BIT0 m + BIT1 n = BIT1 (m + n)
proof intro; simp [BIT0_def, BIT1_def, add_assoc, add_left] qed

theorem arith_add_10: !m n. BIT1 m + BIT0 n = BIT1 (m + n)
proof intro; simp [BIT0_def, BIT1_def, add_assoc, add_left] qed

theorem arith_add_11: !m n. BIT1 m + BIT1 n = BIT0 (SUC (m + n))
proof intro; simp [BIT0_def, BIT1_def, add_assoc, add_left] qed

theorem mult_exists: ?f. (!n. f 0 n = 0) /\ (!m n. f (SUC m) n = n + f m n)
proof
  use num_rec "\(n:num). 0" "\(g:num -> num) (m:num) n. n + g n"
  exists "g"; simp
qed

specify mult_def * mult_exists;

theorem arith_mult_0l: !n. 0 * n = 0
proof intro; simp [mult_def] qed

theorem arith_mult_0r: !n. n * 0 = 0
proof apply num_induct { simp [mult_def] } { intro; simp [mult_def] } qed

theorem mult_suc: !m n. m * SUC n = m + m * n
proof
  intro; gen "m"; apply num_induct
  { simp [mult_def] }
  { intro; simp [mult_def, add_left] }
qed

theorem arith_mult_comm: !m n. m * n = n * m
proof
  intro; gen "m"; apply num_induct
  { simp [mult_def, arith_mult_0r] }
  { intro; simp [mult_def, mult_suc] }
qed

theorem mult_add: !a b c. (a + b) * c = a * c + b * c
proof
  intro; gen "a"; apply num_induct
  { simp [mult_def] }
  { intro; simp [mult_def, add_assoc] }
qed

theorem arith_mult_add: !c a b. c * (a + b) = c * a + c * b
proof
  intro
  rewrite [arith_mult_comm]
  unfold [mult_add]
  simp
qed

theorem arith_mult_assoc: !a b c. a * (b * c) = (a * b) * c
proof
  intro; gen "a"; apply num_induct
  { simp [mult_def] }
  { intro; simp [mult_def, mult_add] }
qed

theorem arith_mult_00: !m n. BIT0 m * n = BIT0 (m * n)
proof intro; simp [BIT0_def, mult_add] qed

theorem arith_mult_11: !m n. BIT1 m * n = n + BIT0 (m * n)
proof intro; simp [BIT0_def, BIT1_def, mult_add, mult_def] qed

define <= m n = ?k. n = m + k;

theorem arith_zero_le: !n. 0 <= n
proof intro; unfold [le_def]; exists "n"; simp qed

theorem arith_le_refl: !n. n <= n
proof intro; unfold [le_def]; exists "0"; simp qed

theorem arith_eq_le: !m n. m = n ==> m <= n
proof intro; simp [arith_le_refl] qed

theorem le_trans: !a b c. a <= b ==> b <= c ==> a <= c
proof
  intro; simp_at h1 [le_def]; simp_at h2 [le_def]
  unfold [le_def]; exists "k + k'"; simp [add_assoc]
qed

theorem add_eq_self: !n k. n = n + k <=> k = 0
proof intro; gen "n"; apply num_induct { simp; split { intro; simp } { intro; simp } } { intro; simp } qed

theorem add_eq_zero: !m n. m + n = 0 <=> m = 0 /\ n = 0
proof intro; cases num_cases "m" >> simp qed

theorem arith_antisym: !m n. m <= n ==> n <= m ==> m = n
proof
  intro; unfold_at h1 [le_def]; unfold_at h2 [le_def]
  have e "n + k' = m + (k + k')" { rewrite [h1]; rewrite [add_assoc] }
  have f "m = m + (k + k')" { by [h2, e] }
  unfold_at f [add_eq_self]
  unfold_at h3 [add_eq_zero]
  unfold_at h1 [h3, add_zero]
  rewrite [h1]
qed

theorem arith_le_add: !a b c d. a <= b ==> c <= d ==> a + c <= b + d
proof
  intro; unfold_at h1 [le_def]; unfold_at h2 [le_def]
  unfold [le_def]; exists "k + k'"; simp [add_assoc, add_left]
qed

theorem arith_le_mul: !k a b. a <= b ==> k * a <= k * b
proof
  intro; unfold_at h1 [le_def]
  unfold [le_def]; exists "k * k'"; rewrite [h1]; rewrite [arith_mult_add]
qed

theorem arith_lt_le: !a b. a < b <=> SUC a <= b
proof intro; simp [lt_def, le_def] qed

theorem add_cancel [simp]: !k m n. k + m = k + n <=> m = n
proof intro; gen "k"; apply num_induct { simp } { intro; simp } qed

theorem arith_le_cancel: !a m n. a + m <= a + n <=> m <= n
proof
  intro; split
  { intro; unfold_at h1 [le_def]; unfold_at h1 [add_assoc]
    unfold_at h1 [add_cancel]; unfold [le_def]; exists "k"; assumption }
  { intro; apply arith_le_add { apply arith_le_refl } { assumption } }
qed

theorem arith_lt_total: !a b. a < b \/ b <= a
proof
  apply num_induct
  { intro; cases num_cases "b"
    { right; simp [arith_le_refl] }
    { left; simp [lt_def] } }
  { intro; cases h1 "b"
    { unfold_at h2 [lt_def]
      cases num_cases "k"
      { right; simp [arith_le_refl] }
      { left; simp [lt_def] } }
    { right; unfold_at h2 [le_def]; simp [le_def]; exists "SUC k"; simp } }
qed

theorem arith_not_lt: !a b. ~(a < b) <=> b <= a
proof
  intro; split
  { intro; cases arith_lt_total "a" "b" { absurd } { assumption } }
  { intro; unfold_at h1 [le_def]; unfold_at h2 [lt_def]
    have e "b + (k + SUC k') = (b + k) + SUC k'" { rewrite [add_assoc] }
    have f "b = b + (k + SUC k')" { by [h1, h2, e, eq_sym] }
    unfold_at f [add_eq_self]; clear h1 h2 e; simp_at h3 }
qed

theorem arith_not_le: !a b. ~(a <= b) <=> b < a
proof
  intro
  use arith_not_lt "b" "a"
  split
  { intro; cases arith_lt_total "b" "a" { assumption } { absurd } }
  { intro; meson }
qed

theorem arith_atom: !x. x = 1 * x + 0
proof intro; simp [BIT1_def, mult_def] qed

theorem arith_suc_add: !n. SUC n = 1 + n
proof intro; simp [BIT1_def] qed

theorem arith_merge: !c d x l r. (c * x + l) + (d * x + r) = (c + d) * x + (l + r)
proof intro; rewrite [mult_add]; rewrite [add_assoc, add_left] qed

theorem arith_scale: !k c x l. k * (c * x + l) = (k * c) * x + k * l
proof intro; rewrite [arith_mult_add]; rewrite [arith_mult_assoc] qed

theorem lt_intro: !a d. a < a + SUC d
proof intro; unfold [lt_def]; exists "d"; simp qed

theorem le_intro: !a d. a <= a + d
proof intro; unfold [le_def]; exists "d"; simp qed

theorem arith_lt_true: !a b d. a + SUC d = b ==> (a < b <=> T)
proof intro; use lt_intro "a" "d"; by [h1, h2, eq_sym] qed

theorem arith_le_true: !a b d. a + d = b ==> (a <= b <=> T)
proof intro; use le_intro "a" "d"; by [h1, h2, eq_sym] qed

theorem arith_lt_false: !a b d. b + d = a ==> (a < b <=> F)
proof intro; use le_intro "b" "d"; use arith_not_lt "a" "b"; by [h1, h2, h3] qed

theorem arith_le_false: !a b d. b + SUC d = a ==> (a <= b <=> F)
proof intro; use lt_intro "b" "d"; use arith_not_le "a" "b"; by [h1, h2, h3] qed

theorem arith_eq_gt: !a b d. b + SUC d = a ==> (a = b <=> F)
proof
  intro; use arith_le_false "a" "b" "d"; use arith_eq_le "a" "b"; by [h2, h3]
qed

theorem arith_eq_lt: !a b d. a + SUC d = b ==> (a = b <=> F)
proof
  intro; use arith_eq_gt "b" "a" "d"; by [h2, eq_sym]
qed

theorem arith_b0_0: BIT0 0 = 0
proof simp [BIT0_def] qed

theorem arith_assoc: !a b c. (a + b) + c = a + (b + c)
proof apply add_assoc qed

theorem arith_swap: !l a r. l + (a + r) = a + (l + r)
proof apply add_left qed

theorem test_eval: 123456789 * 987654321 = 121932631112635269 /\ 2 + 2 < 5 /\ ~(7 <= 6) /\ ~(18446744073709551616 = 18446744073709551615)
proof simp qed

theorem test_arith: !a b c. a + 2 * b < c ==> c <= 3 * a ==> b < a
proof intro; arith qed

theorem test_arith2: !x y. SUC x <= y ==> y <= x + 1 ==> y = x + 1
proof intro; arith qed

define DIV m n = @q. ?r. m = q * n + r /\ r < n;
define MOD m n = @r. ?q. m = q * n + r /\ r < n;

theorem div_less: !n q r p s. q * n + r = p * n + s ==> s < n ==> r < n ==> ~(q < p)
proof
  intro
  unfold_at h4 [lt_def]
  have e "p * n = q * n + (n + k * n)" { rewrite [h4]; rewrite [mult_add, mult_def] }
  arith
qed

theorem div_unique: !n q r p s. q * n + r = p * n + s ==> r < n ==> s < n ==> q = p /\ r = s
proof
  intro
  have q "q = p"
    { use div_less "n" "q" "r" "p" "s"
      have flip "p * n + s = q * n + r" { arith }
      use div_less "n" "p" "s" "q" "r"
      arith }
  split
  { assumption }
  { unfold_at h1 [q]; arith }
qed

theorem arith_div: !a b q r. q * b + r = a ==> r < b ==> DIV a b = q
proof
  intro; unfold [DIV_def]
  use select_ax "\q. ?r. a = q * b + r /\ r < b" "q"
  have e "?r. a = q * b + r /\ r < b" { exists "r"; conjs { arith } { assumption } }
  use h3
  have f "(@q. ?r. a = q * b + r /\ r < b) * b + r' = q * b + r" { arith }
  use div_unique "b" "@q. ?r. a = q * b + r /\ r < b" "r'" "q" "r"
  assumption
qed

theorem arith_mod: !a b q r. q * b + r = a ==> r < b ==> MOD a b = r
proof
  intro; unfold [MOD_def]
  use select_ax "\r. ?q. a = q * b + r /\ r < b" "r"
  have e "?q. a = q * b + r /\ r < b" { exists "q"; conjs { arith } { assumption } }
  use h3
  have f "q' * b + (@r. ?q. a = q * b + r /\ r < b) = q * b + r" { arith }
  use div_unique "b" "q'" "@r. ?q. a = q * b + r /\ r < b" "q" "r"
  assumption
qed

theorem test_div: DIV 4093640714 65536 = 62464 /\ MOD 4093640714 32 = 10
proof simp qed

define DIFF a b = @k. a = b + k;

theorem diff_spec: !a b. b <= a ==> a = b + DIFF a b
proof
  intro; unfold_at h1 [le_def]
  unfold [DIFF_def]
  use select_ax "\k. a = b + k" "k"
  assumption
qed

theorem arith_diff: !a b d. b + d = a ==> DIFF a b = d
proof
  intro
  have le "b <= a" { arith [arith_zero_le] }
  note s diff_spec "a" "b"
  arith
qed

theorem div_exists: !n. 0 < n ==> !m. ?q r. m = q * n + r /\ r < n
proof
  intro1; intro1; apply num_induct
  { exists "0" "0"; split { rewrite [mult_def]; simp } { assumption } }
  { intro
    note o arith_lt_total "r + 1" "n"
    cases o
    { exists "q" "r + 1"; split { arith } { assumption } }
    { exists "q + 1" "0"; split
      { have e "r + 1 = n" { arith }
        rewrite [mult_add]
        have one "1 * n = n" { arith }
        rewrite [one]; arith }
      { assumption } } }
qed

theorem div_mod: !v n. 0 < n ==> v = n * DIV v n + MOD v n /\ MOD v n < n
proof
  intro
  note ex div_exists "n"
  use ex "v"
  have eq "q * n + r = v" { arith }
  note d arith_div "v" "n" "q" "r"
  note m arith_mod "v" "n" "q" "r"
  rewrite [d, m]
  have com "n * q = q * n" { apply arith_mult_comm }
  split { rewrite [com]; arith } { assumption }
qed

theorem zero_or_more: !x. x = 0 \/ 1 <= x
proof intro; cases "1 <= x" { right; assumption } { left; arith } qed

theorem arith_half0: !x. DIV (BIT0 x) 2 = x /\ MOD (BIT0 x) 2 = 0
proof
  intro
  have bx "BIT0 x = x + x" { rewrite [BIT0_def] }
  have e "x * 2 + 0 = BIT0 x" { rewrite [bx]; arith }
  have s "0 < 2" { simp }
  split
  { apply arith_div "BIT0 x" "2" "x" "0" >> assumption }
  { apply arith_mod "BIT0 x" "2" "x" "0" >> assumption }
qed

theorem arith_half1: !x. DIV (BIT1 x) 2 = x /\ MOD (BIT1 x) 2 = 1
proof
  intro
  have bx "BIT1 x = x + x + 1" { rewrite [BIT1_def]; arith }
  have e "x * 2 + 1 = BIT1 x" { rewrite [bx]; arith }
  have s "1 < 2" { simp }
  split
  { apply arith_div "BIT1 x" "2" "x" "1" >> assumption }
  { apply arith_mod "BIT1 x" "2" "x" "1" >> assumption }
qed

theorem arith_even: !x k. 0 < k ==>
  DIV x (BIT0 k) = DIV (DIV x 2) k /\ MOD x (BIT0 k) = MOD x 2 + BIT0 (MOD (DIV x 2) k)
proof
  intro
  have p2 "0 < 2" { simp }
  note a div_mod "x" "2"
  note b div_mod "DIV x 2" "k"
  have c "k * DIV (DIV x 2) k = DIV (DIV x 2) k * k" { apply arith_mult_comm }
  unfold_at b [c]
  have bk "BIT0 k = k + k" { rewrite [BIT0_def] }
  have br "BIT0 (MOD (DIV x 2) k) = MOD (DIV x 2) k + MOD (DIV x 2) k" { rewrite [BIT0_def] }
  have d "DIV (DIV x 2) k * (k + k) = DIV (DIV x 2) k * k + DIV (DIV x 2) k * k" { apply arith_mult_add }
  have e "DIV (DIV x 2) k * BIT0 k + (MOD x 2 + BIT0 (MOD (DIV x 2) k)) = x" { rewrite [bk, br, d]; arith }
  have f "MOD x 2 + BIT0 (MOD (DIV x 2) k) < BIT0 k" { rewrite [bk, br]; arith }
  split
  { apply arith_div "x" "BIT0 k" "DIV (DIV x 2) k" "MOD x 2 + BIT0 (MOD (DIV x 2) k)" >> assumption }
  { apply arith_mod "x" "BIT0 k" "DIV (DIV x 2) k" "MOD x 2 + BIT0 (MOD (DIV x 2) k)" >> assumption }
qed

theorem arith_pos1: !j. 0 < BIT1 j
proof intro; rewrite [BIT1_def]; arith qed

theorem arith_pos0: !j. 0 < j ==> 0 < BIT0 j
proof intro; rewrite [BIT0_def]; arith qed

theorem plus_one_suc: !n. n + 1 = SUC n
proof intro; arith qed

theorem bitw_exists: ?g. (!(f:num -> num -> num) a b. g f 0 a b = 0) /\
  (!f n a b. g f (SUC n) a b = f (MOD a 2) (MOD b 2) + 2 * g f n (DIV a 2) (DIV b 2))
proof
  use num_rec "\(f:num -> num -> num) (a:num) (b:num). 0" "\(g:(num -> num -> num) -> num -> num -> num) (n:num) f a b. f (MOD a 2) (MOD b 2) + 2 * g f (DIV a 2) (DIV b 2)"
  exists "\f n. g n f"; simp
qed

specify bitw_def bitw bitw_exists;

theorem bitw_zero [simp]: !f a b. bitw f 0 a b = 0
proof simp [bitw_def] qed

theorem bitw_suc [simp]: !f n a b. bitw f (SUC n) a b = f (MOD a 2) (MOD b 2) + 2 * bitw f n (DIV a 2) (DIV b 2)
proof simp [bitw_def] qed

theorem bitw_num: !f n a b. 0 < n ==> bitw f n a b = f (MOD a 2) (MOD b 2) + 2 * bitw f (DIFF n 1) (DIV a 2) (DIV b 2)
proof
  intro
  have d "1 <= n" { arith }
  note m diff_spec "n" "1"
  have e "SUC (DIFF n 1) = n" { rewrite [arith_suc_add]; arith }
  note t bitw_suc "f" "DIFF n 1" "a" "b"
  have g "bitw f n a b = bitw f (SUC (DIFF n 1)) a b" { rewrite [e] }
  rewrite [g]; assumption
qed

define and_bit x y = x * y;

define or_bit x y = DIFF (x + y) (x * y);

define xor_bit x y = MOD (x + y) 2;

define BAND a b = bitw and_bit 64 a b;

define BOR a b = bitw or_bit 64 a b;

define BXOR a b = bitw xor_bit 64 a b;

theorem pow2_exists: ?g. g 0 = 1 /\ !n. g (SUC n) = 2 * g n
proof
  use num_rec "1" "\(m:num) (n:num). 2 * m"
  exists "g"; simp
qed

specify pow2_def pow2 pow2_exists;

theorem pow2_zero [simp]: pow2 0 = 1
proof simp [pow2_def] qed

theorem pow2_suc [simp]: !n. pow2 (SUC n) = 2 * pow2 n
proof simp [pow2_def] qed

theorem pow2_pos: !n. 0 < pow2 n
proof
  apply num_induct { simp } { intro; simp; arith }
qed

theorem half_below: !a p. a < 2 * p ==> DIV a 2 < p
proof
  intro
  have two "0 < 2" { simp }
  note d div_mod "a" "2"
  arith
qed

theorem bitw_below: !f. (!x y. x < 2 /\ y < 2 ==> f x y < 2) /\ f 0 0 = 0 ==>
  !n a b k. a < pow2 k /\ b < pow2 k ==> bitw f n a b < pow2 k
proof
  intro1; intro1
  apply num_induct
  { intro; simp; apply pow2_pos }
  { intro
    have two "0 < 2" { simp }
    note ma div_mod "a" "2"
    note mb div_mod "b" "2"
    have fb "f (MOD a 2) (MOD b 2) < 2" { apply h1 >> arith }
    cases "k = 0"
    { have k0 "k = 0" { assumption }
      have a0 "a = 0" { unfold_at h4 [k0]; simp_at h4; arith }
      have b0 "b = 0" { unfold_at h5 [k0]; simp_at h5; arith }
      have z "bitw f n 0 0 < pow2 0" { apply h3; simp }
      have dz "DIV 0 2 = 0 /\ MOD 0 2 = 0" { simp }
      rewrite [k0, a0, b0, bitw_suc, dz, h2, pow2_zero]; simp_at z; arith }
    { have k1 "1 <= k" { cases "0 < k" { arith } { have z "k = 0" { arith }; absurd } }
      note km diff_spec "k" "1"
      obtain "?j. k = SUC j" { exists "DIFF k 1"; rewrite [arith_suc_add]; arith }
      have kj "k = SUC j" { assumption }
      have pa "a < 2 * pow2 j" { unfold_at h4 [kj, pow2_suc]; assumption }
      have pb "b < 2 * pow2 j" { unfold_at h5 [kj, pow2_suc]; assumption }
      have qa "DIV a 2 < pow2 j" { apply half_below; assumption }
      have qb "DIV b 2 < pow2 j" { apply half_below; assumption }
      have ih "bitw f n (DIV a 2) (DIV b 2) < pow2 j" { apply h3 >> assumption }
      rewrite [kj, bitw_suc, pow2_suc]; arith } }
qed

theorem pow2_num: !n. 0 < n ==> pow2 n = 2 * pow2 (DIFF n 1)
proof
  intro
  have d "1 <= n" { arith }
  note m diff_spec "n" "1"
  have e "SUC (DIFF n 1) = n" { rewrite [arith_suc_add]; arith }
  have g "pow2 n = pow2 (SUC (DIFF n 1))" { rewrite [e] }
  rewrite [g, pow2_suc]
qed

theorem pow2_8: pow2 8 = 256
proof simp [pow2_num] qed

theorem pow2_32: pow2 32 = 4294967296
proof simp [pow2_num] qed

theorem pow2_64: pow2 64 = 18446744073709551616
proof simp [pow2_num] qed

theorem bit_cases: !x. x < 2 ==> x = 0 \/ x = 1
proof intro; cases "x < 1" { left; arith } { right; arith } qed

theorem and_bit2: !x y. x < 2 /\ y < 2 ==> and_bit x y < 2
proof intro; use bit_cases "x"; use bit_cases "y"; cases h3 >> cases h4 >> simp [and_bit_def] qed

theorem or_bit2: !x y. x < 2 /\ y < 2 ==> or_bit x y < 2
proof intro; use bit_cases "x"; use bit_cases "y"; cases h3 >> cases h4 >> simp [or_bit_def] qed

theorem xor_bit2: !x y. x < 2 /\ y < 2 ==> xor_bit x y < 2
proof intro; unfold [xor_bit_def]; have two "0 < 2" { simp }; note m div_mod "x + y" "2"; arith qed

theorem band_le: !n a b. bitw and_bit n a b <= a
proof
  apply num_induct
  { intro; simp; apply arith_zero_le }
  { intro
    have two "0 < 2" { simp }
    note ma div_mod "a" "2"
    note mb div_mod "b" "2"
    have ih "bitw and_bit n (DIV a 2) (DIV b 2) <= DIV a 2" { apply h1 }
    have lo "and_bit (MOD a 2) (MOD b 2) <= MOD a 2"
      { have bc "MOD b 2 = 0 \/ MOD b 2 = 1" { apply bit_cases; arith }
        cases bc { have z "MOD b 2 = 0" { assumption }; rewrite [z, and_bit_def]; arith } { have o "MOD b 2 = 1" { assumption }; rewrite [o, and_bit_def]; arith } }
    rewrite [bitw_suc]; arith }
qed

theorem bitw_comm: !f. (!x y. f x y = f y x) ==> !n a b. bitw f n a b = bitw f n b a
proof
  intro1; intro1
  apply num_induct
  { intro; simp }
  { intro; rewrite [bitw_suc]
    have c "f (MOD a 2) (MOD b 2) = f (MOD b 2) (MOD a 2)" { apply h1 }
    have d "bitw f n (DIV a 2) (DIV b 2) = bitw f n (DIV b 2) (DIV a 2)" { apply h2 }
    rewrite [c, d] }
qed

theorem bitw_width: !f. (!x y. x < 2 /\ y < 2 ==> f x y < 2) ==> !n a b. bitw f n a b < pow2 n
proof
  intro1; intro1
  apply num_induct
  { intro; simp }
  { intro
    have two "0 < 2" { simp }
    note ma div_mod "a" "2"
    note mb div_mod "b" "2"
    have fb "f (MOD a 2) (MOD b 2) < 2" { apply h1 >> arith }
    have ih "bitw f n (DIV a 2) (DIV b 2) < pow2 n" { apply h2 }
    rewrite [bitw_suc, pow2_suc]; arith }
qed

theorem bitw_caps: !f. (!x y. x < 2 /\ y < 2 ==> f x y < 2) /\ f 0 0 = 0 ==> !a b.
  bitw f 64 a b < 18446744073709551616 /\
  (a < 256 /\ b < 256 ==> bitw f 64 a b < 256) /\
  (a < 4294967296 /\ b < 4294967296 ==> bitw f 64 a b < 4294967296)
proof
  intro1; intro1; intro1; intro1
  note low bitw_below "f"
  note all bitw_width "f"
  conjs
  { have g "bitw f 64 a b < pow2 64" { apply all; assumption }
    unfold_at g [pow2_64]; assumption }
  { intro
    have g "bitw f 64 a b < pow2 8" { apply low { rewrite [pow2_8]; assumption } { rewrite [pow2_8]; assumption } }
    unfold_at g [pow2_8]; assumption }
  { intro
    have g "bitw f 64 a b < pow2 32" { apply low { rewrite [pow2_32]; assumption } { rewrite [pow2_32]; assumption } }
    unfold_at g [pow2_32]; assumption }
qed

theorem band_facts: !a b. BAND a b <= a /\ BAND a b <= b /\ BAND a b < 18446744073709551616 /\
  (a < 256 /\ b < 256 ==> BAND a b < 256) /\
  (a < 4294967296 /\ b < 4294967296 ==> BAND a b < 4294967296)
proof
  intro; unfold [BAND_def]
  note cm bitw_comm "and_bit"
  have sw "bitw and_bit 64 a b = bitw and_bit 64 b a" { apply cm; intro; unfold [and_bit_def]; apply arith_mult_comm }
  note caps bitw_caps "and_bit"
  have cs "bitw and_bit 64 a b < 18446744073709551616 /\ (a < 256 /\ b < 256 ==> bitw and_bit 64 a b < 256) /\ (a < 4294967296 /\ b < 4294967296 ==> bitw and_bit 64 a b < 4294967296)"
    { apply caps; { intro; apply and_bit2 >> assumption } { simp [and_bit_def] } }
  conjs
  { apply band_le }
  { rewrite [sw]; apply band_le }
  { cases cs; assumption }
  { cases cs; assumption }
  { cases cs; assumption }
qed

theorem bor_facts: !a b. BOR a b < 18446744073709551616 /\
  (a < 256 /\ b < 256 ==> BOR a b < 256) /\
  (a < 4294967296 /\ b < 4294967296 ==> BOR a b < 4294967296)
proof
  intro; unfold [BOR_def]
  apply bitw_caps; { intro; apply or_bit2 >> assumption } { simp [or_bit_def] }
qed

theorem bxor_facts: !a b. BXOR a b < 18446744073709551616 /\
  (a < 256 /\ b < 256 ==> BXOR a b < 256) /\
  (a < 4294967296 /\ b < 4294967296 ==> BXOR a b < 4294967296)
proof
  intro; unfold [BXOR_def]
  apply bitw_caps; { intro; apply xor_bit2 >> assumption } { simp [xor_bit_def] }
qed
