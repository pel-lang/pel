theorem alim_most: !sf. alim sf <= WORD
proof intro; cases "sf = 0" { simp [alim_def, WORD_def] } { simp [alim_def]; arith } qed

theorem sum_fits: !sf x w. x + w < alim sf ==> MOD (asum sf 0 x w F) (alim sf) = x + w
proof intro; simp [asum_def]; apply arith_mod "x + w" "alim sf" "0" "x + w" >> arith qed

theorem sum_low: !x w. MOD (asum 0 0 x w F) (alim 0) = MOD (x + w) 4294967296
proof intro; simp [asum_def, alim_def] qed

theorem sum_word: !x w. MOD (asum 1 0 x w F) (alim 1) = MOD (x + w) 18446744073709551616
proof intro; simp [asum_def, alim_def, WORD_def] qed

theorem minus_fits: !sf x k. k <= x ==> x < alim sf ==> MOD (asum sf 1 x k T) (alim sf) = DIFF x k
proof
  intro
  have flip "MOD k (alim sf) = k" { apply arith_mod "k" "alim sf" "0" "k" >> arith }
  have sum "asum sf 1 x k T = x + DIFF (alim sf) k"
  { unfold [asum_def, anot_def]; rewrite [flip]; simp; { arith | { diffs; arith } } }
  rewrite [sum]
  apply arith_mod "x + DIFF (alim sf) k" "alim sf" "1" "DIFF x k" >> { diffs; arith }
qed

theorem minus_low: !x k. x < 4294967296 ==> k < 4294967296 ==> MOD (asum 0 1 x k T) (alim 0) = MOD (DIFF (x + 4294967296) k) 4294967296
proof
  intro
  have flip "MOD k 4294967296 = k" { apply arith_mod "k" "4294967296" "0" "k" >> arith }
  have sum "asum 0 1 x k T = DIFF (x + 4294967296) k"
  { unfold [asum_def, anot_def]; simp [alim_def, flip]; { arith | { diffs; arith } } }
  rewrite [sum]; simp [alim_def]
qed

theorem minus_word: !x k. x < WORD ==> k < WORD ==> MOD (asum 1 1 x k T) (alim 1) = WSUB x k
proof
  intro
  have flip "MOD k WORD = k" { apply within_word; assumption }
  have sum "asum 1 1 x k T = x + DIFF WORD k"
  { unfold [asum_def, anot_def]; simp [alim_def, flip]; unfold_at h1 [WORD_def]; unfold_at h2 [WORD_def]; unfold [WORD_def]; diffs; arith }
  rewrite [sum, WSUB_def]; simp [alim_def]
qed

theorem shift_none: !sf y. y < alim sf ==> ashift sf 0 y 0 = y
proof intro; simp [ashift_def, pow2_num]; apply arith_mod "y * 1" "alim sf" "0" "y" >> arith qed

theorem shift_fits: !sf y a n. pow2 a = n ==> y * n < alim sf ==> ashift sf 0 y a = y * n
proof intro; simp [ashift_def, h1]; apply arith_mod "y * n" "alim sf" "0" "y * n" >> arith qed

theorem shift_low: !y a n. pow2 a = n ==> ashift 0 0 y a = MOD (y * n) 4294967296
proof intro; simp [ashift_def, alim_def, h1] qed

theorem shift_word: !y a n. pow2 a = n ==> ashift 1 0 y a = MOD (y * n) 18446744073709551616
proof intro; simp [ashift_def, alim_def, WORD_def, h1] qed

theorem shift_down: !sf y a n. pow2 a = n ==> ashift sf 1 y a = DIV y n
proof intro; simp [ashift_def, h1] qed

theorem slid_plain: !sf y a n. pow2 a = n ==> y < DIV (alim sf) 2 ==> aasr sf y a = DIV y n
proof intro; have no "aneg sf y = F" { unfold [aneg_def]; split >> intro >> { arith | absurd } }; simp [aasr_def, no, h1] qed

theorem shift_slid: !sf y a. ashift sf 2 y a = aasr sf y a
proof intro; simp [ashift_def] qed

theorem and_same: !sf op x k. ~(op = 1) ==> ~(op = 2) ==> x < alim sf ==> MOD (alog op x k) (alim sf) = BAND x k
proof
  intro; have one "(op = 1) = F" { simp }; have two "(op = 2) = F" { simp }
  note facts band_facts "x" "k"
  simp [alog_def, one, two]; apply arith_mod "BAND x k" "alim sf" "0" "BAND x k" >> arith
qed

theorem or_same: !sf x k. x < alim sf ==> k < alim sf ==> MOD (alog 1 x k) (alim sf) = BOR x k
proof
  intro; note facts bor_facts "x" "k"; cases facts; simp [alog_def]
  have small "BOR x k < alim sf"
  { cases "sf = 0"
    { have limit "alim sf = 4294967296" { simp [alim_def] }
      have one "x < 4294967296" { arith }
      have two "k < 4294967296" { arith }
      rewrite [limit]; apply h5; conjs >> assumption }
    { simp [alim_def, WORD_def]; arith } }
  apply arith_mod "BOR x k" "alim sf" "0" "BOR x k" >> arith
qed

theorem xor_same: !sf x k. x < alim sf ==> k < alim sf ==> MOD (alog 2 x k) (alim sf) = BXOR x k
proof
  intro; note facts bxor_facts "x" "k"; cases facts; simp [alog_def]
  have small "BXOR x k < alim sf"
  { cases "sf = 0"
    { have limit "alim sf = 4294967296" { simp [alim_def] }
      have one "x < 4294967296" { arith }
      have two "k < 4294967296" { arith }
      rewrite [limit]; apply h5; conjs >> assumption }
    { simp [alim_def, WORD_def]; arith } }
  apply arith_mod "BXOR x k" "alim sf" "0" "BXOR x k" >> arith
qed

theorem or_none: !sf k. k < alim sf ==> MOD (alog 1 0 k) (alim sf) = k
proof intro; have same "BOR 0 k = k" { apply or_nothing; have most "alim sf <= WORD" { apply alim_most }; arith }; simp [alog_def, same]; apply arith_mod "k" "alim sf" "0" "k" >> arith qed

theorem same_bits: !k x. bitw xor_bit k x x = 0
proof
  apply num_induct
  { intro; rewrite [bitw_def] }
  { intro; have two "MOD (MOD x 2 + MOD x 2) 2 = 0" { arith }; rewrite [bitw_def]; simp [h1, xor_bit_def, two] }
qed

theorem half_sum: !u m. u < 2 ==> MOD (u + 2 * m) 2 = u /\ DIV (u + 2 * m) 2 = m
proof intro; split { apply arith_mod "u + 2 * m" "2" "m" "u" >> arith } { apply arith_div "u + 2 * m" "2" "m" "u" >> arith } qed

theorem back_bit: !u v. u < 2 ==> v < 2 ==> xor_bit (xor_bit u v) u = v /\ xor_bit u 0 = u
proof
  intro; have one "u = 0 \/ u = 1" { arith }; have two "v = 0 \/ v = 1" { arith }
  cases one >> { cases two >> { split >> { simp [xor_bit_def]; arith } } }
qed

theorem xor_turns: !n a b. b < pow2 n ==> bitw xor_bit n (bitw xor_bit n a b) a = b
proof
  apply num_induct
  { intro; unfold_at h1 [pow2_zero]; rewrite [bitw_def]; arith }
  { intro; unfold_at h2 [pow2_suc]
    have two "0 < 2" { simp }
    note ma div_mod "a" "2"
    note mb div_mod "b" "2"
    have small "DIV b 2 < pow2 n" { arith }
    have ih "bitw xor_bit n (bitw xor_bit n (DIV a 2) (DIV b 2)) (DIV a 2) = DIV b 2" { apply h1; assumption }
    have bit "xor_bit (MOD a 2) (MOD b 2) < 2" { apply xor_bit2; arith }
    have both "MOD (xor_bit (MOD a 2) (MOD b 2) + 2 * bitw xor_bit n (DIV a 2) (DIV b 2)) 2 = xor_bit (MOD a 2) (MOD b 2) /\ DIV (xor_bit (MOD a 2) (MOD b 2) + 2 * bitw xor_bit n (DIV a 2) (DIV b 2)) 2 = bitw xor_bit n (DIV a 2) (DIV b 2)" { apply half_sum; assumption }
    cases both
    have own "xor_bit (xor_bit (MOD a 2) (MOD b 2)) (MOD a 2) = MOD b 2 /\ xor_bit (MOD a 2) 0 = MOD a 2" { apply back_bit >> arith }
    cases own
    rewrite [bitw_suc]
    rewrite [h3, h4, h5, ih]; arith }
qed

theorem xor_back: !a b. b < WORD ==> BXOR (BXOR a b) a = b
proof intro; have w "WORD = pow2 64" { apply word_size }; unfold_at h1 [w]; rewrite [BXOR_def]; apply xor_turns; assumption qed

theorem xor_away: !a b. b < WORD ==> BXOR (BXOR b a) a = b
proof intro; note turned bxor_comm "b" "a"; rewrite [turned]; apply xor_back; assumption qed

theorem xor_nothing: !a. a < WORD ==> BXOR a 0 = a /\ BXOR 0 a = a
proof
  intro; have one "BXOR (BXOR 0 a) 0 = a" { apply xor_back; assumption }
  have two "BXOR (BXOR a 0) 0 = a" { apply xor_away; assumption }
  have own "BXOR 0 (BXOR a 0) = a" { note c bxor_comm "0" "BXOR a 0"; rewrite [c]; assumption }
  have none "BXOR (BXOR a a) a = a" { apply xor_back; assumption }
  have self "BXOR a a = 0" { rewrite [BXOR_def]; apply same_bits }
  unfold_at none [self]
  split { note c bxor_comm "a" "0"; rewrite [c]; assumption } { assumption }
qed

theorem back_first: !a b. b < alim 1 ==> BXOR (BXOR a b) a = b
proof intro; apply xor_back; have top "alim 1 = WORD" { unfold [alim_def]; simp }; unfold_at h1 [top]; assumption qed

theorem back_last: !a b. b < alim 1 ==> BXOR (BXOR b a) a = b
proof intro; apply xor_away; have top "alim 1 = WORD" { unfold [alim_def]; simp }; unfold_at h1 [top]; assumption qed

theorem turn_first: !a b. b < alim 1 ==> BXOR a (BXOR a b) = b
proof intro; note c bxor_comm "a" "BXOR a b"; rewrite [c]; apply back_first; assumption qed

theorem turn_last: !a b. b < alim 1 ==> BXOR a (BXOR b a) = b
proof intro; note c bxor_comm "a" "BXOR b a"; rewrite [c]; apply back_last; assumption qed

theorem mix_last: !a. a < alim 1 ==> BXOR a 0 = a
proof intro; have most "a < WORD" { have top "alim 1 = WORD" { unfold [alim_def]; simp }; unfold_at h1 [top]; assumption }; have both "BXOR a 0 = a /\ BXOR 0 a = a" { apply xor_nothing; assumption }; cases both; assumption qed

theorem bits_bit: !k c. k < 64 ==> BAND (pow2 k) c = pow2 k * MOD (DIV c (pow2 k)) 2
proof
  intro
  have two "pow2 1 = 2" { simp [pow2_num] }
  have more "pow2 1 <= pow2 (DIFF 64 k)" { apply pow2_mono; diffs; arith }
  have some "0 < pow2 k" { apply pow2_pos }
  have full "k + DIFF 64 k = 64" { diffs; arith }
  have room "1 < pow2 (DIFF 64 k)" { unfold_at more [two]; arith }
  have own "pow2 k = pow2 k" { rewrite [reflexive] }
  have go "BAND c (pow2 k * 1) = pow2 k * BAND (DIV c (pow2 k)) 1" { apply mask_skip "c" "k" "DIFF 64 k" "pow2 k" "1" >> assumption }
  have last "BAND (DIV c (pow2 k)) 1 = MOD (DIV c (pow2 k)) 2" { apply mask_low "DIV c (pow2 k)" "1" "2" "1" >> { assumption | arith } }
  have turn "BAND (pow2 k) c = BAND c (pow2 k)" { apply band_comm }
  have plain "pow2 k * 1 = pow2 k" { arith }
  unfold_at go [plain, last]
  rewrite [turn]; assumption
qed

theorem bits_low: !k. k < 32 ==> MOD (pow2 k) 4294967296 = pow2 k
proof
  intro
  have high "pow2 k <= pow2 31" { apply pow2_mono; arith }
  have top "pow2 31 = 2147483648" { simp [pow2_num] }
  apply arith_mod "pow2 k" "4294967296" "0" "pow2 k" >> { unfold_at high [top]; arith }
qed

theorem bits_word: !k. k < 64 ==> MOD (pow2 k) 18446744073709551616 = pow2 k
proof
  intro
  have high "pow2 k <= pow2 63" { apply pow2_mono; arith }
  have top "pow2 63 = 9223372036854775808" { simp [pow2_num] }
  apply arith_mod "pow2 k" "18446744073709551616" "0" "pow2 k" >> { unfold_at high [top]; arith }
qed

theorem bits_in: !v a k c. v = BAND a c ==> a = pow2 k ==> k < 64 ==> ~(MOD (DIV c (pow2 k)) 2 = 0) ==> ~(v = 0)
proof
  intro
  have all "BAND (pow2 k) c = pow2 k * MOD (DIV c (pow2 k)) 2" { apply bits_bit; assumption }
  have some "0 < pow2 k" { apply pow2_pos }
  have one "v = BAND a c" { assumption }
  have two "a = pow2 k" { assumption }
  have value "v = pow2 k * MOD (DIV c (pow2 k)) 2" { rewrite [one, two]; assumption }
  have least "MOD (DIV c (pow2 k)) 2 = 1" { arith }
  have whole "v = pow2 k * 1" { unfold_at value [least]; assumption }
  arith
qed

theorem bits_out: !v a k c. v = BAND a c ==> a = pow2 k ==> k < 64 ==> MOD (DIV c (pow2 k)) 2 = 0 ==> v = 0
proof
  intro
  have all "BAND (pow2 k) c = pow2 k * MOD (DIV c (pow2 k)) 2" { apply bits_bit; assumption }
  have some "0 < pow2 k" { apply pow2_pos }
  have one "v = BAND a c" { assumption }
  have two "a = pow2 k" { assumption }
  have value "v = pow2 k * MOD (DIV c (pow2 k)) 2" { rewrite [one, two]; assumption }
  have none "MOD (DIV c (pow2 k)) 2 = 0" { assumption }
  rewrite [value, none]; arith
qed

theorem bits_has: !v a k c. v = BAND a c ==> a = pow2 k ==> k < 64 ==> ~(v = 0) ==> ~(MOD (DIV c (pow2 k)) 2 = 0)
proof
  intro
  have all "BAND (pow2 k) c = pow2 k * MOD (DIV c (pow2 k)) 2" { apply bits_bit; assumption }
  have some "0 < pow2 k" { apply pow2_pos }
  have one "v = BAND a c" { assumption }
  have two "a = pow2 k" { assumption }
  have value "v = pow2 k * MOD (DIV c (pow2 k)) 2" { rewrite [one, two]; assumption }
  intro
  have none "MOD (DIV c (pow2 k)) 2 = 0" { assumption }
  have zero "v = 0" { rewrite [value, none]; arith }
  absurd
qed

theorem bits_lacks: !v a k c. v = BAND a c ==> a = pow2 k ==> k < 64 ==> v = 0 ==> MOD (DIV c (pow2 k)) 2 = 0
proof
  intro
  have all "BAND (pow2 k) c = pow2 k * MOD (DIV c (pow2 k)) 2" { apply bits_bit; assumption }
  have some "0 < pow2 k" { apply pow2_pos }
  have one "v = BAND a c" { assumption }
  have two "a = pow2 k" { assumption }
  have value "v = pow2 k * MOD (DIV c (pow2 k)) 2" { rewrite [one, two]; assumption }
  cases "MOD (DIV c (pow2 k)) 2 = 0" { assumption }
  { have least "MOD (DIV c (pow2 k)) 2 = 1" { arith }
    have whole "v = pow2 k * 1" { unfold_at value [least]; assumption }
    arith }
qed

theorem borrow_low: !x c. x < 4294967296 ==> x <= c ==> ~(MOD (DIV (MOD (x + 4294967295) 4294967296) c) 2 = 0) ==> x = 0
proof
  intro
  cases "x = 0" { assumption }
  { have one "MOD (x + 4294967295) 4294967296 = DIFF x 1" { apply arith_mod "x + 4294967295" "4294967296" "1" "DIFF x 1" >> { diffs; arith } }
    have none "DIV (DIFF x 1) c = 0" { apply arith_div "DIFF x 1" "c" "0" "DIFF x 1" >> { arith | { diffs; arith } } }
    have last "MOD (DIV (MOD (x + 4294967295) 4294967296) c) 2 = 0" { rewrite [one, none]; arith }
    absurd }
qed

theorem borrow_word: !x c. x < 18446744073709551616 ==> x <= c ==> ~(MOD (DIV (MOD (x + 18446744073709551615) 18446744073709551616) c) 2 = 0) ==> x = 0
proof
  intro
  cases "x = 0" { assumption }
  { have one "MOD (x + 18446744073709551615) 18446744073709551616 = DIFF x 1" { apply arith_mod "x + 18446744073709551615" "18446744073709551616" "1" "DIFF x 1" >> { diffs; arith } }
    have none "DIV (DIFF x 1) c = 0" { apply arith_div "DIFF x 1" "c" "0" "DIFF x 1" >> { arith | { diffs; arith } } }
    have last "MOD (DIV (MOD (x + 18446744073709551615) 18446744073709551616) c) 2 = 0" { rewrite [one, none]; arith }
    absurd }
qed

theorem xor_both: !x. BXOR x x = 0
proof intro; rewrite [BXOR_def]; apply same_bits qed

theorem or_both: BOR 0 0 = 0
proof apply or_nothing; rewrite [WORD_def]; arith qed

theorem xor_equal: !a b. a < WORD ==> b < WORD ==> BXOR a b = 0 ==> a = b
proof
  intro
  have none "BXOR a b = 0" { assumption }
  have back "BXOR (BXOR a b) a = b" { apply xor_back; assumption }
  have both "BXOR a 0 = a /\ BXOR 0 a = a" { apply xor_nothing; assumption }
  cases both
  have own "BXOR 0 a = a" { assumption }
  unfold_at back [none, own]; assumption
qed

theorem mix_first: !a. a < alim 1 ==> BXOR 0 a = a
proof intro; have most "a < WORD" { have top "alim 1 = WORD" { unfold [alim_def]; simp }; unfold_at h1 [top]; assumption }; have both "BXOR a 0 = a /\ BXOR 0 a = a" { apply xor_nothing; assumption }; cases both; assumption qed

theorem or_last: !a. a < alim 1 ==> BOR a 0 = a
proof intro; have most "a < WORD" { have top "alim 1 = WORD" { unfold [alim_def]; simp }; unfold_at h1 [top]; assumption }; note c bor_comm "a" "0"; rewrite [c]; apply or_nothing; assumption qed

theorem apart_room: !a m b n. separate a m b n ==> 0 < m ==> a + m <= WORD ==> b + n <= WORD ==> n <= WSUB a b
proof
  intro; unfold_at h1 [separate_def]; unfold [WSUB_def]; unfold_at h3 [WORD_def]; unfold_at h4 [WORD_def]; unfold [WORD_def]
  have whole "18446744073709551616 = b + DIFF 18446744073709551616 b" { diffs; arith }
  cases h1
  { arith }
  { arith }
  { arith }
  { have over "MOD (a + DIFF 18446744073709551616 b) 18446744073709551616 = DIFF a b" { apply arith_mod "a + DIFF 18446744073709551616 b" "18446744073709551616" "1" "DIFF a b" >> { diffs; arith } }; rewrite [over]; diffs; arith }
qed

theorem parts_apart: !p n q m a k s w. separate p n q m ==> p <= a ==> a + k <= p + n ==> q <= s ==> s + w <= q + m ==> 0 < k ==> 0 < w ==>
  a + k <= s \/ s + w <= a
proof
  intro; have some "~(n = 0) /\ ~(m = 0)" { split >> arith }; cases some
  have all "n = 0 \/ m = 0 \/ p + n <= q \/ q + m <= p" { have own "separate p n q m" { assumption }; unfold_at own [separate_def]; assumption }
  cases all >> { { left; arith } | { right; arith } | arith | absurd }
qed

theorem or_twice_bit: !u v. u < 2 ==> v < 2 ==> or_bit (or_bit u v) u = or_bit u v
proof
  intro; have one "u = 0 \/ u = 1" { arith }; have two "v = 0 \/ v = 1" { arith }
  cases one >> { cases two >> { simp [or_bit_def] } }
qed

theorem or_turns: !n a b. bitw or_bit n (bitw or_bit n a b) a = bitw or_bit n a b
proof
  apply num_induct
  { intro; rewrite [bitw_def] }
  { intro
    have two "0 < 2" { simp }
    note ma div_mod "a" "2"
    note mb div_mod "b" "2"
    have ih "bitw or_bit n (bitw or_bit n (DIV a 2) (DIV b 2)) (DIV a 2) = bitw or_bit n (DIV a 2) (DIV b 2)" { apply h1 }
    have bit "or_bit (MOD a 2) (MOD b 2) < 2" { apply or_bit2; arith }
    have both "MOD (or_bit (MOD a 2) (MOD b 2) + 2 * bitw or_bit n (DIV a 2) (DIV b 2)) 2 = or_bit (MOD a 2) (MOD b 2) /\ DIV (or_bit (MOD a 2) (MOD b 2) + 2 * bitw or_bit n (DIV a 2) (DIV b 2)) 2 = bitw or_bit n (DIV a 2) (DIV b 2)" { apply half_sum; assumption }
    cases both
    have own "or_bit (or_bit (MOD a 2) (MOD b 2)) (MOD a 2) = or_bit (MOD a 2) (MOD b 2)" { apply or_twice_bit >> arith }
    rewrite [bitw_suc]
    rewrite [h2, h3, own, ih] }
qed

theorem or_apart: !k c y. pow2 k = c ==> c <= 9223372036854775808 ==> k < 64 ==> y < c ==> BOR c y = c + y
proof
  intro; have full "pow2 64 = 18446744073709551616" { simp [pow2_num] }
  have raw "BOR (1 * pow2 k) y = 1 * pow2 k + y" { apply bor_disjoint >> { arith | { rewrite [h1]; arith } | { rewrite [h1, full]; arith } } }
  have one "1 * c = c" { arith }
  unfold_at raw [h1, one]; assumption
qed

theorem sum_apart: !k c x y. pow2 k = c ==> k < 64 ==> x < c ==> MOD y c = 0 ==> y < 18446744073709551616 ==> BOR y x = y + x
proof
  intro; have full "pow2 64 = 18446744073709551616" { simp [pow2_num] }
  have pos "0 < c" { note p pow2_pos "k"; arith }
  have turned "DIV y c * c = c * DIV y c" { apply arith_mult_comm }
  have parts "DIV y c * c = y" { note both arith_div_mod "y" "c"; rewrite [turned]; arith }
  have raw "BOR (DIV y c * pow2 k) x = DIV y c * pow2 k + x" { apply bor_disjoint >> { arith | { rewrite [h1]; assumption } | { rewrite [h1, parts, full]; assumption } } }
  unfold_at raw [h1, parts]; assumption
qed

theorem apart_sum: !k c x y. pow2 k = c ==> k < 64 ==> x < c ==> MOD y c = 0 ==> y < 18446744073709551616 ==> BOR x y = x + y
proof intro; have own "BOR y x = y + x" { apply sum_apart "k" "c" >> assumption }; note turned bor_comm "x" "y"; rewrite [turned, own]; arith qed

theorem row_2: !(h:num -> num) a b0 b1 v. h a = b0 ==> h (a + 1) = b1 ==> b0 + 256 * b1 = v ==> load 2 h a = v
proof
  intro
  have step "!m n a. m = SUC n ==> load m h a = h a + 256 * load n h (a + 1)" { intro; have own "m = SUC n" { assumption }; rewrite [own, load_def] }
  have s0 "load 2 h (a + 0) = h (a + 0) + 256 * load 1 h (a + 1)" { have one "load 2 h (a + 0) = h (a + 0) + 256 * load 1 h ((a + 0) + 1)" { apply step; simp }; have next "(a + 0) + 1 = a + 1" { arith }; unfold_at one [next]; assumption }
  have s1 "load 1 h (a + 1) = h (a + 1) + 256 * load 0 h (a + 2)" { have one "load 1 h (a + 1) = h (a + 1) + 256 * load 0 h ((a + 1) + 1)" { apply step; simp }; have next "(a + 1) + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have none "load 0 h (a + 2) = 0" { rewrite [load_def] }
  have zero "a + 0 = a" { arith }
  unfold_at s0 [zero]
  have s0 "load 2 h a = h a + 256 * load 1 h (a + 1)" { assumption }
  have o0 "h a = b0" { assumption }
  have o1 "h (a + 1) = b1" { assumption }
  rewrite [s0, s1, none, o0, o1]
  arith
qed

theorem row_4: !(h:num -> num) a b0 b1 b2 b3 v. h a = b0 ==> h (a + 1) = b1 ==> h (a + 2) = b2 ==> h (a + 3) = b3 ==> b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = v ==> load 4 h a = v
proof
  intro
  have step "!m n a. m = SUC n ==> load m h a = h a + 256 * load n h (a + 1)" { intro; have own "m = SUC n" { assumption }; rewrite [own, load_def] }
  have s0 "load 4 h (a + 0) = h (a + 0) + 256 * load 3 h (a + 1)" { have one "load 4 h (a + 0) = h (a + 0) + 256 * load 3 h ((a + 0) + 1)" { apply step; simp }; have next "(a + 0) + 1 = a + 1" { arith }; unfold_at one [next]; assumption }
  have s1 "load 3 h (a + 1) = h (a + 1) + 256 * load 2 h (a + 2)" { have one "load 3 h (a + 1) = h (a + 1) + 256 * load 2 h ((a + 1) + 1)" { apply step; simp }; have next "(a + 1) + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have s2 "load 2 h (a + 2) = h (a + 2) + 256 * load 1 h (a + 3)" { have one "load 2 h (a + 2) = h (a + 2) + 256 * load 1 h ((a + 2) + 1)" { apply step; simp }; have next "(a + 2) + 1 = a + 3" { arith }; unfold_at one [next]; assumption }
  have s3 "load 1 h (a + 3) = h (a + 3) + 256 * load 0 h (a + 4)" { have one "load 1 h (a + 3) = h (a + 3) + 256 * load 0 h ((a + 3) + 1)" { apply step; simp }; have next "(a + 3) + 1 = a + 4" { arith }; unfold_at one [next]; assumption }
  have none "load 0 h (a + 4) = 0" { rewrite [load_def] }
  have zero "a + 0 = a" { arith }
  unfold_at s0 [zero]
  have s0 "load 4 h a = h a + 256 * load 3 h (a + 1)" { assumption }
  have o0 "h a = b0" { assumption }
  have o1 "h (a + 1) = b1" { assumption }
  have o2 "h (a + 2) = b2" { assumption }
  have o3 "h (a + 3) = b3" { assumption }
  rewrite [s0, s1, s2, s3, none, o0, o1, o2, o3]
  arith
qed

theorem row_8: !(h:num -> num) a b0 b1 b2 b3 b4 b5 b6 b7 v. h a = b0 ==> h (a + 1) = b1 ==> h (a + 2) = b2 ==> h (a + 3) = b3 ==> h (a + 4) = b4 ==> h (a + 5) = b5 ==> h (a + 6) = b6 ==> h (a + 7) = b7 ==> b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 + 72057594037927936 * b7 = v ==> load 8 h a = v
proof
  intro
  have step "!m n a. m = SUC n ==> load m h a = h a + 256 * load n h (a + 1)" { intro; have own "m = SUC n" { assumption }; rewrite [own, load_def] }
  have s0 "load 8 h (a + 0) = h (a + 0) + 256 * load 7 h (a + 1)" { have one "load 8 h (a + 0) = h (a + 0) + 256 * load 7 h ((a + 0) + 1)" { apply step; simp }; have next "(a + 0) + 1 = a + 1" { arith }; unfold_at one [next]; assumption }
  have s1 "load 7 h (a + 1) = h (a + 1) + 256 * load 6 h (a + 2)" { have one "load 7 h (a + 1) = h (a + 1) + 256 * load 6 h ((a + 1) + 1)" { apply step; simp }; have next "(a + 1) + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have s2 "load 6 h (a + 2) = h (a + 2) + 256 * load 5 h (a + 3)" { have one "load 6 h (a + 2) = h (a + 2) + 256 * load 5 h ((a + 2) + 1)" { apply step; simp }; have next "(a + 2) + 1 = a + 3" { arith }; unfold_at one [next]; assumption }
  have s3 "load 5 h (a + 3) = h (a + 3) + 256 * load 4 h (a + 4)" { have one "load 5 h (a + 3) = h (a + 3) + 256 * load 4 h ((a + 3) + 1)" { apply step; simp }; have next "(a + 3) + 1 = a + 4" { arith }; unfold_at one [next]; assumption }
  have s4 "load 4 h (a + 4) = h (a + 4) + 256 * load 3 h (a + 5)" { have one "load 4 h (a + 4) = h (a + 4) + 256 * load 3 h ((a + 4) + 1)" { apply step; simp }; have next "(a + 4) + 1 = a + 5" { arith }; unfold_at one [next]; assumption }
  have s5 "load 3 h (a + 5) = h (a + 5) + 256 * load 2 h (a + 6)" { have one "load 3 h (a + 5) = h (a + 5) + 256 * load 2 h ((a + 5) + 1)" { apply step; simp }; have next "(a + 5) + 1 = a + 6" { arith }; unfold_at one [next]; assumption }
  have s6 "load 2 h (a + 6) = h (a + 6) + 256 * load 1 h (a + 7)" { have one "load 2 h (a + 6) = h (a + 6) + 256 * load 1 h ((a + 6) + 1)" { apply step; simp }; have next "(a + 6) + 1 = a + 7" { arith }; unfold_at one [next]; assumption }
  have s7 "load 1 h (a + 7) = h (a + 7) + 256 * load 0 h (a + 8)" { have one "load 1 h (a + 7) = h (a + 7) + 256 * load 0 h ((a + 7) + 1)" { apply step; simp }; have next "(a + 7) + 1 = a + 8" { arith }; unfold_at one [next]; assumption }
  have none "load 0 h (a + 8) = 0" { rewrite [load_def] }
  have zero "a + 0 = a" { arith }
  unfold_at s0 [zero]
  have s0 "load 8 h a = h a + 256 * load 7 h (a + 1)" { assumption }
  have o0 "h a = b0" { assumption }
  have o1 "h (a + 1) = b1" { assumption }
  have o2 "h (a + 2) = b2" { assumption }
  have o3 "h (a + 3) = b3" { assumption }
  have o4 "h (a + 4) = b4" { assumption }
  have o5 "h (a + 5) = b5" { assumption }
  have o6 "h (a + 6) = b6" { assumption }
  have o7 "h (a + 7) = b7" { assumption }
  rewrite [s0, s1, s2, s3, s4, s5, s6, s7, none, o0, o1, o2, o3, o4, o5, o6, o7]
  arith
qed

theorem or_top: !k c y. pow2 k = c ==> k < 64 ==> y < c + c ==> BOR y c = c + MOD y c
proof
  intro; have pos "0 < c" { note p pow2_pos "k"; arith }
  have most "c <= 9223372036854775808"
  { have top "pow2 k <= pow2 63" { apply pow2_mono; arith }
    have half "pow2 63 = 9223372036854775808" { simp [pow2_num] }
    unfold_at top [h1, half]; assumption }
  note turned bor_comm "y" "c"
  cases "y < c"
  { have low "MOD y c = y" { apply arith_mod "y" "c" "0" "y" >> arith }
    have both "BOR c y = c + y" { apply or_apart "k" >> assumption }
    rewrite [turned, both, low] }
  { have rest "?z. z < c /\ y = c + z" { exists "DIFF y c"; split >> { diffs; arith } }
    cases rest
    have own "y = c + z" { assumption }
    have low "MOD y c = z" { apply arith_mod "y" "c" "1" "z" >> arith }
    have both "BOR c z = c + z" { apply or_apart "k" >> assumption }
    have same "BOR (BOR c z) c = BOR c z" { rewrite [BOR_def]; apply or_turns }
    have last "BOR (c + z) c = c + z" { have copy "BOR (BOR c z) c = BOR c z" { assumption }; unfold_at copy [both]; assumption }
    rewrite [low]; rewrite [own]; assumption }
qed

theorem put_here: !(h:num -> num) a v. put h a v a = v
proof intro; simp [put_def, UPDATE_def] qed

theorem put_away: !(h:num -> num) s v a. a + 1 <= s \/ s + 1 <= a ==> put h s v a = h a
proof intro; have other "~(a = s)" { cases h1 >> arith }; simp [put_def, UPDATE_def, other] qed

theorem or_over: !k c y. pow2 k = c ==> k < 64 ==> y < c + c ==> BOR y c = MOD y c + c
proof intro; have own "BOR y c = c + MOD y c" { apply or_top "k" >> assumption }; rewrite [own]; arith qed

theorem not_same: !sf k n. DIFF (alim sf) 1 = n ==> k < alim sf ==> anot sf k = DIFF n k
proof intro; have own "DIFF (alim sf) 1 = n" { assumption }; have low "MOD k (alim sf) = k" { apply arith_mod "k" "alim sf" "0" "k" >> arith }; rewrite [anot_def, own, low] qed

theorem three_fits: !sf a x y. a + x * y < alim sf ==> MOD (adp3 sf 0 0 a x y) (alim sf) = a + x * y
proof intro; simp [adp3_def]; apply arith_mod "a + x * y" "alim sf" "0" "a + x * y" >> arith qed

theorem three_low: !a x y. MOD (adp3 0 0 0 a x y) (alim 0) = MOD (a + x * y) 4294967296
proof intro; simp [adp3_def, alim_def] qed

theorem three_word: !a x y. MOD (adp3 1 0 0 a x y) (alim 1) = MOD (a + x * y) 18446744073709551616
proof intro; simp [adp3_def, alim_def, WORD_def] qed

theorem half_wide: !a x y. x < 4294967296 ==> y < 4294967296 ==> a + x * y < WORD ==> MOD (adp3 1 5 0 a x y) (alim 1) = a + x * y
proof
  intro
  have one "MOD x 4294967296 = x" { apply arith_mod "x" "4294967296" "0" "x" >> arith }
  have two "MOD y 4294967296 = y" { apply arith_mod "y" "4294967296" "0" "y" >> arith }
  simp [adp3_def, alim_def, one, two]; apply within_word; assumption
qed

theorem low_half: !x. x < 4294967296 ==> x < alim 0
proof intro; simp [alim_def]; assumption qed

theorem low_word: !x. x < WORD ==> x < alim 1
proof intro; simp [alim_def]; assumption qed

theorem scale_residue: !a b m. 0 < m ==> MOD (MOD a m * b) m = MOD (a * b) m
proof
  intro
  have same "!x y c. x = y ==> x * c = y * c" { intro; rewrite [h2] }
  have raw "a = m * DIV a m + MOD a m" { note one arith_div_mod "a" "m"; arith }
  have scaled "a * b = (m * DIV a m + MOD a m) * b" { apply same; assumption }
  have own "MOD a m * b = m * DIV (MOD a m * b) m + MOD (MOD a m * b) m" { note both arith_div_mod "MOD a m * b" "m"; arith }
  have high "MOD (MOD a m * b) m < m" { note both arith_div_mod "MOD a m * b" "m"; arith }
  have low "MOD (a * b) m = MOD (MOD a m * b) m"
  { apply arith_mod "a * b" "m" "DIV a m * b + DIV (MOD a m * b) m" "MOD (MOD a m * b) m" { close } { assumption } }
  arith
qed

theorem mod_again: !a n. 0 < n ==> MOD (MOD a n) n = MOD a n
proof intro; have less "MOD a n < n" { have both "a = n * DIV a n + MOD a n /\ MOD a n < n" { apply div_mod; assumption }; cases both; assumption }; apply arith_mod "MOD a n" "n" "0" "MOD a n" >> arith qed

theorem alim_some: !sf. 0 < alim sf
proof intro; cases "sf = 0" { simp [alim_def] } { simp [alim_def, WORD_def] } qed

theorem two_div: !sf x y. ~(y = 0) ==> x < alim sf ==> MOD (atwo sf 2 x y) (alim sf) = DIV x y
proof
  intro; have some "(y = 0) = F" { simp }; have less "DIV x y <= x" { apply div_le; arith }
  simp [atwo_def, WDIV_def, some]; apply arith_mod "DIV x y" "alim sf" "0" "DIV x y" >> arith
qed

theorem two_left: !sf x y k. MOD y (abits sf) = k ==> MOD (atwo sf 8 x y) (alim sf) = MOD (x * pow2 k) (alim sf)
proof intro; have own "MOD y (abits sf) = k" { assumption }; have some "0 < alim sf" { apply alim_some }; simp [atwo_def, ashift_def, own]; apply mod_again; assumption qed

theorem two_right: !sf x y k. MOD y (abits sf) = k ==> x < alim sf ==> MOD (atwo sf 9 x y) (alim sf) = DIV x (pow2 k)
proof
  intro; have own "MOD y (abits sf) = k" { assumption }; have less "DIV x (pow2 k) <= x" { apply div_le; apply pow2_pos }
  simp [atwo_def, ashift_def, own]; apply arith_mod "DIV x (pow2 k)" "alim sf" "0" "DIV x (pow2 k)" >> arith
qed

theorem two_slid: !sf x y k. MOD y (abits sf) = k ==> x < DIV (alim sf) 2 ==> MOD (atwo sf 10 x y) (alim sf) = DIV x (pow2 k)
proof
  intro
  have own "MOD y (abits sf) = k" { assumption }
  have less "DIV x (pow2 k) <= x" { apply div_le; apply pow2_pos }
  have two "DIFF 10 8 = 2" { diffs; arith }
  have same "pow2 k = pow2 k" { rewrite [reflexive] }
  have plain "aasr sf x k = DIV x (pow2 k)" { apply slid_plain "sf" "x" "k" "pow2 k" >> assumption }
  have value "atwo sf 10 x y = DIV x (pow2 k)" { simp [atwo_def, two, own, ashift_def, plain] }
  rewrite [value]; apply arith_mod "DIV x (pow2 k)" "alim sf" "0" "DIV x (pow2 k)" >> arith
qed

theorem three_minus: !sf a x y. x * y <= a ==> a < alim sf ==> MOD (adp3 sf 0 1 a x y) (alim sf) = DIFF a (x * y)
proof
  intro; have cut "MOD (x * y) (alim sf) = x * y" { apply arith_mod "x * y" "alim sf" "0" "x * y" >> arith }
  simp [adp3_def, cut]; apply arith_mod "a + DIFF (alim sf) (x * y)" "alim sf" "1" "DIFF a (x * y)" >> { diffs; arith }
qed

theorem half_any: !a x y u v. MOD x 4294967296 = u ==> MOD y 4294967296 = v ==> a + u * v < WORD ==> MOD (adp3 1 5 0 a x y) (alim 1) = a + u * v
proof
  intro; have one "MOD x 4294967296 = u" { assumption }; have two "MOD y 4294967296 = v" { assumption }
  simp [adp3_def, alim_def, one, two]; apply within_word; assumption
qed

theorem half_minus: !a x y u v. MOD x 4294967296 = u ==> MOD y 4294967296 = v ==> u * v <= a ==> a < WORD ==> MOD (adp3 1 5 1 a x y) (alim 1) = DIFF a (u * v)
proof
  intro; have one "MOD x 4294967296 = u" { assumption }; have two "MOD y 4294967296 = v" { assumption }
  simp [adp3_def, alim_def, one, two]; apply arith_mod "a + DIFF WORD (u * v)" "WORD" "1" "DIFF a (u * v)" >> { diffs; arith }
qed

theorem quotient_scale: !x d m k e t. 0 < d ==> 0 < t ==> m * d = k + e ==> e * t < m ==> x + 1 < d * (t + 1) ==> DIV (x * m) k = DIV x d
proof
  intro
  have raw "x = d * DIV x d + MOD x d" { note cuts arith_div_mod "x" "d"; arith }
  have rem "MOD x d < d" { note cuts arith_div_mod "x" "d"; arith }
  have prod "m * d = k + e" { assumption }
  have expanded "DIV x d * k + (e * DIV x d + m * MOD x d) = x * m"
  { have scaled "m * x = DIV x d * (m * d) + m * MOD x d" { apply table_parts; assumption }
    note left arith_mult_comm "x" "m"
    note right arith_mult_comm "e" "DIV x d"
    unfold_at scaled [prod, arith_mult_add]; rewrite [left, right]; arith }
  have top "DIV x d <= t"
  { cases "DIV x d <= t" { assumption }
    { have over "d * (t + 1) <= d * DIV x d" { apply arith_le_mul; arith }
      arith } }
  have less "e * DIV x d + m * MOD x d < k"
  { cases "DIV x d < t"
    { have one "e * (DIV x d + 1) <= e * t" { apply arith_le_mul; arith }
      have two "m * (MOD x d + 1) <= m * d" { apply arith_le_mul; arith }
      unfold_at one [arith_mult_add]; unfold_at two [arith_mult_add]; arith }
    { have last "DIV x d = t" { arith }
      have small "MOD x d + 2 <= d" { unfold_at raw [last]; unfold_at h5 [arith_mult_add]; arith }
      have edge "e * DIV x d < m" { rewrite [last]; assumption }
      have one "e * 1 <= e * t" { apply arith_le_mul; arith }
      have two "m * (MOD x d + 2) <= m * d" { apply arith_le_mul; assumption }
      unfold_at two [arith_mult_add]; arith } }
  apply arith_div "x * m" "k" "DIV x d" "e * DIV x d + m * MOD x d" >> assumption
qed

theorem high_same: !x y. x < WORD ==> y < WORD ==> MOD (adp3 1 6 0 0 x y) (alim 1) = DIV (DIV (x * y) 4294967296) 4294967296
proof
  intro; note both high_word "x" "y"; have one "MOD x WORD = x" { apply within_word; assumption }; have two "MOD y WORD = y" { apply within_word; assumption }
  have none "MOD 0 WORD = 0" { apply within_word; simp [WORD_def] }
  have limit "alim 1 = WORD" { simp [alim_def] }
  have whole "MOD (adp3 1 6 0 (MOD 0 WORD) (MOD x WORD) (MOD y WORD)) WORD = DIV (DIV (x * y) 4294967296) 4294967296" { apply high_word >> assumption }
  unfold_at whole [one, two, none]; rewrite [limit]; assumption
qed

theorem wide_whole: !sf v k c y. v < WORD ==> pow2 k = c ==> v * c = y ==> y < alim sf ==> MOD (aext 3 v * pow2 k) (alim sf) = y
proof
  intro; have size "pow2 k = c" { assumption }; have own "v * c = y" { assumption }
  have cut "MOD v 18446744073709551616 = v" { unfold_at h1 [WORD_def]; apply arith_mod "v" "18446744073709551616" "0" "v" >> arith }
  simp [aext_def, pow2_num, size, cut, own]; apply arith_mod "y" "alim sf" "0" "y" >> arith
qed

theorem wide_part: !sf o v z u k c y. o < 4 ==> pow2 (8 * pow2 o) = z ==> MOD v z = u ==> pow2 k = c ==> u * c = y ==> y < alim sf ==> MOD (aext o v * pow2 k) (alim sf) = y
proof
  intro; have size "pow2 k = c" { assumption }; have own "u * c = y" { assumption }; have cut "MOD v z = u" { assumption }; have unit "pow2 (8 * pow2 o) = z" { assumption }
  have few "o < 4" { assumption }
  simp [aext_def, few, unit, size, cut, own]; apply arith_mod "y" "alim sf" "0" "y" >> arith
qed

theorem wide_signed: !sf v k c y. pow2 k = c ==> asx 32 (MOD v 4294967296) * c = y ==> y < alim sf ==> MOD (aext 6 v * pow2 k) (alim sf) = y
proof
  intro; have size "pow2 k = c" { assumption }; have own "asx 32 (MOD v 4294967296) * c = y" { assumption }
  simp [aext_def, pow2_num, size, own]; apply arith_mod "y" "alim sf" "0" "y" >> arith
qed

theorem store_one: !h a v x. MOD v 256 = x ==> store 1 h a v = put h a x
proof intro; have own "MOD v 256 = x" { assumption }; have first "!m n. m = SUC n ==> store m h a v = store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { intro; rewrite [h2, store_def] }; have step "store 1 h a v = store 0 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply first; simp }; rewrite [step, store_def, put_def, own] qed

theorem take_plain: !kd k x. kd = 1 ==> aldv kd k x = x
proof intro; simp [aldv_def, h1] qed

theorem take_signed: !k b x v. 8 * k = b ==> MOD x (pow2 b) = v ==> x < pow2 b ==> aldv 2 k x = asx b v
proof intro; have own "8 * k = b" { assumption }; have cut "MOD x (pow2 b) = v" { assumption }; have same "x = v" { have low "MOD x (pow2 b) = x" { apply arith_mod "x" "pow2 b" "0" "x" >> arith }; unfold_at cut [low]; assumption }; simp [aldv_def, own, same] qed

theorem pick_first: !sf b x y v. b ==> MOD x (alim sf) = v ==> MOD (if b then x else y) (alim sf) = v
proof intro; have yes "b = T" { simp }; rewrite [yes, select_yes]; assumption qed

theorem pick_second: !sf b x y v. ~b ==> MOD y (alim sf) = v ==> MOD (if b then x else y) (alim sf) = v
proof intro; have no "b = F" { simp }; rewrite [no, select_no]; assumption qed

theorem second_same: !sf y. y < alim sf ==> MOD (acs sf 0 0 y) (alim sf) = y
proof intro; simp [acs_def]; apply arith_mod "y" "alim sf" "0" "y" >> arith qed

theorem second_next: !sf y. y + 1 < alim sf ==> MOD (acs sf 0 1 y) (alim sf) = y + 1
proof intro; simp [acs_def]; apply arith_mod "y + 1" "alim sf" "0" "y + 1" >> arith qed

theorem second_not: !sf y n. DIFF (alim sf) 1 = n ==> y < alim sf ==> MOD (acs sf 1 0 y) (alim sf) = DIFF n y
proof
  intro; have own "DIFF (alim sf) 1 = n" { assumption }; have low "MOD y (alim sf) = y" { apply arith_mod "y" "alim sf" "0" "y" >> arith }
  simp [acs_def, anot_def, low, own]; apply arith_mod "DIFF n y" "alim sf" "0" "DIFF n y" >> { diffs; arith }
qed

theorem two_left_low: !x y k. MOD y 32 = k ==> MOD (atwo 0 8 x y) (alim 0) = MOD (x * pow2 k) 4294967296
proof intro; have own "MOD y (abits 0) = k" { simp [abits_def]; assumption }; have limit "alim 0 = 4294967296" { simp [alim_def] }; have all "MOD (atwo 0 8 x y) (alim 0) = MOD (x * pow2 k) (alim 0)" { apply two_left; assumption }; unfold_at all [limit]; rewrite [limit]; assumption qed

theorem two_left_word: !x y k. MOD y 64 = k ==> MOD (atwo 1 8 x y) (alim 1) = MOD (x * pow2 k) 18446744073709551616
proof intro; have own "MOD y (abits 1) = k" { simp [abits_def]; assumption }; have limit "alim 1 = 18446744073709551616" { simp [alim_def, WORD_def] }; have all "MOD (atwo 1 8 x y) (alim 1) = MOD (x * pow2 k) (alim 1)" { apply two_left; assumption }; unfold_at all [limit]; rewrite [limit]; assumption qed

theorem keep_low: !x. x < 4294967296 ==> MOD x (alim 0) = x
proof intro; simp [alim_def]; apply arith_mod "x" "4294967296" "0" "x" >> arith qed

theorem keep_word: !x. x < WORD ==> MOD x (alim 1) = x
proof intro; simp [alim_def]; apply within_word; assumption qed

theorem cut_low: !x. MOD x (alim 0) = MOD x 4294967296
proof intro; simp [alim_def] qed

theorem cut_word: !x. MOD x (alim 1) = MOD x 18446744073709551616
proof intro; simp [alim_def, WORD_def] qed

theorem take_reg: !sf n a x r. r n = a ==> ~(n = 31) ==> MOD a (alim sf) = x ==> aget sf r n = x
proof intro; have far "(n = 31) = F" { simp }; have own "r n = a" { assumption }; rewrite [aget_def, far, select_no, own]; assumption qed

theorem take_none: !sf r. aget sf r 31 = 0
proof intro; have some "0 < alim sf" { cases "sf = 0" { simp [alim_def] } { simp [alim_def, WORD_def] } }; rewrite [aget_def, reflexive, select_yes]; apply arith_mod "0" "alim sf" "0" "0" >> arith qed

theorem load_byte: !h a. load 1 h a = h a
proof intro; have first "!m n. m = SUC n ==> load m h a = h a + 256 * load n h (a + 1)" { intro; rewrite [h1, load_def] }; have step "load 1 h a = h a + 256 * load 0 h (a + 1)" { apply first; simp }; rewrite [step, load_def]; arith qed

theorem code_sum: !sf op t n m a x y (ci:bool) d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddR sf op 0 t d n m a) ==> ~(d = 31) ==> aget sf r n = x ==> aget sf r m = y ==> (op = 1) = ci ==> MOD (asum sf op x (ashift sf t y a) ci) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have turn "(op = 1) = ci" { assumption }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have made "MOD (asum sf op x (ashift sf t y a) ci) (alim sf) = v" { assumption }
  apply enter "Ext (AddR sf op 0 t d n m a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, reflexive, turn, aput_def, far, select_no, select_yes, o0, o1, made, pc]
  assumption
qed

theorem code_mix: !sf op t n m a x y d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (LogR sf op 0 t d n m a) ==> ~(op = 3) ==> ~(d = 31) ==> aget sf r n = x ==> aget sf r m = y ==> MOD (alog op x (ashift sf t y a)) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have none "(op = 3) = F" { simp }
  have far "(d = 31) = F" { simp }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have made "MOD (alog op x (ashift sf t y a)) (alim sf) = v" { assumption }
  apply enter "Ext (LogR sf op 0 t d n m a)" { assumption }
  rewrite [go_def, ago_def, alogic_def, reflexive, none, aput_def, far, select_no, select_yes, o0, o1, made, pc]
  assumption
qed

theorem step_unmix: !sf op t n m a x y d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (LogR sf op 1 t d n m a) ==> ~(op = 3) ==> ~(d = 31) ==> aget sf r n = x ==> aget sf r m = y ==> MOD (alog op x (anot sf (ashift sf t y a))) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have none "(op = 3) = F" { simp }
  have one "(1 = 0) = F" { simp }
  have far "(d = 31) = F" { simp }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have made "MOD (alog op x (anot sf (ashift sf t y a))) (alim sf) = v" { assumption }
  apply enter "Ext (LogR sf op 1 t d n m a)" { assumption }
  rewrite [go_def, ago_def, alogic_def, one, none, aput_def, far, select_no, select_yes, o0, o1, made, pc]
  assumption
qed

theorem code_part: !sf op n s t x y d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Bfm sf op d n s t) ==> ~(d = 31) ==> aget sf r n = x ==> aget sf r d = y ==> MOD (abfm sf op s t y x) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r d = y" { assumption }
  have made "MOD (abfm sf op s t y x) (alim sf) = v" { assumption }
  apply enter "Ext (Bfm sf op d n s t)" { assumption }
  rewrite [go_def, ago_def, aput_def, far, select_no, select_yes, o0, o1, made, pc]
  assumption
qed

theorem turn_none: !b x a. arev 0 b x a = a
proof intro; rewrite [arev_def] qed

theorem turn_one: !n k b r x a c. n = SUC k ==> b < 256 ==> x = b + 256 * r ==> a * 256 + b = c ==> arev n 256 x a = arev k 256 r c
proof
  intro
  have low "MOD x 256 = b" { apply arith_mod "x" "256" "r" "b" >> arith }
  have high "DIV x 256 = r" { arith }
  have own "n = SUC k" { assumption }
  have next "a * 256 + b = c" { assumption }
  rewrite [own, arev_def, low, high, next]
qed

theorem turn_half: !n k b r x a c. n = SUC k ==> b < 65536 ==> x = b + 65536 * r ==> a * 65536 + b = c ==> arev n 65536 x a = arev k 65536 r c
proof
  intro
  have low "MOD x 65536 = b" { apply arith_mod "x" "65536" "r" "b" >> arith }
  have high "DIV x 65536 = r" { arith }
  have own "n = SUC k" { assumption }
  have next "a * 65536 + b = c" { assumption }
  rewrite [own, arev_def, low, high, next]
qed

theorem turned_four: !x b0 b1 b2 b3 v. b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = x ==> b3 + 256 * b2 + 65536 * b1 + 16777216 * b0 = v ==> MOD (aone 0 2 x) (alim 0) = v
proof
  intro
  have t0 "arev 4 256 x 0 = arev 3 256 (b1 + 256 * b2 + 65536 * b3) (b0)" { apply turn_one "4" "3" "b0" "b1 + 256 * b2 + 65536 * b3" "x" "0" "b0" >> { simp | assumption | arith } }
  have t1 "arev 3 256 (b1 + 256 * b2 + 65536 * b3) (b0) = arev 2 256 (b2 + 256 * b3) (b1 + 256 * b0)" { apply turn_one "3" "2" "b1" "b2 + 256 * b3" "b1 + 256 * b2 + 65536 * b3" "b0" "b1 + 256 * b0" >> { simp | assumption | arith } }
  have t2 "arev 2 256 (b2 + 256 * b3) (b1 + 256 * b0) = arev 1 256 (b3) (b2 + 256 * b1 + 65536 * b0)" { apply turn_one "2" "1" "b2" "b3" "b2 + 256 * b3" "b1 + 256 * b0" "b2 + 256 * b1 + 65536 * b0" >> { simp | assumption | arith } }
  have t3 "arev 1 256 (b3) (b2 + 256 * b1 + 65536 * b0) = arev 0 256 0 (b3 + 256 * b2 + 65536 * b1 + 16777216 * b0)" { apply turn_one "1" "0" "b3" "0" "b3" "b2 + 256 * b1 + 65536 * b0" "b3 + 256 * b2 + 65536 * b1 + 16777216 * b0" >> { simp | assumption | arith } }
  have open "aone 0 2 x = arev 4 256 x 0" { simp [aone_def, abits_def] }
  have made "aone 0 2 x = v" { rewrite [open, t0, t1, t2, t3, turn_none]; arith }
  have most "alim 0 = 4294967296" { simp [alim_def, WORD_def] }
  rewrite [made, most]; apply arith_mod "v" "4294967296" "0" "v" >> arith
qed

theorem turned_eight: !x b0 b1 b2 b3 b4 b5 b6 b7 v. b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b4 < 256 ==> b5 < 256 ==> b6 < 256 ==> b7 < 256 ==> b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4 + 1099511627776 * b5 + 281474976710656 * b6 + 72057594037927936 * b7 = x ==> b7 + 256 * b6 + 65536 * b5 + 16777216 * b4 + 4294967296 * b3 + 1099511627776 * b2 + 281474976710656 * b1 + 72057594037927936 * b0 = v ==> MOD (aone 1 3 x) (alim 1) = v
proof
  intro
  have t0 "arev 8 256 x 0 = arev 7 256 (b1 + 256 * b2 + 65536 * b3 + 16777216 * b4 + 4294967296 * b5 + 1099511627776 * b6 + 281474976710656 * b7) (b0)" { apply turn_one "8" "7" "b0" "b1 + 256 * b2 + 65536 * b3 + 16777216 * b4 + 4294967296 * b5 + 1099511627776 * b6 + 281474976710656 * b7" "x" "0" "b0" >> { simp | assumption | arith } }
  have t1 "arev 7 256 (b1 + 256 * b2 + 65536 * b3 + 16777216 * b4 + 4294967296 * b5 + 1099511627776 * b6 + 281474976710656 * b7) (b0) = arev 6 256 (b2 + 256 * b3 + 65536 * b4 + 16777216 * b5 + 4294967296 * b6 + 1099511627776 * b7) (b1 + 256 * b0)" { apply turn_one "7" "6" "b1" "b2 + 256 * b3 + 65536 * b4 + 16777216 * b5 + 4294967296 * b6 + 1099511627776 * b7" "b1 + 256 * b2 + 65536 * b3 + 16777216 * b4 + 4294967296 * b5 + 1099511627776 * b6 + 281474976710656 * b7" "b0" "b1 + 256 * b0" >> { simp | assumption | arith } }
  have t2 "arev 6 256 (b2 + 256 * b3 + 65536 * b4 + 16777216 * b5 + 4294967296 * b6 + 1099511627776 * b7) (b1 + 256 * b0) = arev 5 256 (b3 + 256 * b4 + 65536 * b5 + 16777216 * b6 + 4294967296 * b7) (b2 + 256 * b1 + 65536 * b0)" { apply turn_one "6" "5" "b2" "b3 + 256 * b4 + 65536 * b5 + 16777216 * b6 + 4294967296 * b7" "b2 + 256 * b3 + 65536 * b4 + 16777216 * b5 + 4294967296 * b6 + 1099511627776 * b7" "b1 + 256 * b0" "b2 + 256 * b1 + 65536 * b0" >> { simp | assumption | arith } }
  have t3 "arev 5 256 (b3 + 256 * b4 + 65536 * b5 + 16777216 * b6 + 4294967296 * b7) (b2 + 256 * b1 + 65536 * b0) = arev 4 256 (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7) (b3 + 256 * b2 + 65536 * b1 + 16777216 * b0)" { apply turn_one "5" "4" "b3" "b4 + 256 * b5 + 65536 * b6 + 16777216 * b7" "b3 + 256 * b4 + 65536 * b5 + 16777216 * b6 + 4294967296 * b7" "b2 + 256 * b1 + 65536 * b0" "b3 + 256 * b2 + 65536 * b1 + 16777216 * b0" >> { simp | assumption | arith } }
  have t4 "arev 4 256 (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7) (b3 + 256 * b2 + 65536 * b1 + 16777216 * b0) = arev 3 256 (b5 + 256 * b6 + 65536 * b7) (b4 + 256 * b3 + 65536 * b2 + 16777216 * b1 + 4294967296 * b0)" { apply turn_one "4" "3" "b4" "b5 + 256 * b6 + 65536 * b7" "b4 + 256 * b5 + 65536 * b6 + 16777216 * b7" "b3 + 256 * b2 + 65536 * b1 + 16777216 * b0" "b4 + 256 * b3 + 65536 * b2 + 16777216 * b1 + 4294967296 * b0" >> { simp | assumption | arith } }
  have t5 "arev 3 256 (b5 + 256 * b6 + 65536 * b7) (b4 + 256 * b3 + 65536 * b2 + 16777216 * b1 + 4294967296 * b0) = arev 2 256 (b6 + 256 * b7) (b5 + 256 * b4 + 65536 * b3 + 16777216 * b2 + 4294967296 * b1 + 1099511627776 * b0)" { apply turn_one "3" "2" "b5" "b6 + 256 * b7" "b5 + 256 * b6 + 65536 * b7" "b4 + 256 * b3 + 65536 * b2 + 16777216 * b1 + 4294967296 * b0" "b5 + 256 * b4 + 65536 * b3 + 16777216 * b2 + 4294967296 * b1 + 1099511627776 * b0" >> { simp | assumption | arith } }
  have t6 "arev 2 256 (b6 + 256 * b7) (b5 + 256 * b4 + 65536 * b3 + 16777216 * b2 + 4294967296 * b1 + 1099511627776 * b0) = arev 1 256 (b7) (b6 + 256 * b5 + 65536 * b4 + 16777216 * b3 + 4294967296 * b2 + 1099511627776 * b1 + 281474976710656 * b0)" { apply turn_one "2" "1" "b6" "b7" "b6 + 256 * b7" "b5 + 256 * b4 + 65536 * b3 + 16777216 * b2 + 4294967296 * b1 + 1099511627776 * b0" "b6 + 256 * b5 + 65536 * b4 + 16777216 * b3 + 4294967296 * b2 + 1099511627776 * b1 + 281474976710656 * b0" >> { simp | assumption | arith } }
  have t7 "arev 1 256 (b7) (b6 + 256 * b5 + 65536 * b4 + 16777216 * b3 + 4294967296 * b2 + 1099511627776 * b1 + 281474976710656 * b0) = arev 0 256 0 (b7 + 256 * b6 + 65536 * b5 + 16777216 * b4 + 4294967296 * b3 + 1099511627776 * b2 + 281474976710656 * b1 + 72057594037927936 * b0)" { apply turn_one "1" "0" "b7" "0" "b7" "b6 + 256 * b5 + 65536 * b4 + 16777216 * b3 + 4294967296 * b2 + 1099511627776 * b1 + 281474976710656 * b0" "b7 + 256 * b6 + 65536 * b5 + 16777216 * b4 + 4294967296 * b3 + 1099511627776 * b2 + 281474976710656 * b1 + 72057594037927936 * b0" >> { simp | assumption | arith } }
  have open "aone 1 3 x = arev 8 256 x 0" { simp [aone_def, abits_def] }
  have made "aone 1 3 x = v" { rewrite [open, t0, t1, t2, t3, t4, t5, t6, t7, turn_none]; arith }
  have most "alim 1 = 18446744073709551616" { simp [alim_def, WORD_def] }
  rewrite [made, most]; apply arith_mod "v" "18446744073709551616" "0" "v" >> arith
qed

theorem turned_pairs: !x b0 b1 b2 b3 v. b0 < 256 ==> b1 < 256 ==> b2 < 256 ==> b3 < 256 ==> b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = x ==> b1 + 256 * b0 + 65536 * b3 + 16777216 * b2 = v ==> MOD (aone 0 1 x) (alim 0) = v
proof
  intro
  have t0 "arev 4 256 x 0 = arev 3 256 (b1 + 256 * b2 + 65536 * b3) (b0)" { apply turn_one "4" "3" "b0" "b1 + 256 * b2 + 65536 * b3" "x" "0" "b0" >> { simp | assumption | arith } }
  have t1 "arev 3 256 (b1 + 256 * b2 + 65536 * b3) (b0) = arev 2 256 (b2 + 256 * b3) (b1 + 256 * b0)" { apply turn_one "3" "2" "b1" "b2 + 256 * b3" "b1 + 256 * b2 + 65536 * b3" "b0" "b1 + 256 * b0" >> { simp | assumption | arith } }
  have t2 "arev 2 256 (b2 + 256 * b3) (b1 + 256 * b0) = arev 1 256 (b3) (b2 + 256 * b1 + 65536 * b0)" { apply turn_one "2" "1" "b2" "b3" "b2 + 256 * b3" "b1 + 256 * b0" "b2 + 256 * b1 + 65536 * b0" >> { simp | assumption | arith } }
  have t3 "arev 1 256 (b3) (b2 + 256 * b1 + 65536 * b0) = arev 0 256 0 (b3 + 256 * b2 + 65536 * b1 + 16777216 * b0)" { apply turn_one "1" "0" "b3" "0" "b3" "b2 + 256 * b1 + 65536 * b0" "b3 + 256 * b2 + 65536 * b1 + 16777216 * b0" >> { simp | assumption | arith } }
  have some "?y. y = b3 + 256 * b2 + 65536 * b1 + 16777216 * b0" { exists "b3 + 256 * b2 + 65536 * b1 + 16777216 * b0"; rewrite [reflexive] }
  cases some
  have first "arev 4 256 x 0 = y" { rewrite [t0, t1, t2, t3, turn_none]; arith }
  have s0 "arev 2 65536 y 0 = arev 1 65536 (b1 + 256 * b0) (b3 + 256 * b2)" { apply turn_half "2" "1" "b3 + 256 * b2" "b1 + 256 * b0" "y" "0" "b3 + 256 * b2" >> { simp | assumption | arith } }
  have s1 "arev 1 65536 (b1 + 256 * b0) (b3 + 256 * b2) = arev 0 65536 0 (b1 + 256 * b0 + 65536 * (b3 + 256 * b2))" { apply turn_half "1" "0" "b1 + 256 * b0" "0" "b1 + 256 * b0" "b3 + 256 * b2" "b1 + 256 * b0 + 65536 * (b3 + 256 * b2)" >> { simp | assumption | arith } }
  have open "aone 0 1 x = arev 2 65536 (arev 4 256 x 0) 0" { simp [aone_def, abits_def] }
  have made "aone 0 1 x = v" { rewrite [open, first, s0, s1, turn_none]; arith }
  have most "alim 0 = 4294967296" { simp [alim_def] }
  rewrite [made, most]; apply arith_mod "v" "4294967296" "0" "v" >> arith
qed

theorem split_two: !x. x < 65536 ==> MOD x 256 + 256 * MOD (DIV x 256) 256 = x
proof
  intro
  have d1 "DIV x 256 = DIV x 256" { arith }
  arith
qed

theorem split_four: !x. x < 4294967296 ==> MOD x 256 + 256 * MOD (DIV x 256) 256 + 65536 * MOD (DIV x 65536) 256 + 16777216 * MOD (DIV x 16777216) 256 = x
proof
  intro
  have d1 "DIV x 256 = DIV x 256" { arith }
  have d2 "DIV x 65536 = DIV (DIV x 256) 256" { arith }
  have d3 "DIV x 16777216 = DIV (DIV x 65536) 256" { arith }
  arith
qed

theorem split_eight: !x. x < 18446744073709551616 ==> MOD x 256 + 256 * MOD (DIV x 256) 256 + 65536 * MOD (DIV x 65536) 256 + 16777216 * MOD (DIV x 16777216) 256 + 4294967296 * MOD (DIV x 4294967296) 256 + 1099511627776 * MOD (DIV x 1099511627776) 256 + 281474976710656 * MOD (DIV x 281474976710656) 256 + 72057594037927936 * MOD (DIV x 72057594037927936) 256 = x
proof
  intro
  have d1 "DIV x 256 = DIV x 256" { arith }
  have d2 "DIV x 65536 = DIV (DIV x 256) 256" { arith }
  have d3 "DIV x 16777216 = DIV (DIV x 65536) 256" { arith }
  have d4 "DIV x 4294967296 = DIV (DIV x 16777216) 256" { arith }
  have d5 "DIV x 1099511627776 = DIV (DIV x 4294967296) 256" { arith }
  have d6 "DIV x 281474976710656 = DIV (DIV x 1099511627776) 256" { arith }
  have d7 "DIV x 72057594037927936 = DIV (DIV x 281474976710656) 256" { arith }
  arith
qed

theorem one_digit: !v c low d high. low < c ==> d < 256 ==> (d + 256 * high) * c + low = v ==> MOD (DIV v c) 256 = d
proof
  intro
  have whole "DIV v c = d + 256 * high" { apply arith_div "v" "c" "d + 256 * high" "low" >> assumption }
  rewrite [whole]; apply arith_mod "d + 256 * high" "256" "high" "d" >> arith
qed

theorem stored_first: !m n (h:num -> num) a v. m = SUC n ==> store m h a v a = MOD v 256
proof
  intro
  have own "m = SUC n" { assumption }
  have rest "store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) a = UPDATE h a (MOD v 256) a" { apply store_outside; arith }
  rewrite [own, store_def, rest]; simp [UPDATE_def]
qed

theorem stored_next: !m n (h:num -> num) a v q. m = SUC n ==> store m h a v q = store n (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) q
proof intro; have own "m = SUC n" { assumption }; rewrite [own, store_def] qed

theorem stored_2_1: !(h:num -> num) a v. store 2 h a v (a + 1) = MOD (DIV v 256) 256
proof
  intro
  have s0 "store 2 h a v (a + 1) = store 1 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 1)" { have one "store 2 h a v (a + 1) = store 1 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 1)" { apply stored_next; simp }; assumption }
  have last "store 1 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 1) = MOD (DIV v 256) 256" { apply stored_first "1" "0"; simp }
  rewrite [s0, last]
qed

theorem stored_4_1: !(h:num -> num) a v. store 4 h a v (a + 1) = MOD (DIV v 256) 256
proof
  intro
  have s0 "store 4 h a v (a + 1) = store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 1)" { have one "store 4 h a v (a + 1) = store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 1)" { apply stored_next; simp }; assumption }
  have last "store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 1) = MOD (DIV v 256) 256" { apply stored_first "3" "2"; simp }
  rewrite [s0, last]
qed

theorem stored_4_2: !(h:num -> num) a v. store 4 h a v (a + 2) = MOD (DIV v 65536) 256
proof
  intro
  have s0 "store 4 h a v (a + 2) = store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 2)" { have one "store 4 h a v (a + 2) = store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 2)" { apply stored_next; simp }; assumption }
  have s1 "store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 2) = store 2 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 2)" { have one "store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 2) = store 2 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) ((a + 1) + 1) (DIV (DIV v 256) 256) (a + 2)" { apply stored_next; simp }; have next "a + 1 + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have last "store 2 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 2) = MOD (DIV (DIV v 256) 256) 256" { apply stored_first "2" "1"; simp }
  have parts "DIV (DIV v 256) 256 = DIV v 65536" { arith }
  rewrite [s0, s1, last]; rewrite [parts]
qed

theorem stored_4_3: !(h:num -> num) a v. store 4 h a v (a + 3) = MOD (DIV v 16777216) 256
proof
  intro
  have s0 "store 4 h a v (a + 3) = store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 3)" { have one "store 4 h a v (a + 3) = store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 3)" { apply stored_next; simp }; assumption }
  have s1 "store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 3) = store 2 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 3)" { have one "store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 3) = store 2 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) ((a + 1) + 1) (DIV (DIV v 256) 256) (a + 3)" { apply stored_next; simp }; have next "a + 1 + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have s2 "store 2 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 3) = store 1 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 3)" { have one "store 2 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 3) = store 1 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) ((a + 2) + 1) (DIV (DIV (DIV v 256) 256) 256) (a + 3)" { apply stored_next; simp }; have next "a + 2 + 1 = a + 3" { arith }; unfold_at one [next]; assumption }
  have last "store 1 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 3) = MOD (DIV (DIV (DIV v 256) 256) 256) 256" { apply stored_first "1" "0"; simp }
  have parts "DIV (DIV (DIV v 256) 256) 256 = DIV v 16777216" { arith }
  rewrite [s0, s1, s2, last]; rewrite [parts]
qed

theorem stored_8_1: !(h:num -> num) a v. store 8 h a v (a + 1) = MOD (DIV v 256) 256
proof
  intro
  have s0 "store 8 h a v (a + 1) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 1)" { have one "store 8 h a v (a + 1) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 1)" { apply stored_next; simp }; assumption }
  have last "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 1) = MOD (DIV v 256) 256" { apply stored_first "7" "6"; simp }
  rewrite [s0, last]
qed

theorem stored_8_2: !(h:num -> num) a v. store 8 h a v (a + 2) = MOD (DIV v 65536) 256
proof
  intro
  have s0 "store 8 h a v (a + 2) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 2)" { have one "store 8 h a v (a + 2) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 2)" { apply stored_next; simp }; assumption }
  have s1 "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 2) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 2)" { have one "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 2) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) ((a + 1) + 1) (DIV (DIV v 256) 256) (a + 2)" { apply stored_next; simp }; have next "a + 1 + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have last "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 2) = MOD (DIV (DIV v 256) 256) 256" { apply stored_first "6" "5"; simp }
  have parts "DIV (DIV v 256) 256 = DIV v 65536" { arith }
  rewrite [s0, s1, last]; rewrite [parts]
qed

theorem stored_8_3: !(h:num -> num) a v. store 8 h a v (a + 3) = MOD (DIV v 16777216) 256
proof
  intro
  have s0 "store 8 h a v (a + 3) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 3)" { have one "store 8 h a v (a + 3) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 3)" { apply stored_next; simp }; assumption }
  have s1 "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 3) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 3)" { have one "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 3) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) ((a + 1) + 1) (DIV (DIV v 256) 256) (a + 3)" { apply stored_next; simp }; have next "a + 1 + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have s2 "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 3) = store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 3)" { have one "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 3) = store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) ((a + 2) + 1) (DIV (DIV (DIV v 256) 256) 256) (a + 3)" { apply stored_next; simp }; have next "a + 2 + 1 = a + 3" { arith }; unfold_at one [next]; assumption }
  have last "store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 3) = MOD (DIV (DIV (DIV v 256) 256) 256) 256" { apply stored_first "5" "4"; simp }
  have parts "DIV (DIV (DIV v 256) 256) 256 = DIV v 16777216" { arith }
  rewrite [s0, s1, s2, last]; rewrite [parts]
qed

theorem stored_8_4: !(h:num -> num) a v. store 8 h a v (a + 4) = MOD (DIV v 4294967296) 256
proof
  intro
  have s0 "store 8 h a v (a + 4) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 4)" { have one "store 8 h a v (a + 4) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 4)" { apply stored_next; simp }; assumption }
  have s1 "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 4) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 4)" { have one "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 4) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) ((a + 1) + 1) (DIV (DIV v 256) 256) (a + 4)" { apply stored_next; simp }; have next "a + 1 + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have s2 "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 4) = store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 4)" { have one "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 4) = store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) ((a + 2) + 1) (DIV (DIV (DIV v 256) 256) 256) (a + 4)" { apply stored_next; simp }; have next "a + 2 + 1 = a + 3" { arith }; unfold_at one [next]; assumption }
  have s3 "store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 4) = store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 4)" { have one "store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 4) = store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) ((a + 3) + 1) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 4)" { apply stored_next; simp }; have next "a + 3 + 1 = a + 4" { arith }; unfold_at one [next]; assumption }
  have last "store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 4) = MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256" { apply stored_first "4" "3"; simp }
  have parts "DIV (DIV (DIV (DIV v 256) 256) 256) 256 = DIV v 4294967296" { arith }
  rewrite [s0, s1, s2, s3, last]; rewrite [parts]
qed

theorem stored_8_5: !(h:num -> num) a v. store 8 h a v (a + 5) = MOD (DIV v 1099511627776) 256
proof
  intro
  have s0 "store 8 h a v (a + 5) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 5)" { have one "store 8 h a v (a + 5) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 5)" { apply stored_next; simp }; assumption }
  have s1 "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 5) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 5)" { have one "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 5) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) ((a + 1) + 1) (DIV (DIV v 256) 256) (a + 5)" { apply stored_next; simp }; have next "a + 1 + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have s2 "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 5) = store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 5)" { have one "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 5) = store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) ((a + 2) + 1) (DIV (DIV (DIV v 256) 256) 256) (a + 5)" { apply stored_next; simp }; have next "a + 2 + 1 = a + 3" { arith }; unfold_at one [next]; assumption }
  have s3 "store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 5) = store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 5)" { have one "store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 5) = store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) ((a + 3) + 1) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 5)" { apply stored_next; simp }; have next "a + 3 + 1 = a + 4" { arith }; unfold_at one [next]; assumption }
  have s4 "store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 5) = store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 5)" { have one "store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 5) = store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) ((a + 4) + 1) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 5)" { apply stored_next; simp }; have next "a + 4 + 1 = a + 5" { arith }; unfold_at one [next]; assumption }
  have last "store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 5) = MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256" { apply stored_first "3" "2"; simp }
  have parts "DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256 = DIV v 1099511627776" { arith }
  rewrite [s0, s1, s2, s3, s4, last]; rewrite [parts]
qed

theorem stored_8_6: !(h:num -> num) a v. store 8 h a v (a + 6) = MOD (DIV v 281474976710656) 256
proof
  intro
  have s0 "store 8 h a v (a + 6) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 6)" { have one "store 8 h a v (a + 6) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 6)" { apply stored_next; simp }; assumption }
  have s1 "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 6) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 6)" { have one "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 6) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) ((a + 1) + 1) (DIV (DIV v 256) 256) (a + 6)" { apply stored_next; simp }; have next "a + 1 + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have s2 "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 6) = store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 6)" { have one "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 6) = store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) ((a + 2) + 1) (DIV (DIV (DIV v 256) 256) 256) (a + 6)" { apply stored_next; simp }; have next "a + 2 + 1 = a + 3" { arith }; unfold_at one [next]; assumption }
  have s3 "store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 6) = store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 6)" { have one "store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 6) = store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) ((a + 3) + 1) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 6)" { apply stored_next; simp }; have next "a + 3 + 1 = a + 4" { arith }; unfold_at one [next]; assumption }
  have s4 "store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 6) = store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 6)" { have one "store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 6) = store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) ((a + 4) + 1) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 6)" { apply stored_next; simp }; have next "a + 4 + 1 = a + 5" { arith }; unfold_at one [next]; assumption }
  have s5 "store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 6) = store 2 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) (a + 6) (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) (a + 6)" { have one "store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 6) = store 2 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) ((a + 5) + 1) (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) (a + 6)" { apply stored_next; simp }; have next "a + 5 + 1 = a + 6" { arith }; unfold_at one [next]; assumption }
  have last "store 2 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) (a + 6) (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) (a + 6) = MOD (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256" { apply stored_first "2" "1"; simp }
  have parts "DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256 = DIV v 281474976710656" { arith }
  rewrite [s0, s1, s2, s3, s4, s5, last]; rewrite [parts]
qed

theorem stored_8_7: !(h:num -> num) a v. store 8 h a v (a + 7) = MOD (DIV v 72057594037927936) 256
proof
  intro
  have s0 "store 8 h a v (a + 7) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 7)" { have one "store 8 h a v (a + 7) = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 7)" { apply stored_next; simp }; assumption }
  have s1 "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 7) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 7)" { have one "store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256) (a + 7) = store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) ((a + 1) + 1) (DIV (DIV v 256) 256) (a + 7)" { apply stored_next; simp }; have next "a + 1 + 1 = a + 2" { arith }; unfold_at one [next]; assumption }
  have s2 "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 7) = store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 7)" { have one "store 6 (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (DIV (DIV v 256) 256) (a + 7) = store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) ((a + 2) + 1) (DIV (DIV (DIV v 256) 256) 256) (a + 7)" { apply stored_next; simp }; have next "a + 2 + 1 = a + 3" { arith }; unfold_at one [next]; assumption }
  have s3 "store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 7) = store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 7)" { have one "store 5 (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (DIV (DIV (DIV v 256) 256) 256) (a + 7) = store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) ((a + 3) + 1) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 7)" { apply stored_next; simp }; have next "a + 3 + 1 = a + 4" { arith }; unfold_at one [next]; assumption }
  have s4 "store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 7) = store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 7)" { have one "store 4 (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (DIV (DIV (DIV (DIV v 256) 256) 256) 256) (a + 7) = store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) ((a + 4) + 1) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 7)" { apply stored_next; simp }; have next "a + 4 + 1 = a + 5" { arith }; unfold_at one [next]; assumption }
  have s5 "store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 7) = store 2 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) (a + 6) (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) (a + 7)" { have one "store 3 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) (a + 7) = store 2 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) ((a + 5) + 1) (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) (a + 7)" { apply stored_next; simp }; have next "a + 5 + 1 = a + 6" { arith }; unfold_at one [next]; assumption }
  have s6 "store 2 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) (a + 6) (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) (a + 7) = store 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) (a + 6) (MOD (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256)) (a + 7) (DIV (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256) (a + 7)" { have one "store 2 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) (a + 6) (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) (a + 7) = store 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) (a + 6) (MOD (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256)) ((a + 6) + 1) (DIV (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256) (a + 7)" { apply stored_next; simp }; have next "a + 6 + 1 = a + 7" { arith }; unfold_at one [next]; assumption }
  have last "store 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE h a (MOD v 256)) (a + 1) (MOD (DIV v 256) 256)) (a + 2) (MOD (DIV (DIV v 256) 256) 256)) (a + 3) (MOD (DIV (DIV (DIV v 256) 256) 256) 256)) (a + 4) (MOD (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256)) (a + 5) (MOD (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256)) (a + 6) (MOD (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256)) (a + 7) (DIV (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256) (a + 7) = MOD (DIV (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256) 256" { apply stored_first "1" "0"; simp }
  have parts "DIV (DIV (DIV (DIV (DIV (DIV (DIV v 256) 256) 256) 256) 256) 256) 256 = DIV v 72057594037927936" { arith }
  rewrite [s0, s1, s2, s3, s4, s5, s6, last]; rewrite [parts]
qed

theorem step_one: !sf op n x d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Dp1 sf op d n) ==> ~(d = 31) ==> aget sf r n = x ==> MOD (aone sf op x) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have o0 "aget sf r n = x" { assumption }
  have made "MOD (aone sf op x) (alim sf) = v" { assumption }
  apply enter "Ext (Dp1 sf op d n)" { assumption }
  rewrite [go_def, ago_def, aput_def, far, select_no, select_yes, o0, made, pc]
  assumption
qed

theorem step_two: !sf op n m x y d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Dp2 sf op d n m) ==> ~(d = 31) ==> aget sf r n = x ==> aget sf r m = y ==> MOD (atwo sf op x y) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have made "MOD (atwo sf op x y) (alim sf) = v" { assumption }
  apply enter "Ext (Dp2 sf op d n m)" { assumption }
  rewrite [go_def, ago_def, aput_def, far, select_no, select_yes, o0, o1, made, pc]
  assumption
qed

theorem code_three: !sf op o n m a x y w d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Dp3 sf op o d n m a) ==> ~(d = 31) ==> aget sf r n = x ==> aget sf r m = y ==> aget sf r a = w ==> MOD (adp3 sf op o w x y) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have o2 "aget sf r a = w" { assumption }
  have made "MOD (adp3 sf op o w x y) (alim sf) = v" { assumption }
  apply enter "Ext (Dp3 sf op o d n m a)" { assumption }
  rewrite [go_def, ago_def, aput_def, far, select_no, select_yes, o0, o1, o2, made, pc]
  assumption
qed

theorem step_pick: !sf op o n m x y k d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Csel sf op o d n m k) ==> ~(d = 31) ==> aget sf r n = x ==> aget sf r m = y ==> MOD (if aholds k z c nf vf then x else acs sf op o y) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have made "MOD (if aholds k z c nf vf then x else acs sf op o y) (alim sf) = v" { assumption }
  apply enter "Ext (Csel sf op o d n m k)" { assumption }
  rewrite [go_def, ago_def, aput_def, far, select_no, select_yes, o0, o1, made, pc]
  assumption
qed

theorem beside_near: !P at off d n t. t = WADD P d ==> t + n < WORD ==> MOD (at + off) WORD = MOD (d + n) WORD ==> WADD (P + at) off = t + n
proof
  intro; unfold_at h1 [WADD_def, WORD_def]; unfold_at h2 [WORD_def]; unfold_at h3 [WORD_def]; unfold [WADD_def, WORD_def]
  note one div_mod "P + d" "18446744073709551616"; note two div_mod "at + off" "18446744073709551616"; note three div_mod "d + n" "18446744073709551616"
  have a1 "P + d = 18446744073709551616 * DIV (P + d) 18446744073709551616 + t" { arith }
  have a2 "at + off = 18446744073709551616 * DIV (at + off) 18446744073709551616 + MOD (d + n) 18446744073709551616" { arith }
  have a3 "d + n = 18446744073709551616 * DIV (d + n) 18446744073709551616 + MOD (d + n) 18446744073709551616" { arith }
  have le "DIV (d + n) 18446744073709551616 <= DIV (P + d) 18446744073709551616 + DIV (at + off) 18446744073709551616" { arith }
  apply arith_mod "P + at + off" "18446744073709551616" "DIFF (DIV (P + d) 18446744073709551616 + DIV (at + off) 18446744073709551616) (DIV (d + n) 18446744073709551616)" "t + n" { diffs; arith } { arith }
qed

theorem beside_page: !P at off k b lo d t. t = WADD P d ==> MOD P 4096 = k ==> MOD (k + at) 4096 = b ==> MOD off 4096 = 0 ==> lo < 4096 ==> MOD (at + off + (18446744073709551616 + lo)) WORD = MOD (d + b) WORD ==>
  WADD (DIFF (P + at) (MOD (P + at) 4096)) off = DIFF t lo /\ lo <= t
proof
  intro; unfold_at h1 [WADD_def, WORD_def]; unfold_at h6 [WORD_def]; unfold [WADD_def, WORD_def]
  note p4 div_mod "P" "4096"; note k4 div_mod "k + at" "4096"; note o4 div_mod "off" "4096"
  have small "b < 4096" { arith }
  have pa "P + at = 4096 * (DIV P 4096 + DIV (k + at) 4096) + b" { arith }
  have rest "MOD (P + at) 4096 = b" { apply arith_mod "P + at" "4096" "DIV P 4096 + DIV (k + at) 4096" "b" >> { assumption | arith } }
  rewrite [rest]
  obtain "?s. s = DIV P 4096 + DIV (k + at) 4096 + DIV off 4096" { exists "DIV P 4096 + DIV (k + at) 4096 + DIV off 4096"; simp }
  have sum "DIFF (P + at) b + off = 4096 * s" { diffs; arith }
  note s5 div_mod "s" "4503599627370496"; have sm "MOD s 4503599627370496 < 4503599627370496" { arith }
  have made "MOD (DIFF (P + at) b + off) 18446744073709551616 = 4096 * MOD s 4503599627370496" { apply arith_mod "DIFF (P + at) b + off" "18446744073709551616" "DIV s 4503599627370496" "4096 * MOD s 4503599627370496" { arith } { arith } }
  note one div_mod "P + d" "18446744073709551616"; note two div_mod "at + off + (18446744073709551616 + lo)" "18446744073709551616"; note three div_mod "d + b" "18446744073709551616"
  have there "t = 4096 * MOD s 4503599627370496 + lo"
  { have far "P + d + 18446744073709551616 * DIV (at + off + (18446744073709551616 + lo)) 18446744073709551616 = 18446744073709551616 * (DIV (d + b) 18446744073709551616 + DIV s 4503599627370496 + 1) + (4096 * MOD s 4503599627370496 + lo)" { arith }
    have le "DIV (at + off + (18446744073709551616 + lo)) 18446744073709551616 <= DIV (d + b) 18446744073709551616 + DIV s 4503599627370496 + 1" { arith }
    rewrite [h1]
    apply arith_mod "P + d" "18446744073709551616" "DIFF (DIV (d + b) 18446744073709551616 + DIV s 4503599627370496 + 1) (DIV (at + off + (18446744073709551616 + lo)) 18446744073709551616)" "4096 * MOD s 4503599627370496 + lo" { diffs; arith } { arith } }
  rewrite [made]; split { diffs; arith } { arith }
qed

theorem wadd_low: !a b. MOD (WADD a b) (alim 1) = WADD a b
proof
  intro; simp [alim_def, pow2_num]; unfold [WADD_def, WORD_def]; note one div_mod "a + b" "18446744073709551616"
  apply arith_mod "MOD (a + b) 18446744073709551616" "18446744073709551616" "0" "MOD (a + b) 18446744073709551616" { arith } { arith }
qed

theorem step_adr: !d off v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Adr d off ==> WADD p off = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }; have made "WADD p off = v" { assumption }
  apply enter "Adr d off" { assumption }; rewrite [go_def, made, pc]; assumption
qed

theorem step_plus: !d n i x v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Addi d n i ==> r n = x ==> WADD x i = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }; have made "WADD x i = v" { assumption }; have from "r n = x" { assumption }
  apply enter "Addi d n i" { assumption }; rewrite [go_def, from, made, pc]; assumption
qed

theorem step_near: !d off v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Pcrel 0 d off) ==> ~(d = 31) ==> WADD p off = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }; have made "WADD p off = v" { assumption }; have far "(d = 31) = F" { simp }
  have low "MOD v (alim 1) = v" { note cut wadd_low "p" "off"; unfold_at cut [made]; assumption }
  apply enter "Ext (Pcrel 0 d off)" { assumption }; rewrite [go_def, ago_def, aput_def, far, select_no, select_yes, reflexive, made, low, pc]; assumption
qed

theorem step_page: !d off v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Pcrel 1 d off) ==> ~(d = 31) ==> WADD (DIFF p (MOD p 4096)) off = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have pc "WADD p 4 = q" { assumption }; have made "WADD (DIFF p (MOD p 4096)) off = v" { assumption }; have far "(d = 31) = F" { simp }
  have no "(1 = 0) = F" { simp }
  have low "MOD v (alim 1) = v" { note cut wadd_low "DIFF p (MOD p 4096)" "off"; unfold_at cut [made]; assumption }
  apply enter "Ext (Pcrel 1 d off)" { assumption }; rewrite [go_def, ago_def, aput_def, far, no, select_no, select_yes, reflexive, made, low, pc]; assumption
qed

theorem step_const: !sf op i k d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Movw sf op d i k) ==> ~(d = 31) ==> MOD (if op = 0 then anot sf (k * pow2 (16 * i)) else if op = 2 then k * pow2 (16 * i) else ains (aget sf r d) (16 * i) 16 k) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have made "MOD (if op = 0 then anot sf (k * pow2 (16 * i)) else if op = 2 then k * pow2 (16 * i) else ains (aget sf r d) (16 * i) 16 k) (alim sf) = v" { assumption }
  apply enter "Ext (Movw sf op d i k)" { assumption }
  rewrite [go_def, ago_def, aput_def, far, select_no, select_yes, made, pc]
  assumption
qed

theorem take_sp: !sf n a x r. r n = a ==> MOD a (alim sf) = x ==> agetsp sf r n = x
proof intro; have own "r n = a" { assumption }; rewrite [agetsp_def, own]; assumption qed

theorem step_insert: !sf i k x d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Movw sf 3 d i k) ==> ~(d = 31) ==> aget sf r d = x ==> MOD (ains x (16 * i) 16 k) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have old "aget sf r d = x" { assumption }
  have made "MOD (ains x (16 * i) 16 k) (alim sf) = v" { assumption }
  apply enter "Ext (Movw sf 3 d i k)" { assumption }
  rewrite [go_def, ago_def, aput_def, far, select_no, select_yes, old, made, pc]
  { assumption | { simp [far, old, made, pc]; assumption } }
qed

theorem step_small: !sf op n k x (ci:bool) d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddI sf op 0 d n k) ==> ~(d = 31) ==> agetsp sf r n = x ==> (op = 1) = ci ==> MOD (asum sf op x k ci) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have turn "(op = 1) = ci" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have made "MOD (asum sf op x k ci) (alim sf) = v" { assumption }
  apply enter "Ext (AddI sf op 0 d n k)" { assumption }
  rewrite [go_def, ago_def, aadd_def, reflexive, turn, select_yes, aputsp_def, o0, made, pc]
  assumption
qed

theorem step_mask: !sf op n nb s t k x d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (LogI sf op d n nb s t) ==> ~(d = 31) ==> ~(op = 3) ==> amask sf nb s t = k ==> aget sf r n = x ==> MOD (alog op x k) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have none "(op = 3) = F" { simp }
  have o0 "aget sf r n = x" { assumption }
  have bits "amask sf nb s t = k" { assumption }
  have made "MOD (alog op x k) (alim sf) = v" { assumption }
  apply enter "Ext (LogI sf op d n nb s t)" { assumption }
  rewrite [go_def, ago_def, alogic_def, none, select_no, select_yes, reflexive, aputsp_def, o0, bits, made, pc]
  assumption
qed

theorem compare_any: !sf x k. x < alim sf ==> k < alim sf ==>
  (MOD (asum sf 1 x k T) (alim sf) = 0 <=> x = k) /\ (alim sf <= asum sf 1 x k T <=> k <= x)
proof
  intro
  have small "MOD x (alim sf) = x" { apply arith_mod "x" "alim sf" "0" "x" >> arith }
  have flip "MOD k (alim sf) = k" { apply arith_mod "k" "alim sf" "0" "k" >> arith }
  have sum "asum sf 1 x k T = x + DIFF (alim sf) k"
  { unfold [asum_def, anot_def]; rewrite [flip]; simp; { arith | { diffs; arith } } }
  rewrite [sum]
  cases "k <= x"
  { have wrap "MOD (x + DIFF (alim sf) k) (alim sf) = DIFF x k" { apply arith_mod "x + DIFF (alim sf) k" "alim sf" "1" "DIFF x k" >> { diffs; arith } }
    rewrite [wrap]; split >> split >> intro >> { arith | { diffs; arith } } }
  { have wrap "MOD (x + DIFF (alim sf) k) (alim sf) = x + DIFF (alim sf) k" { apply arith_mod "x + DIFF (alim sf) k" "alim sf" "0" "x + DIFF (alim sf) k" >> { diffs; arith } }
    rewrite [wrap]; split >> split >> intro >> { arith | { diffs; arith } } }
qed

theorem order_low: !x k. x < 4294967296 ==> k < 4294967296 ==>
  (aneg 0 (MOD (asum 0 1 x k T) (alim 0)) <=> aov 0 1 x k T) = (MOD (k + 2147483648) 4294967296 <= MOD (x + 2147483648) 4294967296)
proof
  intro
  have fx "MOD x 4294967296 = x" { apply arith_mod "x" "4294967296" "0" "x" >> arith }
  have fk "MOD k 4294967296 = k" { apply arith_mod "k" "4294967296" "0" "k" >> arith }
  have half "DIV 4294967296 2 = 2147483648" { arith }
  have ft "MOD (DIFF 4294967295 k) 4294967296 = DIFF 4294967295 k" { apply arith_mod "DIFF 4294967295 k" "4294967296" "0" "DIFF 4294967295 k" >> { diffs; arith } }
  have sum "asum 0 1 x k T = DIFF (x + 4294967296) k" { unfold [asum_def, anot_def]; simp [alim_def, fk]; { arith | { diffs; arith } } }
  unfold [aov_def]; rewrite [sum]; simp [anot_def, aneg_def, alim_def, fx, fk, ft, half]
  cases "2147483648 <= x" { cases "2147483648 <= k" { cases "k <= x" { have ux "MOD (x + 2147483648) 4294967296 = DIFF x 2147483648" { apply arith_mod "x + 2147483648" "4294967296" "1" "DIFF x 2147483648" >> { diffs; arith } }; have uk "MOD (k + 2147483648) 4294967296 = DIFF k 2147483648" { apply arith_mod "k + 2147483648" "4294967296" "1" "DIFF k 2147483648" >> { diffs; arith } }; have m "MOD (DIFF (x + 4294967296) k) 4294967296 = DIFF x k" { apply arith_mod "DIFF (x + 4294967296) k" "4294967296" "1" "DIFF x k" >> { diffs; arith } }; have ax "(2147483648 <= x) = T" { have own "2147483648 <= x" { arith | { diffs; arith } }; simp [own] }; have an "(2147483648 <= DIFF 4294967295 k) = F" { have own "~(2147483648 <= DIFF 4294967295 k)" { arith | { diffs; arith } }; simp [own] }; have ar "(DIFF k 2147483648 <= DIFF x 2147483648) = T" { have own "DIFF k 2147483648 <= DIFF x 2147483648" { arith | { diffs; arith } }; simp [own] }; have ad "(2147483648 <= DIFF x k) = F" { have own "~(2147483648 <= DIFF x k)" { arith | { diffs; arith } }; simp [own] }; simp [ux, uk, m, ax, an, ar, ad] } { have ux "MOD (x + 2147483648) 4294967296 = DIFF x 2147483648" { apply arith_mod "x + 2147483648" "4294967296" "1" "DIFF x 2147483648" >> { diffs; arith } }; have uk "MOD (k + 2147483648) 4294967296 = DIFF k 2147483648" { apply arith_mod "k + 2147483648" "4294967296" "1" "DIFF k 2147483648" >> { diffs; arith } }; have m "MOD (DIFF (x + 4294967296) k) 4294967296 = DIFF (x + 4294967296) k" { apply arith_mod "DIFF (x + 4294967296) k" "4294967296" "0" "DIFF (x + 4294967296) k" >> { diffs; arith } }; have ax "(2147483648 <= x) = T" { have own "2147483648 <= x" { arith | { diffs; arith } }; simp [own] }; have an "(2147483648 <= DIFF 4294967295 k) = F" { have own "~(2147483648 <= DIFF 4294967295 k)" { arith | { diffs; arith } }; simp [own] }; have ar "(DIFF k 2147483648 <= DIFF x 2147483648) = F" { have own "~(DIFF k 2147483648 <= DIFF x 2147483648)" { arith | { diffs; arith } }; simp [own] }; have ad "(2147483648 <= DIFF (x + 4294967296) k) = T" { have own "2147483648 <= DIFF (x + 4294967296) k" { arith | { diffs; arith } }; simp [own] }; simp [ux, uk, m, ax, an, ar, ad] } } { have ux "MOD (x + 2147483648) 4294967296 = DIFF x 2147483648" { apply arith_mod "x + 2147483648" "4294967296" "1" "DIFF x 2147483648" >> { diffs; arith } }; have uk "MOD (k + 2147483648) 4294967296 = k + 2147483648" { apply arith_mod "k + 2147483648" "4294967296" "0" "k + 2147483648" >> { diffs; arith } }; have m "MOD (DIFF (x + 4294967296) k) 4294967296 = DIFF x k" { apply arith_mod "DIFF (x + 4294967296) k" "4294967296" "1" "DIFF x k" >> { diffs; arith } }; have ax "(2147483648 <= x) = T" { have own "2147483648 <= x" { arith | { diffs; arith } }; simp [own] }; have an "(2147483648 <= DIFF 4294967295 k) = T" { have own "2147483648 <= DIFF 4294967295 k" { arith | { diffs; arith } }; simp [own] }; have ar "(k + 2147483648 <= DIFF x 2147483648) = F" { have own "~(k + 2147483648 <= DIFF x 2147483648)" { arith | { diffs; arith } }; simp [own] }; cases "2147483648 <= DIFF x k" >> simp [ux, uk, m, ax, an, ar] } }
  { cases "2147483648 <= k" { have ux "MOD (x + 2147483648) 4294967296 = x + 2147483648" { apply arith_mod "x + 2147483648" "4294967296" "0" "x + 2147483648" >> { diffs; arith } }; have uk "MOD (k + 2147483648) 4294967296 = DIFF k 2147483648" { apply arith_mod "k + 2147483648" "4294967296" "1" "DIFF k 2147483648" >> { diffs; arith } }; have m "MOD (DIFF (x + 4294967296) k) 4294967296 = DIFF (x + 4294967296) k" { apply arith_mod "DIFF (x + 4294967296) k" "4294967296" "0" "DIFF (x + 4294967296) k" >> { diffs; arith } }; have ax "(2147483648 <= x) = F" { have own "~(2147483648 <= x)" { arith | { diffs; arith } }; simp [own] }; have an "(2147483648 <= DIFF 4294967295 k) = F" { have own "~(2147483648 <= DIFF 4294967295 k)" { arith | { diffs; arith } }; simp [own] }; have ar "(DIFF k 2147483648 <= x + 2147483648) = T" { have own "DIFF k 2147483648 <= x + 2147483648" { arith | { diffs; arith } }; simp [own] }; cases "2147483648 <= DIFF (x + 4294967296) k" >> simp [ux, uk, m, ax, an, ar] } { cases "k <= x" { have ux "MOD (x + 2147483648) 4294967296 = x + 2147483648" { apply arith_mod "x + 2147483648" "4294967296" "0" "x + 2147483648" >> { diffs; arith } }; have uk "MOD (k + 2147483648) 4294967296 = k + 2147483648" { apply arith_mod "k + 2147483648" "4294967296" "0" "k + 2147483648" >> { diffs; arith } }; have m "MOD (DIFF (x + 4294967296) k) 4294967296 = DIFF x k" { apply arith_mod "DIFF (x + 4294967296) k" "4294967296" "1" "DIFF x k" >> { diffs; arith } }; have ax "(2147483648 <= x) = F" { have own "~(2147483648 <= x)" { arith | { diffs; arith } }; simp [own] }; have an "(2147483648 <= DIFF 4294967295 k) = T" { have own "2147483648 <= DIFF 4294967295 k" { arith | { diffs; arith } }; simp [own] }; have ar "(k + 2147483648 <= x + 2147483648) = T" { have own "k + 2147483648 <= x + 2147483648" { arith | { diffs; arith } }; simp [own] }; have ad "(2147483648 <= DIFF x k) = F" { have own "~(2147483648 <= DIFF x k)" { arith | { diffs; arith } }; simp [own] }; simp [ux, uk, m, ax, an, ar, ad] } { have ux "MOD (x + 2147483648) 4294967296 = x + 2147483648" { apply arith_mod "x + 2147483648" "4294967296" "0" "x + 2147483648" >> { diffs; arith } }; have uk "MOD (k + 2147483648) 4294967296 = k + 2147483648" { apply arith_mod "k + 2147483648" "4294967296" "0" "k + 2147483648" >> { diffs; arith } }; have m "MOD (DIFF (x + 4294967296) k) 4294967296 = DIFF (x + 4294967296) k" { apply arith_mod "DIFF (x + 4294967296) k" "4294967296" "0" "DIFF (x + 4294967296) k" >> { diffs; arith } }; have ax "(2147483648 <= x) = F" { have own "~(2147483648 <= x)" { arith | { diffs; arith } }; simp [own] }; have an "(2147483648 <= DIFF 4294967295 k) = T" { have own "2147483648 <= DIFF 4294967295 k" { arith | { diffs; arith } }; simp [own] }; have ar "(k + 2147483648 <= x + 2147483648) = F" { have own "~(k + 2147483648 <= x + 2147483648)" { arith | { diffs; arith } }; simp [own] }; have ad "(2147483648 <= DIFF (x + 4294967296) k) = T" { have own "2147483648 <= DIFF (x + 4294967296) k" { arith | { diffs; arith } }; simp [own] }; simp [ux, uk, m, ax, an, ar, ad] } } }
qed

theorem order_word: !x k. x < 18446744073709551616 ==> k < 18446744073709551616 ==>
  (aneg 1 (MOD (asum 1 1 x k T) (alim 1)) <=> aov 1 1 x k T) = (MOD (k + 9223372036854775808) 18446744073709551616 <= MOD (x + 9223372036854775808) 18446744073709551616)
proof
  intro
  have fx "MOD x 18446744073709551616 = x" { apply arith_mod "x" "18446744073709551616" "0" "x" >> arith }
  have fk "MOD k 18446744073709551616 = k" { apply arith_mod "k" "18446744073709551616" "0" "k" >> arith }
  have half "DIV 18446744073709551616 2 = 9223372036854775808" { arith }
  have ft "MOD (DIFF 18446744073709551615 k) 18446744073709551616 = DIFF 18446744073709551615 k" { apply arith_mod "DIFF 18446744073709551615 k" "18446744073709551616" "0" "DIFF 18446744073709551615 k" >> { diffs; arith } }
  have sum "asum 1 1 x k T = DIFF (x + 18446744073709551616) k" { unfold [asum_def, anot_def]; simp [alim_def, WORD_def, fk]; { arith | { diffs; arith } } }
  unfold [aov_def]; rewrite [sum]; simp [anot_def, aneg_def, alim_def, WORD_def, fx, fk, ft, half]
  cases "9223372036854775808 <= x" { cases "9223372036854775808 <= k" { cases "k <= x" { have ux "MOD (x + 9223372036854775808) 18446744073709551616 = DIFF x 9223372036854775808" { apply arith_mod "x + 9223372036854775808" "18446744073709551616" "1" "DIFF x 9223372036854775808" >> { diffs; arith } }; have uk "MOD (k + 9223372036854775808) 18446744073709551616 = DIFF k 9223372036854775808" { apply arith_mod "k + 9223372036854775808" "18446744073709551616" "1" "DIFF k 9223372036854775808" >> { diffs; arith } }; have m "MOD (DIFF (x + 18446744073709551616) k) 18446744073709551616 = DIFF x k" { apply arith_mod "DIFF (x + 18446744073709551616) k" "18446744073709551616" "1" "DIFF x k" >> { diffs; arith } }; have ax "(9223372036854775808 <= x) = T" { have own "9223372036854775808 <= x" { arith | { diffs; arith } }; simp [own] }; have an "(9223372036854775808 <= DIFF 18446744073709551615 k) = F" { have own "~(9223372036854775808 <= DIFF 18446744073709551615 k)" { arith | { diffs; arith } }; simp [own] }; have ar "(DIFF k 9223372036854775808 <= DIFF x 9223372036854775808) = T" { have own "DIFF k 9223372036854775808 <= DIFF x 9223372036854775808" { arith | { diffs; arith } }; simp [own] }; have ad "(9223372036854775808 <= DIFF x k) = F" { have own "~(9223372036854775808 <= DIFF x k)" { arith | { diffs; arith } }; simp [own] }; simp [ux, uk, m, ax, an, ar, ad] } { have ux "MOD (x + 9223372036854775808) 18446744073709551616 = DIFF x 9223372036854775808" { apply arith_mod "x + 9223372036854775808" "18446744073709551616" "1" "DIFF x 9223372036854775808" >> { diffs; arith } }; have uk "MOD (k + 9223372036854775808) 18446744073709551616 = DIFF k 9223372036854775808" { apply arith_mod "k + 9223372036854775808" "18446744073709551616" "1" "DIFF k 9223372036854775808" >> { diffs; arith } }; have m "MOD (DIFF (x + 18446744073709551616) k) 18446744073709551616 = DIFF (x + 18446744073709551616) k" { apply arith_mod "DIFF (x + 18446744073709551616) k" "18446744073709551616" "0" "DIFF (x + 18446744073709551616) k" >> { diffs; arith } }; have ax "(9223372036854775808 <= x) = T" { have own "9223372036854775808 <= x" { arith | { diffs; arith } }; simp [own] }; have an "(9223372036854775808 <= DIFF 18446744073709551615 k) = F" { have own "~(9223372036854775808 <= DIFF 18446744073709551615 k)" { arith | { diffs; arith } }; simp [own] }; have ar "(DIFF k 9223372036854775808 <= DIFF x 9223372036854775808) = F" { have own "~(DIFF k 9223372036854775808 <= DIFF x 9223372036854775808)" { arith | { diffs; arith } }; simp [own] }; have ad "(9223372036854775808 <= DIFF (x + 18446744073709551616) k) = T" { have own "9223372036854775808 <= DIFF (x + 18446744073709551616) k" { arith | { diffs; arith } }; simp [own] }; simp [ux, uk, m, ax, an, ar, ad] } } { have ux "MOD (x + 9223372036854775808) 18446744073709551616 = DIFF x 9223372036854775808" { apply arith_mod "x + 9223372036854775808" "18446744073709551616" "1" "DIFF x 9223372036854775808" >> { diffs; arith } }; have uk "MOD (k + 9223372036854775808) 18446744073709551616 = k + 9223372036854775808" { apply arith_mod "k + 9223372036854775808" "18446744073709551616" "0" "k + 9223372036854775808" >> { diffs; arith } }; have m "MOD (DIFF (x + 18446744073709551616) k) 18446744073709551616 = DIFF x k" { apply arith_mod "DIFF (x + 18446744073709551616) k" "18446744073709551616" "1" "DIFF x k" >> { diffs; arith } }; have ax "(9223372036854775808 <= x) = T" { have own "9223372036854775808 <= x" { arith | { diffs; arith } }; simp [own] }; have an "(9223372036854775808 <= DIFF 18446744073709551615 k) = T" { have own "9223372036854775808 <= DIFF 18446744073709551615 k" { arith | { diffs; arith } }; simp [own] }; have ar "(k + 9223372036854775808 <= DIFF x 9223372036854775808) = F" { have own "~(k + 9223372036854775808 <= DIFF x 9223372036854775808)" { arith | { diffs; arith } }; simp [own] }; cases "9223372036854775808 <= DIFF x k" >> simp [ux, uk, m, ax, an, ar] } }
  { cases "9223372036854775808 <= k" { have ux "MOD (x + 9223372036854775808) 18446744073709551616 = x + 9223372036854775808" { apply arith_mod "x + 9223372036854775808" "18446744073709551616" "0" "x + 9223372036854775808" >> { diffs; arith } }; have uk "MOD (k + 9223372036854775808) 18446744073709551616 = DIFF k 9223372036854775808" { apply arith_mod "k + 9223372036854775808" "18446744073709551616" "1" "DIFF k 9223372036854775808" >> { diffs; arith } }; have m "MOD (DIFF (x + 18446744073709551616) k) 18446744073709551616 = DIFF (x + 18446744073709551616) k" { apply arith_mod "DIFF (x + 18446744073709551616) k" "18446744073709551616" "0" "DIFF (x + 18446744073709551616) k" >> { diffs; arith } }; have ax "(9223372036854775808 <= x) = F" { have own "~(9223372036854775808 <= x)" { arith | { diffs; arith } }; simp [own] }; have an "(9223372036854775808 <= DIFF 18446744073709551615 k) = F" { have own "~(9223372036854775808 <= DIFF 18446744073709551615 k)" { arith | { diffs; arith } }; simp [own] }; have ar "(DIFF k 9223372036854775808 <= x + 9223372036854775808) = T" { have own "DIFF k 9223372036854775808 <= x + 9223372036854775808" { arith | { diffs; arith } }; simp [own] }; cases "9223372036854775808 <= DIFF (x + 18446744073709551616) k" >> simp [ux, uk, m, ax, an, ar] } { cases "k <= x" { have ux "MOD (x + 9223372036854775808) 18446744073709551616 = x + 9223372036854775808" { apply arith_mod "x + 9223372036854775808" "18446744073709551616" "0" "x + 9223372036854775808" >> { diffs; arith } }; have uk "MOD (k + 9223372036854775808) 18446744073709551616 = k + 9223372036854775808" { apply arith_mod "k + 9223372036854775808" "18446744073709551616" "0" "k + 9223372036854775808" >> { diffs; arith } }; have m "MOD (DIFF (x + 18446744073709551616) k) 18446744073709551616 = DIFF x k" { apply arith_mod "DIFF (x + 18446744073709551616) k" "18446744073709551616" "1" "DIFF x k" >> { diffs; arith } }; have ax "(9223372036854775808 <= x) = F" { have own "~(9223372036854775808 <= x)" { arith | { diffs; arith } }; simp [own] }; have an "(9223372036854775808 <= DIFF 18446744073709551615 k) = T" { have own "9223372036854775808 <= DIFF 18446744073709551615 k" { arith | { diffs; arith } }; simp [own] }; have ar "(k + 9223372036854775808 <= x + 9223372036854775808) = T" { have own "k + 9223372036854775808 <= x + 9223372036854775808" { arith | { diffs; arith } }; simp [own] }; have ad "(9223372036854775808 <= DIFF x k) = F" { have own "~(9223372036854775808 <= DIFF x k)" { arith | { diffs; arith } }; simp [own] }; simp [ux, uk, m, ax, an, ar, ad] } { have ux "MOD (x + 9223372036854775808) 18446744073709551616 = x + 9223372036854775808" { apply arith_mod "x + 9223372036854775808" "18446744073709551616" "0" "x + 9223372036854775808" >> { diffs; arith } }; have uk "MOD (k + 9223372036854775808) 18446744073709551616 = k + 9223372036854775808" { apply arith_mod "k + 9223372036854775808" "18446744073709551616" "0" "k + 9223372036854775808" >> { diffs; arith } }; have m "MOD (DIFF (x + 18446744073709551616) k) 18446744073709551616 = DIFF (x + 18446744073709551616) k" { apply arith_mod "DIFF (x + 18446744073709551616) k" "18446744073709551616" "0" "DIFF (x + 18446744073709551616) k" >> { diffs; arith } }; have ax "(9223372036854775808 <= x) = F" { have own "~(9223372036854775808 <= x)" { arith | { diffs; arith } }; simp [own] }; have an "(9223372036854775808 <= DIFF 18446744073709551615 k) = T" { have own "9223372036854775808 <= DIFF 18446744073709551615 k" { arith | { diffs; arith } }; simp [own] }; have ar "(k + 9223372036854775808 <= x + 9223372036854775808) = F" { have own "~(k + 9223372036854775808 <= x + 9223372036854775808)" { arith | { diffs; arith } }; simp [own] }; have ad "(9223372036854775808 <= DIFF (x + 18446744073709551616) k) = T" { have own "9223372036854775808 <= DIFF (x + 18446744073709551616) k" { arith | { diffs; arith } }; simp [own] }; simp [ux, uk, m, ax, an, ar, ad] } } }
qed

define turned_up sf v = MOD (v + DIV (alim sf) 2) (alim sf);

theorem compare_order: !sf x k. x < alim sf ==> k < alim sf ==>
  (aneg sf (MOD (asum sf 1 x k T) (alim sf)) <=> aov sf 1 x k T) = (turned_up sf k <= turned_up sf x)
proof
  intro
  have small "x < alim sf" { assumption }
  have less "k < alim sf" { assumption }
  cases "sf = 0"
  { have mine "sf = 0" { assumption }
    have limit "alim sf = 4294967296" { rewrite [mine]; simp [alim_def] }
    have half "DIV 4294967296 2 = 2147483648" { arith }
    have sx "x < 4294967296" { unfold_at small [limit]; assumption }
    have sk "k < 4294967296" { unfold_at less [limit]; assumption }
    note done order_low "x" "k"
    unfold [turned_up_def]; rewrite [limit, half]; rewrite [mine]
    have zero "alim 0 = 4294967296" { simp [alim_def] }
    unfold_at done [zero]; assumption }
  { have other "(sf = 0) = F" { simp }
    have limit "alim sf = 18446744073709551616" { simp [alim_def, other, WORD_def] }
    have half "DIV 18446744073709551616 2 = 9223372036854775808" { arith }
    have sx "x < 18446744073709551616" { unfold_at small [limit]; assumption }
    have sk "k < 18446744073709551616" { unfold_at less [limit]; assumption }
    note done order_word "x" "k"
    have one "alim 1 = 18446744073709551616" { simp [alim_def, WORD_def] }
    unfold_at done [one, aov_def, aneg_def, asum_def, anot_def, half]
    unfold [turned_up_def, aov_def, aneg_def, asum_def, anot_def]; rewrite [limit, half]; assumption }
qed

theorem step_also: !sf im n v k f x w q g R W (r:num -> num) z c p (h:num -> num) nf vf P.
  g p = Ext (Ccmp sf 1 im n v k f) ==> aholds k z c nf vf ==> aget sf r n = x ==> (if im = 1 then v else aget sf r v) = w ==> x < alim sf ==> w < alim sf ==> WADD p 4 = q ==>
  (!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns g R W (Mach r (x = w) (w <= x) q h a b) P) ==>
  returns g R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have order "(aneg sf (MOD (asum sf 1 x w T) (alim sf)) <=> aov sf 1 x w T) = (turned_up sf w <= turned_up sf x)" { apply compare_order >> assumption }
  have pc "WADD p 4 = q" { assumption }
  have holds "aholds k z c nf vf = T" { simp }
  have o0 "aget sf r n = x" { assumption }
  have o1 "(if im = 1 then v else aget sf r v) = w" { assumption }
  have one "(1 = 1) = T" { simp }
  apply enter "Ext (Ccmp sf 1 im n v k f)" { assumption }
  have rest "!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns g R W (Mach r (x = w) (w <= x) q h a b) P" { assumption }
  rewrite [go_def, ago_def, holds, select_yes, one, o0, o1, same, more, pc]
  apply rest >> assumption
qed

theorem step_also_not: !sf im n v k f t e q g R W (r:num -> num) z c p (h:num -> num) nf vf P.
  g p = Ext (Ccmp sf 1 im n v k f) ==> ~aholds k z c nf vf ==> (MOD (DIV f 4) 2 = 1) = t ==> (MOD (DIV f 2) 2 = 1) = e ==> WADD p 4 = q ==>
  (!a b. returns g R W (Mach r t e q h a b) P) ==>
  returns g R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have holds "aholds k z c nf vf = F" { simp }
  have t0 "(MOD (DIV f 4) 2 = 1) = t" { assumption }
  have e0 "(MOD (DIV f 2) 2 = 1) = e" { assumption }
  have zero "(afield f 2 1 = 1) = t" { simp [afield_def, pow2_num, pow2_def]; assumption }
  have carry "(afield f 1 1 = 1) = e" { simp [afield_def, pow2_num, pow2_def]; assumption }
  have rest "!a b. returns g R W (Mach r t e q h a b) P" { assumption }
  apply enter "Ext (Ccmp sf 1 im n v k f)" { assumption }
  rewrite [go_def, ago_def, holds, select_no, zero, carry, pc]
  apply rest
qed

theorem step_compare: !sf t n m a x y w q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddR sf 1 1 t 31 n m a) ==> aget sf r n = x ==> aget sf r m = y ==> ashift sf t y a = w ==> x < alim sf ==> w < alim sf ==> WADD p 4 = q ==>
  (!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach r (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have order "(aneg sf (MOD (asum sf 1 x w T) (alim sf)) <=> aov sf 1 x w T) = (turned_up sf w <= turned_up sf x)" { apply compare_order >> assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have side "ashift sf t y a = w" { assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddR sf 1 1 t 31 n m a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, o1, side, more, select_yes, same, pc]
  have rest "!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach r (x = w) (w <= x) q h a b) P" { assumption }
  apply rest >> assumption
qed

theorem step_minus: !sf t n m a x y w d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddR sf 1 1 t d n m a) ==> aget sf r n = x ==> aget sf r m = y ==> ashift sf t y a = w ==> x < alim sf ==> w < alim sf ==> ~(d = 31) ==> MOD (asum sf 1 x w T) (alim sf) = v ==> WADD p 4 = q ==>
  (!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach (UPDATE r d v) (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have order "(aneg sf (MOD (asum sf 1 x w T) (alim sf)) <=> aov sf 1 x w T) = (turned_up sf w <= turned_up sf x)" { apply compare_order >> assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have side "ashift sf t y a = w" { assumption }
  have far "(d = 31) = F" { simp }
  have made "MOD (asum sf 1 x w T) (alim sf) = v" { assumption }
  unfold_at order [made]
  have zero "(v = 0) = (x = w)" { unfold_at same [made]; assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddR sf 1 1 t d n m a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, o1, side, more, far, select_no, made, zero, pc]
  have rest "!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach (UPDATE r d v) (x = w) (w <= x) q h a b) P" { assumption }
  apply rest >> assumption
qed

theorem step_compare_small: !sf n x w q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddI sf 1 1 31 n w) ==> agetsp sf r n = x ==> x < alim sf ==> w < alim sf ==> WADD p 4 = q ==>
  (!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach r (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have order "(aneg sf (MOD (asum sf 1 x w T) (alim sf)) <=> aov sf 1 x w T) = (turned_up sf w <= turned_up sf x)" { apply compare_order >> assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddI sf 1 1 31 n w)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, more, select_yes, same, pc]
  have rest "!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach r (x = w) (w <= x) q h a b) P" { assumption }
  apply rest >> assumption
qed

theorem step_minus_small: !sf n x w d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddI sf 1 1 d n w) ==> agetsp sf r n = x ==> x < alim sf ==> w < alim sf ==> ~(d = 31) ==> MOD (asum sf 1 x w T) (alim sf) = v ==> WADD p 4 = q ==>
  (!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach (UPDATE r d v) (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have order "(aneg sf (MOD (asum sf 1 x w T) (alim sf)) <=> aov sf 1 x w T) = (turned_up sf w <= turned_up sf x)" { apply compare_order >> assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have far "(d = 31) = F" { simp }
  have made "MOD (asum sf 1 x w T) (alim sf) = v" { assumption }
  unfold_at order [made]
  have zero "(v = 0) = (x = w)" { unfold_at same [made]; assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddI sf 1 1 d n w)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, more, far, select_no, made, zero, pc]
  have rest "!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach (UPDATE r d v) (x = w) (w <= x) q h a b) P" { assumption }
  apply rest >> assumption
qed

theorem step_compare_wide: !sf n m o a x u w q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddX sf 1 1 31 n m o a) ==> agetsp sf r n = x ==> aget 1 r m = u ==> MOD (aext o u * pow2 a) (alim sf) = w ==> x < alim sf ==> w < alim sf ==> WADD p 4 = q ==>
  (!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach r (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have order "(aneg sf (MOD (asum sf 1 x w T) (alim sf)) <=> aov sf 1 x w T) = (turned_up sf w <= turned_up sf x)" { apply compare_order >> assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have o1 "aget 1 r m = u" { assumption }
  have side "MOD (aext o u * pow2 a) (alim sf) = w" { assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddX sf 1 1 31 n m o a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, o1, side, more, select_yes, same, pc]
  have rest "!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach r (x = w) (w <= x) q h a b) P" { assumption }
  apply rest >> assumption
qed

theorem step_plus_small: !sf n x w v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddI sf 0 1 31 n w) ==> agetsp sf r n = x ==> MOD (asum sf 0 x w F) (alim sf) = v ==> WADD p 4 = q ==>
  (!c a b. returns f R W (Mach r (v = 0) c q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have one "(1 = 0) = F" { simp }
  have made "MOD (asum sf 0 x w F) (alim sf) = v" { assumption }
  have turn "(0 = 1) = F" { simp }
  apply enter "Ext (AddI sf 0 1 31 n w)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, turn, select_yes, made, pc]
  have rest "!c a b. returns f R W (Mach r (v = 0) c q h a b) P" { assumption }
  apply rest
qed

theorem step_plus_small_put: !sf n x w v d q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddI sf 0 1 d n w) ==> agetsp sf r n = x ==> MOD (asum sf 0 x w F) (alim sf) = v ==> ~(d = 31) ==> WADD p 4 = q ==>
  (!c a b. returns f R W (Mach (UPDATE r d v) (v = 0) c q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have one "(1 = 0) = F" { simp }
  have made "MOD (asum sf 0 x w F) (alim sf) = v" { assumption }
  have turn "(0 = 1) = F" { simp }
  have far "(d = 31) = F" { simp }
  apply enter "Ext (AddI sf 0 1 d n w)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, far, o0, turn, select_yes, select_no, made, pc]
  have rest "!c a b. returns f R W (Mach (UPDATE r d v) (v = 0) c q h a b) P" { assumption }
  apply rest
qed

theorem step_minus_wide: !sf n m o a x u w d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddX sf 1 1 d n m o a) ==> agetsp sf r n = x ==> aget 1 r m = u ==> MOD (aext o u * pow2 a) (alim sf) = w ==> x < alim sf ==> w < alim sf ==> ~(d = 31) ==> MOD (asum sf 1 x w T) (alim sf) = v ==> WADD p 4 = q ==>
  (!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach (UPDATE r d v) (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have order "(aneg sf (MOD (asum sf 1 x w T) (alim sf)) <=> aov sf 1 x w T) = (turned_up sf w <= turned_up sf x)" { apply compare_order >> assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have o1 "aget 1 r m = u" { assumption }
  have side "MOD (aext o u * pow2 a) (alim sf) = w" { assumption }
  have far "(d = 31) = F" { simp }
  have made "MOD (asum sf 1 x w T) (alim sf) = v" { assumption }
  unfold_at order [made]
  have zero "(v = 0) = (x = w)" { unfold_at same [made]; assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddX sf 1 1 d n m o a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, o1, side, more, far, select_no, made, zero, pc]
  have rest "!a b. (a <=> b) = (turned_up sf w <= turned_up sf x) ==> returns f R W (Mach (UPDATE r d v) (x = w) (w <= x) q h a b) P" { assumption }
  apply rest >> assumption
qed

theorem step_wide: !sf op n m o a x u w (ci:bool) d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddX sf op 0 d n m o a) ==> ~(d = 31) ==> agetsp sf r n = x ==> aget 1 r m = u ==> MOD (aext o u * pow2 a) (alim sf) = w ==> (op = 1) = ci ==> MOD (asum sf op x w ci) (alim sf) = v ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have far "(d = 31) = F" { simp }
  have turn "(op = 1) = ci" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have o2 "aget 1 r m = u" { assumption }
  have o1 "MOD (aext o u * pow2 a) (alim sf) = w" { assumption }
  have made "MOD (asum sf op x w ci) (alim sf) = v" { assumption }
  apply enter "Ext (AddX sf op 0 d n m o a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, reflexive, turn, select_yes, aputsp_def, o0, o2, o1, made, pc]
  assumption
qed

theorem code_bits: !sf t n m a x y w v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (LogR sf 3 0 t 31 n m a) ==> aget sf r n = x ==> aget sf r m = y ==> ashift sf t y a = w ==> BAND x w = v ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach r (v = 0) F q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have o2 "ashift sf t y a = w" { assumption }
  have made "BAND x w = v" { assumption }
  apply enter "Ext (LogR sf 3 0 t 31 n m a)" { assumption }
  rewrite [go_def, ago_def, alogic_def, select_yes, reflexive, aput_def, o0, o1, o2, made, select_yes, pc]
  { assumption | { simp; assumption } }
qed

theorem code_bits_put: !sf t n m a x y w v d q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (LogR sf 3 0 t d n m a) ==> aget sf r n = x ==> aget sf r m = y ==> ashift sf t y a = w ==> BAND x w = v ==> ~(d = 31) ==> MOD v (alim sf) = v ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach (UPDATE r d v) (v = 0) F q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have o2 "ashift sf t y a = w" { assumption }
  have made "BAND x w = v" { assumption }
  have far "(d = 31) = F" { simp }
  have cut "MOD v (alim sf) = v" { assumption }
  apply enter "Ext (LogR sf 3 0 t d n m a)" { assumption }
  rewrite [go_def, ago_def, alogic_def, select_yes, reflexive, aput_def, o0, o1, o2, made, far, select_no, cut, pc]
  { assumption | { simp; assumption } }
qed

theorem code_bits_small: !sf n nb s t x w v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (LogI sf 3 31 n nb s t) ==> aget sf r n = x ==> amask sf nb s t = w ==> BAND x w = v ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach r (v = 0) F q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "aget sf r n = x" { assumption }
  have o1 "amask sf nb s t = w" { assumption }
  have made "BAND x w = v" { assumption }
  apply enter "Ext (LogI sf 3 31 n nb s t)" { assumption }
  rewrite [go_def, ago_def, alogic_def, select_yes, reflexive, aput_def, o0, o1, made, select_yes, pc]
  { assumption | { simp; assumption } }
qed

theorem code_bits_small_put: !sf n nb s t x w v d q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (LogI sf 3 d n nb s t) ==> aget sf r n = x ==> amask sf nb s t = w ==> BAND x w = v ==> ~(d = 31) ==> MOD v (alim sf) = v ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach (UPDATE r d v) (v = 0) F q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "aget sf r n = x" { assumption }
  have o1 "amask sf nb s t = w" { assumption }
  have made "BAND x w = v" { assumption }
  have far "(d = 31) = F" { simp }
  have cut "MOD v (alim sf) = v" { assumption }
  apply enter "Ext (LogI sf 3 d n nb s t)" { assumption }
  rewrite [go_def, ago_def, alogic_def, select_yes, reflexive, aput_def, o0, o1, made, far, select_no, cut, pc]
  { assumption | { simp; assumption } }
qed

theorem step_zero: !sf o t x off q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Cbr sf o t off) ==> aget sf r t = x ==> (if ((x = 0) = (o = 0)) then WADD p off else WADD p 4) = q ==>
  returns f R W (Mach r z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have own "aget sf r t = x" { assumption }
  have pc "(if ((x = 0) = (o = 0)) then WADD p off else WADD p 4) = q" { assumption }
  apply enter "Ext (Cbr sf o t off)" { assumption }
  rewrite [go_def, ago_def, own, pc]; assumption
qed

theorem step_bit: !o t b w x off q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Tbr o t b off) ==> aget 1 r t = w ==> afield w b 1 = x ==> (if ((x = 0) = (o = 0)) then WADD p off else WADD p 4) = q ==>
  returns f R W (Mach r z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have own "aget 1 r t = w" { assumption }
  have one "afield w b 1 = x" { assumption }
  have pc "(if ((x = 0) = (o = 0)) then WADD p off else WADD p 4) = q" { assumption }
  apply enter "Ext (Tbr o t b off)" { assumption }
  rewrite [go_def, ago_def, own, one, pc]; assumption
qed

theorem step_cond: !k b off q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Bcond k off) ==> (aholds k z c nf vf = b) ==> (if b then WADD p off else WADD p 4) = q ==>
  returns f R W (Mach r z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have own "aholds k z c nf vf = b" { assumption }
  have pc "(if b then WADD p off else WADD p 4) = q" { assumption }
  apply enter "Ext (Bcond k off)" { assumption }
  rewrite [go_def, ago_def, own, pc]; assumption
qed

theorem unsigned_flags: !x w nf vf.
  (aholds 0 (x = w) (w <= x) nf vf <=> x = w) /\
  (aholds 1 (x = w) (w <= x) nf vf <=> ~(x = w)) /\
  (aholds 2 (x = w) (w <= x) nf vf <=> w <= x) /\
  (aholds 3 (x = w) (w <= x) nf vf <=> ~(w <= x)) /\
  (aholds 8 (x = w) (w <= x) nf vf <=> w < x) /\
  (aholds 9 (x = w) (w <= x) nf vf <=> ~(w < x))
proof
  intro
  have more "(w <= x /\ ~(x = w)) <=> w < x" { split { intro; arith } { intro; split >> arith } }
  simp [aholds_def, more]
qed

define signed_test k u v = if k = 10 then v <= u else if k = 11 then ~(v <= u) else if k = 12 then v < u else ~(v < u);

theorem turned_value: !sf v. v < alim sf ==> (v < DIV (alim sf) 2 /\ turned_up sf v = v + DIV (alim sf) 2) \/ (DIV (alim sf) 2 <= v /\ turned_up sf v + DIV (alim sf) 2 = v)
proof
  intro
  have small "v < alim sf" { assumption }
  have both "?e. alim sf = 2 * e /\ DIV (alim sf) 2 = e"
  { cases "sf = 0" { exists "2147483648"; simp [alim_def]; { arith | split >> arith } } { exists "9223372036854775808"; simp [alim_def, WORD_def]; { arith | split >> arith } } }
  cases both
  have whole "alim sf = 2 * e" { assumption }
  have half "DIV (alim sf) 2 = e" { assumption }
  unfold_at small [whole]
  unfold [turned_up_def]; rewrite [half]; rewrite [whole]
  cases "v < e"
  { left; split { assumption } { apply arith_mod "v + e" "2 * e" "0" "v + e" >> arith } }
  { right; split { arith } { have m "MOD (v + e) (2 * e) = DIFF v e" { apply arith_mod "v + e" "2 * e" "1" "DIFF v e" >> { diffs; arith } }; rewrite [m]; diffs; arith } }
qed

theorem limit_half: !sf. alim sf = 2 * DIV (alim sf) 2
proof intro; cases "sf = 0" { simp [alim_def]; arith } { simp [alim_def, WORD_def]; arith } qed

theorem signed_holds: !k sf x w c nf vf. 10 <= k ==> k <= 13 ==> (nf <=> vf) = (turned_up sf w <= turned_up sf x) ==> x < alim sf ==> w < alim sf ==>
  aholds k (x = w) c nf vf = signed_test k (turned_up sf x) (turned_up sf w)
proof
  intro
  have same "(nf <=> vf) = (turned_up sf w <= turned_up sf x)" { assumption }
  note first turned_value "sf" "x"
  note second turned_value "sf" "w"
  note whole limit_half "sf"
  have order "(~(x = w) /\ turned_up sf w <= turned_up sf x) = (turned_up sf w < turned_up sf x)"
  { cases first >> cases second >> { split >> intro >> arith } }
  have way "k = 10 \/ k = 11 \/ k = 12 \/ k = 13" { arith }
  cases way >> { have mine "k = k" { simp }; simp [aholds_def, signed_test_def, same, order] }
qed

theorem turned_low: !v. turned_up 0 v = MOD (v + 2147483648) 4294967296
proof intro; have half "DIV 4294967296 2 = 2147483648" { arith }; simp [turned_up_def, alim_def, half] qed

theorem turned_word: !v. turned_up 1 v = MOD (v + 9223372036854775808) 18446744073709551616
proof intro; have half "DIV 18446744073709551616 2 = 9223372036854775808" { arith }; simp [turned_up_def, alim_def, WORD_def, half] qed

theorem signed_true: !sf x w k c nf vf. 10 <= k ==> k <= 13 ==> (nf <=> vf) = (turned_up sf w <= turned_up sf x) ==> x < alim sf ==> w < alim sf ==>
  signed_test k (turned_up sf x) (turned_up sf w) ==> aholds k (x = w) c nf vf
proof
  intro
  have holds "aholds k (x = w) c nf vf = signed_test k (turned_up sf x) (turned_up sf w)" { apply signed_holds >> assumption }
  rewrite [holds]; assumption
qed

theorem signed_false: !sf x w k c nf vf. 10 <= k ==> k <= 13 ==> (nf <=> vf) = (turned_up sf w <= turned_up sf x) ==> x < alim sf ==> w < alim sf ==>
  ~signed_test k (turned_up sf x) (turned_up sf w) ==> ~aholds k (x = w) c nf vf
proof
  intro
  have holds "aholds k (x = w) c nf vf = signed_test k (turned_up sf x) (turned_up sf w)" { apply signed_holds >> assumption }
  have value "signed_test k (turned_up sf x) (turned_up sf w) = F" { simp }
  have taken "aholds k (x = w) c nf vf" { assumption }
  unfold_at taken [holds, value]
  assumption
qed

theorem step_cond_signed: !k sf x w b off q f R W (r:num -> num) c p (h:num -> num) nf vf P.
  f p = Ext (Bcond k off) ==> 10 <= k ==> k <= 13 ==> (nf <=> vf) = (turned_up sf w <= turned_up sf x) ==> x < alim sf ==> w < alim sf ==>
  signed_test k (turned_up sf x) (turned_up sf w) = b ==> (if b then WADD p off else WADD p 4) = q ==>
  returns f R W (Mach r (x = w) c q h nf vf) P ==>
  returns f R W (Mach r (x = w) c p h nf vf) P
proof
  intro
  have holds "aholds k (x = w) c nf vf = signed_test k (turned_up sf x) (turned_up sf w)" { apply signed_holds >> assumption }
  have value "signed_test k (turned_up sf x) (turned_up sf w) = b" { assumption }
  unfold_at holds [value]
  apply step_cond "k" "b" "off" "q" >> assumption
qed

theorem fine: !(R:num -> bool) r n a k. ~(n = 31) ==> a + k <= WORD ==> permits R a k ==> aok R r n a k = T
proof intro; apply access_ok { assumption } { assumption } { have ok "permits R a k" { assumption }; unfold_at ok [permits_def]; assumption } qed

theorem step_load_near: !sz kd k t n off b a v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldst sz kd t n 0 off) ==> r n = b ==> ~(n = 31) ==> pow2 sz = k ==> WADD b off = a ==> a + k <= WORD ==> permits R a k ==> ~(kd = 0) ==> ~(t = 31) ==> aldv kd k (load k h a) = v ==> v < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE (r) t v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o2 "pow2 sz = k" { assumption }
  have o3 "WADD b off = a" { assumption }
  have o8 "aldv kd k (load k h a) = v" { assumption }
  have away "(n = 31) = F" { simp }
  have good "aok R r n a k = T" { apply fine >> assumption }
  have some "(kd = 0) = F" { simp }
  have far "(t = 31) = F" { simp }
  have cut "MOD v WORD = v" { apply within_word; assumption }
  have limit "alim 1 = WORD" { simp [alim_def] }
  apply enter "Ext (Ldst sz kd t n 0 off)" { assumption }
  simp [go_def, ago_def, amem_def, aaddr_def, awb_def, good, reflexive, select_yes, some, far, select_no, aput_def, cut, limit, o0, o2, o3, o8, pc]; assumption
qed

theorem step_store_near: !sz k t n off b a x g2 q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldst sz 0 t n 0 off) ==> r n = b ==> ~(n = 31) ==> pow2 sz = k ==> WADD b off = a ==> a + k <= WORD ==> permits W a k ==> aget 1 r t = x ==> store k h a x = g2 ==> WADD p 4 = q ==>
  returns f R W (Mach (r) z c q g2 nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o2 "pow2 sz = k" { assumption }
  have o3 "WADD b off = a" { assumption }
  have o6 "aget 1 r t = x" { assumption }
  have o7 "store k h a x = g2" { assumption }
  have away "(n = 31) = F" { simp }
  have good "aok W r n a k = T" { apply fine >> assumption }
  apply enter "Ext (Ldst sz 0 t n 0 off)" { assumption }
  simp [go_def, ago_def, amem_def, aaddr_def, awb_def, good, reflexive, select_yes, o0, o2, o3, o6, o7, pc]; assumption
qed

theorem step_load_after: !sz kd k t n off a g v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldst sz kd t n 2 off) ==> r n = a ==> ~(n = 31) ==> pow2 sz = k ==> WADD a off = g ==> a + k <= WORD ==> permits R a k ==> ~(kd = 0) ==> ~(t = 31) ==> aldv kd k (load k h a) = v ==> v < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE (UPDATE r n g) t v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = a" { assumption }
  have o2 "pow2 sz = k" { assumption }
  have o3 "WADD a off = g" { assumption }
  have o8 "aldv kd k (load k h a) = v" { assumption }
  have away "(n = 31) = F" { simp }
  have good "aok R r n a k = T" { apply fine >> assumption }
  have some "(kd = 0) = F" { simp }
  have far "(t = 31) = F" { simp }
  have cut "MOD v WORD = v" { apply within_word; assumption }
  have limit "alim 1 = WORD" { simp [alim_def] }
  apply enter "Ext (Ldst sz kd t n 2 off)" { assumption }
  simp [go_def, ago_def, amem_def, aaddr_def, awb_def, good, reflexive, select_yes, some, far, select_no, aput_def, cut, limit, o0, o2, o3, o8, pc]; assumption
qed

theorem step_store_after: !sz k t n off a g x g2 q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldst sz 0 t n 2 off) ==> r n = a ==> ~(n = 31) ==> pow2 sz = k ==> WADD a off = g ==> a + k <= WORD ==> permits W a k ==> aget 1 r t = x ==> store k h a x = g2 ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r n g) z c q g2 nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = a" { assumption }
  have o2 "pow2 sz = k" { assumption }
  have o3 "WADD a off = g" { assumption }
  have o6 "aget 1 r t = x" { assumption }
  have o7 "store k h a x = g2" { assumption }
  have away "(n = 31) = F" { simp }
  have good "aok W r n a k = T" { apply fine >> assumption }
  apply enter "Ext (Ldst sz 0 t n 2 off)" { assumption }
  simp [go_def, ago_def, amem_def, aaddr_def, awb_def, good, reflexive, select_yes, o0, o2, o3, o6, o7, pc]; assumption
qed

theorem step_load_before: !sz kd k t n off b a v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldst sz kd t n 1 off) ==> r n = b ==> ~(n = 31) ==> pow2 sz = k ==> WADD b off = a ==> a + k <= WORD ==> permits R a k ==> ~(kd = 0) ==> ~(t = 31) ==> aldv kd k (load k h a) = v ==> v < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE (UPDATE r n a) t v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o2 "pow2 sz = k" { assumption }
  have o3 "WADD b off = a" { assumption }
  have o8 "aldv kd k (load k h a) = v" { assumption }
  have away "(n = 31) = F" { simp }
  have good "aok R r n a k = T" { apply fine >> assumption }
  have some "(kd = 0) = F" { simp }
  have far "(t = 31) = F" { simp }
  have cut "MOD v WORD = v" { apply within_word; assumption }
  have limit "alim 1 = WORD" { simp [alim_def] }
  apply enter "Ext (Ldst sz kd t n 1 off)" { assumption }
  simp [go_def, ago_def, amem_def, aaddr_def, awb_def, good, reflexive, select_yes, some, far, select_no, aput_def, cut, limit, o0, o2, o3, o8, pc]; assumption
qed

theorem step_store_before: !sz k t n off b a x g2 q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldst sz 0 t n 1 off) ==> r n = b ==> ~(n = 31) ==> pow2 sz = k ==> WADD b off = a ==> a + k <= WORD ==> permits W a k ==> aget 1 r t = x ==> store k h a x = g2 ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r n a) z c q g2 nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o2 "pow2 sz = k" { assumption }
  have o3 "WADD b off = a" { assumption }
  have o6 "aget 1 r t = x" { assumption }
  have o7 "store k h a x = g2" { assumption }
  have away "(n = 31) = F" { simp }
  have good "aok W r n a k = T" { apply fine >> assumption }
  apply enter "Ext (Ldst sz 0 t n 1 off)" { assumption }
  simp [go_def, ago_def, amem_def, aaddr_def, awb_def, good, reflexive, select_yes, o0, o2, o3, o6, o7, pc]; assumption
qed

theorem store_wide: !h a v. store 8 h a v = store 4 (store 4 h a v) (a + 4) (DIV v 4294967296)
proof
  intro
  have step "!k j. k = SUC j ==> !h a v. store k h a v = store j (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { intro; rewrite [h1, store_def] }
  have s8 "!h a v. store 8 h a v = store 7 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; arith }
  have s7 "!h a v. store 7 h a v = store 6 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; arith }
  have s6 "!h a v. store 6 h a v = store 5 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; arith }
  have s5 "!h a v. store 5 h a v = store 4 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; arith }
  have s4 "!h a v. store 4 h a v = store 3 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; arith }
  have s3 "!h a v. store 3 h a v = store 2 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; arith }
  have s2 "!h a v. store 2 h a v = store 1 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; arith }
  have s1 "!h a v. store 1 h a v = store 0 (UPDATE h a (MOD v 256)) (a + 1) (DIV v 256)" { apply step; arith }
  have s0 "!h a v. store 0 h a v = h" { intro; rewrite [store_def] }
  have down "DIV (DIV (DIV (DIV v 256) 256) 256) 256 = DIV v 4294967296" { arith }
  have far "a + 1 + 1 + 1 + 1 = a + 4" { arith }
  rewrite [s8, s7, s6, s5, s4, s3, s2, s1, s0, down, far]
qed

theorem load_wide: !(h:num -> num) a. load 8 h a = load 4 h a + 4294967296 * load 4 h (a + 4)
proof
  intro
  have step "!k j. k = SUC j ==> !(h:num -> num) a. load k h a = h a + 256 * load j h (a + 1)" { intro; rewrite [h1, load_def] }
  have s8 "!(h:num -> num) a. load 8 h a = h a + 256 * load 7 h (a + 1)" { apply step; arith }
  have s7 "!(h:num -> num) a. load 7 h a = h a + 256 * load 6 h (a + 1)" { apply step; arith }
  have s6 "!(h:num -> num) a. load 6 h a = h a + 256 * load 5 h (a + 1)" { apply step; arith }
  have s5 "!(h:num -> num) a. load 5 h a = h a + 256 * load 4 h (a + 1)" { apply step; arith }
  have s4 "!(h:num -> num) a. load 4 h a = h a + 256 * load 3 h (a + 1)" { apply step; arith }
  have s3 "!(h:num -> num) a. load 3 h a = h a + 256 * load 2 h (a + 1)" { apply step; arith }
  have s2 "!(h:num -> num) a. load 2 h a = h a + 256 * load 1 h (a + 1)" { apply step; arith }
  have s1 "!(h:num -> num) a. load 1 h a = h a + 256 * load 0 h (a + 1)" { apply step; arith }
  have s0 "!(h:num -> num) a. load 0 h a = 0" { intro; rewrite [load_def] }
  have far "a + 1 + 1 + 1 + 1 = a + 4" { arith }
  rewrite [s8, s7, s6, s5, s4, s3, s2, s1, s0, far]; arith
qed

theorem store_halves: !h a v x y b g. MOD v 4294967296 = x ==> DIV v 4294967296 = y ==> a + 4 = b ==> store 4 (store 4 h a x) b y = g ==> store 8 h a v = g
proof
  intro
  have o1 "MOD v 4294967296 = x" { assumption }
  have o2 "DIV v 4294967296 = y" { assumption }
  have o3 "a + 4 = b" { assumption }
  have low "store 4 h a v = store 4 h a x" { apply store_low_4; arith }
  rewrite [store_wide, o2, o3, low]; assumption
qed

theorem step_pair_store: !opc k t u n am off b a s x y g q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldp opc 0 t u n am off) ==> r n = b ==> ~(n = 31) ==> (if opc = 2 then 8 else 4) = k ==> (if am = 2 then b else WADD b off) = a ==> (if am = 0 then r else UPDATE r n (WADD b off)) = s ==>
  a + 2 * k <= WORD ==> permits W a (2 * k) ==> aget 1 r t = x ==> aget 1 r u = y ==> store k (store k h a x) (a + k) y = g ==> WADD p 4 = q ==>
  returns f R W (Mach s z c q g nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o1 "(if opc = 2 then 8 else 4) = k" { assumption }
  have o2 "(if am = 2 then b else WADD b off) = a" { assumption }
  have o3 "(if am = 0 then r else UPDATE r n (WADD b off)) = s" { assumption }
  have o4 "aget 1 r t = x" { assumption }
  have o5 "aget 1 r u = y" { assumption }
  have o6 "store k (store k h a x) (a + k) y = g" { assumption }
  have good "aok W r n a (2 * k) = T" { apply fine >> assumption }
  have none "(0 = 0) = T" { simp }
  apply enter "Ext (Ldp opc 0 t u n am off)" { assumption }
  rewrite [go_def, ago_def, apair_def, aaddr_def, awb_def, o0, o1, o2, o3, good, none, select_yes, o4, o5, o6, pc]
  assumption
qed

theorem step_pair_load: !opc k t u n am off b a s v w q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldp opc 1 t u n am off) ==> r n = b ==> ~(n = 31) ==> (if opc = 2 then 8 else 4) = k ==> (if am = 2 then b else WADD b off) = a ==> (if am = 0 then r else UPDATE r n (WADD b off)) = s ==>
  a + 2 * k <= WORD ==> permits R a (2 * k) ==> ~(t = 31) ==> ~(u = 31) ==> aldv (if opc = 1 then 2 else 1) k (load k h a) = v ==> v < WORD ==> aldv (if opc = 1 then 2 else 1) k (load k h (a + k)) = w ==> w < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE (UPDATE s t v) u w) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o1 "(if opc = 2 then 8 else 4) = k" { assumption }
  have o2 "(if am = 2 then b else WADD b off) = a" { assumption }
  have o3 "(if am = 0 then r else UPDATE r n (WADD b off)) = s" { assumption }
  have o4 "aldv (if opc = 1 then 2 else 1) k (load k h a) = v" { assumption }
  have o5 "aldv (if opc = 1 then 2 else 1) k (load k h (a + k)) = w" { assumption }
  have good "aok R r n a (2 * k) = T" { apply fine >> assumption }
  have one "(1 = 0) = F" { simp }
  have far "(t = 31) = F" { simp }
  have away "(u = 31) = F" { simp }
  have first "MOD v WORD = v" { apply within_word; assumption }
  have second "MOD w WORD = w" { apply within_word; assumption }
  have limit "alim 1 = WORD" { simp [alim_def] }
  apply enter "Ext (Ldp opc 1 t u n am off)" { assumption }
  rewrite [go_def, ago_def, apair_def, aaddr_def, awb_def, o0, o1, o2, o3, good, one, select_yes, select_no, o4, o5, aput_def, far, away, limit, first, second, pc]
  assumption
qed

theorem step_pair_store_near: !opc k t u n off b a x y g q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldp opc 0 t u n 0 off) ==> r n = b ==> ~(n = 31) ==> (if opc = 2 then 8 else 4) = k ==> WADD b off = a ==>
  a + 2 * k <= WORD ==> permits W a (2 * k) ==> aget 1 r t = x ==> aget 1 r u = y ==> store k (store k h a x) (a + k) y = g ==> WADD p 4 = q ==>
  returns f R W (Mach (r) z c q g nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have moved "WADD b off = a" { assumption }
  apply step_pair_store "opc" "k" "t" "u" "n" "0" "off" "b" "a" "r" "x" "y" "g" "q" >> { assumption | { rewrite [moved] >> { assumption | simp } } | simp }
qed

theorem step_pair_store_moved: !opc k t u n am off b a g1 x y g q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldp opc 0 t u n am off) ==> r n = b ==> ~(n = 31) ==> (if opc = 2 then 8 else 4) = k ==> ~(am = 0) ==> WADD b off = g1 ==> (if am = 2 then b else g1) = a ==>
  a + 2 * k <= WORD ==> permits W a (2 * k) ==> aget 1 r t = x ==> aget 1 r u = y ==> store k (store k h a x) (a + k) y = g ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r n g1) z c q g nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have moved "WADD b off = g1" { assumption }
  apply step_pair_store "opc" "k" "t" "u" "n" "am" "off" "b" "a" "UPDATE r n g1" "x" "y" "g" "q" >> { assumption | { rewrite [moved] >> { assumption | simp } } | simp }
qed

theorem step_pair_load_near: !opc k t u n off b a v w q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldp opc 1 t u n 0 off) ==> r n = b ==> ~(n = 31) ==> (if opc = 2 then 8 else 4) = k ==> WADD b off = a ==>
  a + 2 * k <= WORD ==> permits R a (2 * k) ==> ~(t = 31) ==> ~(u = 31) ==> aldv (if opc = 1 then 2 else 1) k (load k h a) = v ==> v < WORD ==> aldv (if opc = 1 then 2 else 1) k (load k h (a + k)) = w ==> w < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE (UPDATE (r) t v) u w) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have moved "WADD b off = a" { assumption }
  apply step_pair_load "opc" "k" "t" "u" "n" "0" "off" "b" "a" "r" "v" "w" "q" >> { assumption | { rewrite [moved] >> { assumption | simp } } | simp }
qed

theorem step_pair_load_moved: !opc k t u n am off b a g1 v w q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldp opc 1 t u n am off) ==> r n = b ==> ~(n = 31) ==> (if opc = 2 then 8 else 4) = k ==> ~(am = 0) ==> WADD b off = g1 ==> (if am = 2 then b else g1) = a ==>
  a + 2 * k <= WORD ==> permits R a (2 * k) ==> ~(t = 31) ==> ~(u = 31) ==> aldv (if opc = 1 then 2 else 1) k (load k h a) = v ==> v < WORD ==> aldv (if opc = 1 then 2 else 1) k (load k h (a + k)) = w ==> w < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE (UPDATE (UPDATE r n g1) t v) u w) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have moved "WADD b off = g1" { assumption }
  apply step_pair_load "opc" "k" "t" "u" "n" "am" "off" "b" "a" "UPDATE r n g1" "v" "w" "q" >> { assumption | { rewrite [moved] >> { assumption | simp } } | simp }
qed

theorem push_half: !t i b n v u q f R W H (g:num -> num) (m:num -> num) (r:num -> num) z c p nf vf P.
  f p = Ext (Ldst 2 0 t 31 0 i) ==> r 31 = b ==> aget 1 r t = v ==> MOD v 4294967296 = u ==> MOD b 16 = 0 ==> b + n < WORD ==>
  i + 4 <= n ==> usable H R W b n ==> WADD p 4 = q ==>
  (!k. load 4 k (b + i) = u ==> (!x. x < b + i \/ b + i + 4 <= x ==> k x = g x) ==> (!x. g x < 256 ==> k x < 256) ==>
    returns f R W (Mach r z c q (veil H k m) nf vf) P) ==>
  returns f R W (Mach r z c p (veil H g m) nf vf) P
proof
  intro; unfold_at h8 [usable_def]
  have at "r 31 = b" { assumption }
  have value "aget 1 r t = v" { assumption }
  have cut "MOD v 4294967296 = u" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have aligned "MOD b 16 = 0" { assumption }
  have edge "b + i + 4 <= WORD" { arith }
  have spot "WADD b i = b + i" { apply wadd_small; arith }
  have open "!j. j < 4 ==> W (b + i + j)" { intro; have each "H (b + i + j) /\ R (b + i + j) /\ W (b + i + j)" { apply h8 >> arith }; cases each; assumption }
  have all "aok W r 31 (b + i) 4 = T" { rewrite [aok_def, at]; simp }
  have four "pow2 2 = 4" { simp [pow2_num, pow2_def] }
  apply enter "Ext (Ldst 2 0 t 31 0 i)" { assumption }
  have same "store 4 (veil H g m) (b + i) v = veil H (store 4 g (b + i) v) m"
  { apply veil_push; intro; have each "H x /\ R x /\ W x" { apply h8 >> arith }; cases each; assumption }
  have low "store 4 g (b + i) v = store 4 g (b + i) u" { apply store_low_4; arith }
  rewrite [go_def, ago_def, amem_def, aaddr_def, awb_def, reflexive, select_yes, select_no, four, at, spot, all, value, pc, same]
  apply h10
  { rewrite [low]; apply packed_roundtrip; rewrite [read_limits]; arith }
  { intro; apply store_outside; assumption }
  { intro; apply store_tame; assumption }
qed

theorem pull_half: !kd t i b n u v q f R W H (g:num -> num) (m:num -> num) (r:num -> num) z c p nf vf P.
  f p = Ext (Ldst 2 kd t 31 0 i) ==> r 31 = b ==> load 4 g (b + i) = u ==> ~(kd = 0) ==> ~(t = 31) ==> aldv kd 4 u = v ==> v < WORD ==> MOD b 16 = 0 ==> b + n < WORD ==>
  i + 4 <= n ==> usable H R W b n ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE r t v) z c q (veil H g m) nf vf) P ==>
  returns f R W (Mach r z c p (veil H g m) nf vf) P
proof
  intro; unfold_at h11 [usable_def]
  have at "r 31 = b" { assumption }
  have value "load 4 g (b + i) = u" { assumption }
  have made "aldv kd 4 u = v" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have edge "b + i + 4 <= WORD" { arith }
  have spot "WADD b i = b + i" { apply wadd_small; arith }
  have open "!j. j < 4 ==> R (b + i + j)" { intro; have each "H (b + i + j) /\ R (b + i + j) /\ W (b + i + j)" { apply h11 >> arith }; cases each; assumption }
  have all "aok R r 31 (b + i) 4 = T" { rewrite [aok_def, at]; simp }
  have four "pow2 2 = 4" { simp [pow2_num, pow2_def] }
  have some "(kd = 0) = F" { simp }
  have far "(t = 31) = F" { simp }
  have cut "MOD v WORD = v" { apply within_word; assumption }
  have limit "alim 1 = WORD" { simp [alim_def] }
  apply enter "Ext (Ldst 2 kd t 31 0 i)" { assumption }
  have same "load 4 (veil H g m) (b + i) = load 4 g (b + i)"
  { apply veil_cell; intro; have each "H x /\ R x /\ W x" { apply h11 >> arith }; cases each; assumption }
  simp [go_def, ago_def, amem_def, aaddr_def, awb_def, reflexive, select_yes, four, at, spot, all, some, far, select_no, aput_def, cut, limit, same, value, made, pc]; assumption
qed

theorem slot_stays: !n w (g:num -> num) (k:num -> num) a c.
  (!x. x < a \/ a + w <= x ==> k x = g x) ==> c + n <= a \/ a + w <= c ==> load n k c = load n g c
proof
  intro; apply load_match; intro; apply h1; cases h2 { left; arith } { right; arith }
qed

theorem still_slot: !w (g:num -> num) (k:num -> num) (m:num -> num) H s a.
  (!x. x < a \/ a + w <= x ==> k x = g x) ==> (!x. g x < 256 ==> k x < 256) ==>
  a + w <= s ==> still H s g m ==> still H s k m
proof
  intro; unfold_at h4 [still_def, tame_def]; unfold [still_def, tame_def]
  split
  { intro
    have a "k x = g x" { apply h1; right; arith }
    have b "g x = m x" { apply h4; arith }
    arith }
  { intro; apply h2; apply h5; assumption }
qed

theorem step_load_far: !sz kd k t n m o s u y b a v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldsr sz kd t n m o s) ==> r n = b ==> ~(n = 31) ==> pow2 sz = k ==> aget 1 r m = u ==> MOD (aext o u * pow2 (s * sz)) (alim 1) = y ==> WADD b y = a ==> a + k <= WORD ==> permits R a k ==> ~(kd = 0) ==> ~(t = 31) ==> aldv kd k (load k h a) = v ==> v < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE (r) t v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o2 "pow2 sz = k" { assumption }
  have o3 "aget 1 r m = u" { assumption }
  have turn "WORD = alim 1" { simp [alim_def] }
  have o4 "MOD (aext o u * pow2 (s * sz)) WORD = y" { rewrite [turn]; assumption }
  have o5 "WADD b y = a" { assumption }
  have o10 "aldv kd k (load k h a) = v" { assumption }
  have away "(n = 31) = F" { simp }
  have good "aok R r n a k = T" { apply fine >> assumption }
  have some "(kd = 0) = F" { simp }
  have far "(t = 31) = F" { simp }
  have cut "MOD v WORD = v" { apply within_word; assumption }
  have limit "alim 1 = WORD" { simp [alim_def] }
  apply enter "Ext (Ldsr sz kd t n m o s)" { assumption }
  simp [go_def, ago_def, amem_def, aaddr_def, awb_def, good, reflexive, select_yes, some, far, select_no, aput_def, cut, limit, o0, o2, o3, o4, o5, o10, pc]; assumption
qed

theorem step_load_eight: !sz kd k t n m u b a v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ldrq t n m ==> r n = b ==> ~(n = 31) ==> pow2 sz = k ==> r m = u ==> k = 8 ==> kd = 1 ==> b + 8 * u = a ==> a + k < WORD ==> permits R a k ==> ~(kd = 0) ==> ~(t = 31) ==> aldv kd k (load k h a) = v ==> v < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE (r) t v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o1 "r m = u" { assumption }
  have eight "k = 8" { assumption }
  have one "kd = 1" { assumption }
  have sum "b + 8 * u = a" { assumption }
  have own "aldv kd k (load k h a) = v" { assumption }
  note plain take_plain "kd" "k" "load k h a"
  have same "aldv kd k (load k h a) = load k h a" { apply plain; assumption }
  have it "load 8 h a = v" { have whole "load k h a = v" { unfold_at own [same]; assumption }; unfold_at whole [eight]; assumption }
  have room "a + 8 < WORD" { have room "a + k < WORD" { assumption }; unfold_at room [eight]; assumption }
  have all "!j. j < 8 ==> R (a + j)" { have all "permits R a k" { assumption }; unfold_at all [permits_def, eight]; assumption }
  have good "(a + 8 < WORD /\ (!j. j < 8 ==> R (a + j))) = T" { simp }
  apply enter "Ldrq t n m" { assumption }
  rewrite [go_def, o0, o1, sum, good, select_yes, it, pc]; assumption
qed

theorem step_store_eight: !sz k t n m u b a x g2 q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Strq t n m ==> r n = b ==> ~(n = 31) ==> pow2 sz = k ==> r m = u ==> k = 8 ==> b + 8 * u = a ==> a + k < WORD ==> permits W a k ==> r t = x ==> store k h a x = g2 ==> WADD p 4 = q ==>
  returns f R W (Mach (r) z c q g2 nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o1 "r m = u" { assumption }
  have o2 "r t = x" { assumption }
  have eight "k = 8" { assumption }
  have sum "b + 8 * u = a" { assumption }
  have it "store 8 h a x = g2" { have it "store k h a x = g2" { assumption }; unfold_at it [eight]; assumption }
  have room "a + 8 < WORD" { have room "a + k < WORD" { assumption }; unfold_at room [eight]; assumption }
  have all "!j. j < 8 ==> W (a + j)" { have all "permits W a k" { assumption }; unfold_at all [permits_def, eight]; assumption }
  have good "(a + 8 < WORD /\ (!j. j < 8 ==> W (a + j))) = T" { simp }
  apply enter "Strq t n m" { assumption }
  rewrite [go_def, o0, o1, o2, sum, good, select_yes, it, pc]; assumption
qed

theorem step_load_single: !sz kd k t n m u b a v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ldrb t n m ==> r n = b ==> ~(n = 31) ==> pow2 sz = k ==> r m = u ==> k = 1 ==> kd = 1 ==> b + u = a ==> a + k < WORD ==> permits R a k ==> ~(kd = 0) ==> ~(t = 31) ==> aldv kd k (load k h a) = v ==> v < WORD ==> WADD p 4 = q ==>
  returns f R W (Mach (UPDATE (r) t v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o1 "r m = u" { assumption }
  have eight "k = 1" { assumption }
  have sum "b + u = a" { assumption }
  have own "aldv kd k (load k h a) = v" { assumption }
  note plain take_plain "kd" "k" "load k h a"
  have same "aldv kd k (load k h a) = load k h a" { apply plain; assumption }
  have it "h a = v" { have whole "load k h a = v" { unfold_at own [same]; assumption }; unfold_at whole [eight, load_byte]; assumption }
  have room "a + 1 < WORD" { have room "a + k < WORD" { assumption }; unfold_at room [eight]; assumption }
  have place "WADD b u = a" { have flat "WADD b u = b + u" { apply wadd_small; rewrite [sum]; arith }; rewrite [flat]; assumption }
  have good "R a = T" { have all "!j. j < k ==> R (a + j)" { have all "permits R a k" { assumption }; unfold_at all [permits_def]; assumption }; have first "R (a + 0)" { apply all; arith }; unfold_at first [add_zero]; simp }
  apply enter "Ldrb t n m" { assumption }
  rewrite [go_def, o0, o1, place, good, select_yes, it, pc]; assumption
qed

theorem step_store_single: !sz k t n m u b a x g2 q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Strb t n m ==> r n = b ==> ~(n = 31) ==> pow2 sz = k ==> r m = u ==> k = 1 ==> b + u = a ==> a + k < WORD ==> permits W a k ==> r t = x ==> store k h a x = g2 ==> WADD p 4 = q ==>
  returns f R W (Mach (r) z c q g2 nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o1 "r m = u" { assumption }
  have o2 "r t = x" { assumption }
  have eight "k = 1" { assumption }
  have sum "b + u = a" { assumption }
  have it "UPDATE h a (MOD x 256) = g2" { have it "store k h a x = g2" { assumption }; note one store_one "h" "a" "x" "MOD x 256"; have made "store 1 h a x = put h a (MOD x 256)" { apply one; rewrite [reflexive] }; unfold_at it [eight, made, put_def]; assumption }
  have room "a + 1 < WORD" { have room "a + k < WORD" { assumption }; unfold_at room [eight]; assumption }
  have place "WADD b u = a" { have flat "WADD b u = b + u" { apply wadd_small; rewrite [sum]; arith }; rewrite [flat]; assumption }
  have good "W a = T" { have all "!j. j < k ==> W (a + j)" { have all "permits W a k" { assumption }; unfold_at all [permits_def]; assumption }; have first "W (a + 0)" { apply all; arith }; unfold_at first [add_zero]; simp }
  apply enter "Strb t n m" { assumption }
  rewrite [go_def, o0, o1, o2, place, good, select_yes, it, pc]; assumption
qed

theorem step_store_far: !sz k t n m o s u y b a x g2 q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (Ldsr sz 0 t n m o s) ==> r n = b ==> ~(n = 31) ==> pow2 sz = k ==> aget 1 r m = u ==> MOD (aext o u * pow2 (s * sz)) (alim 1) = y ==> WADD b y = a ==> a + k <= WORD ==> permits W a k ==> aget 1 r t = x ==> store k h a x = g2 ==> WADD p 4 = q ==>
  returns f R W (Mach (r) z c q g2 nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have o0 "r n = b" { assumption }
  have o2 "pow2 sz = k" { assumption }
  have o3 "aget 1 r m = u" { assumption }
  have turn "WORD = alim 1" { simp [alim_def] }
  have o4 "MOD (aext o u * pow2 (s * sz)) WORD = y" { rewrite [turn]; assumption }
  have o5 "WADD b y = a" { assumption }
  have o8 "aget 1 r t = x" { assumption }
  have o9 "store k h a x = g2" { assumption }
  have away "(n = 31) = F" { simp }
  have good "aok W r n a k = T" { apply fine >> assumption }
  apply enter "Ext (Ldsr sz 0 t n m o s)" { assumption }
  simp [go_def, ago_def, amem_def, aaddr_def, awb_def, good, reflexive, select_yes, o0, o2, o3, o4, o5, o8, o9, pc]; assumption
qed

theorem residue_shift: !a k. MOD (a + 18446744073709551616 * k) 18446744073709551616 = MOD a 18446744073709551616
proof
  intro
  note both arith_div_mod "a" "18446744073709551616"
  apply arith_mod "a + 18446744073709551616 * k" "18446744073709551616" "DIV a 18446744073709551616 + k" "MOD a 18446744073709551616" >> arith
qed

theorem residue_sum: !a b. MOD (MOD a 18446744073709551616 + MOD b 18446744073709551616) 18446744073709551616 = MOD (a + b) 18446744073709551616
proof intro; arith qed

theorem residue_low: !x a. MOD x 18446744073709551616 = MOD a 18446744073709551616 ==>
  MOD (MOD x 18446744073709551616) 18446744073709551616 = MOD a 18446744073709551616
proof intro; have twice "MOD (MOD x 18446744073709551616) 18446744073709551616 = MOD x 18446744073709551616" { apply mod_again; arith }; arith qed

theorem residue_add: !a b k x y c.
  MOD x 18446744073709551616 = MOD a 18446744073709551616 ==> MOD y 18446744073709551616 = MOD b 18446744073709551616 ==>
  a + b = c + 18446744073709551616 * k ==> MOD (x + y) 18446744073709551616 = MOD c 18446744073709551616
proof intro; note both residue_sum "x" "y"; unfold_at both [h1, h2, residue_sum, h3, residue_shift]; arith qed

theorem residue_minus: !a b k x y c.
  MOD x 18446744073709551616 = MOD a 18446744073709551616 ==> MOD y 18446744073709551616 = MOD b 18446744073709551616 ==>
  a + 18446744073709551616 * k = c + b ==> y <= 18446744073709551615 ==>
  MOD (WSUB x y) 18446744073709551616 = MOD c 18446744073709551616
proof
  intro
  note both residue_sum "c" "y"
  unfold_at both [h2, residue_sum]
  note shift residue_shift "a" "k"
  unfold_at shift [h3]
  have eq "MOD x 18446744073709551616 = MOD (c + y) 18446744073709551616" { arith }
  note low residue_sum "x" "DIFF 18446744073709551616 y"
  unfold_at low [eq, residue_sum]
  have cancel "MOD (c + y + DIFF 18446744073709551616 y) 18446744073709551616 = MOD c 18446744073709551616" { arith }
  have sub "WSUB x y = MOD c 18446744073709551616" { rewrite [WSUB_def, WORD_def]; arith }
  rewrite [sub]; apply mod_again; arith
qed

theorem residue_times: !a k x n c.
  MOD x 18446744073709551616 = MOD a 18446744073709551616 ==> a * n = c + 18446744073709551616 * k ==>
  MOD (x * n) 18446744073709551616 = MOD c 18446744073709551616
proof
  intro
  have scale "!p. MOD (MOD p 18446744073709551616 * n) 18446744073709551616 = MOD (p * n) 18446744073709551616" { intro; apply scale_residue; arith }
  note scaled scale "x"
  unfold_at scaled [h1, scale, h2, residue_shift]
  arith
qed

theorem residue_equal: !c x y.
  MOD x 18446744073709551616 = MOD c 18446744073709551616 ==> MOD y 18446744073709551616 = MOD c 18446744073709551616 ==>
  x <= 18446744073709551615 ==> y <= 18446744073709551615 ==> x = y
proof
  intro
  have left "MOD x 18446744073709551616 = x" { apply arith_mod "x" "18446744073709551616" "0" "x" >> arith }
  have right "MOD y 18446744073709551616 = y" { apply arith_mod "y" "18446744073709551616" "0" "y" >> arith }
  arith
qed

theorem residue_split: !p q x n c.
  p + q = n ==> MOD (x * p + x * q) 18446744073709551616 = MOD c 18446744073709551616 ==>
  MOD (x * n) 18446744073709551616 = MOD c 18446744073709551616
proof
  intro
  have distributed "x * n = x * p + x * q" { note sum arith_mult_add "x" "p" "q"; unfold_at sum [h1]; assumption }
  rewrite [distributed]; assumption
qed

theorem residue_copy: !x y. x = y ==> MOD x 18446744073709551616 = MOD y 18446744073709551616
proof intro; rewrite [h1] qed

theorem residue_diff: !a b k x y c.
  MOD x 18446744073709551616 = MOD a 18446744073709551616 ==> MOD y 18446744073709551616 = MOD b 18446744073709551616 ==>
  a + 18446744073709551616 * k = c + b ==> y <= x ==> x <= 18446744073709551615 ==>
  MOD (DIFF x y) 18446744073709551616 = MOD c 18446744073709551616
proof
  intro
  have exact "WSUB x y = DIFF x y" { apply checked_sub { assumption } { rewrite [WORD_def]; arith } }
  have low "MOD (WSUB x y) 18446744073709551616 = MOD c 18446744073709551616"
  { apply residue_minus "a" "b" "k" { assumption } { assumption } { assumption } { arith } }
  unfold_at low [exact]; assumption
qed

theorem residue_factor: !n x y c.
  MOD y 18446744073709551616 = MOD n 18446744073709551616 ==> MOD (x * n) 18446744073709551616 = MOD c 18446744073709551616 ==>
  MOD (x * y) 18446744073709551616 = MOD c 18446744073709551616
proof
  intro
  have scale "!p. MOD (MOD p 18446744073709551616 * x) 18446744073709551616 = MOD (x * p) 18446744073709551616"
  { intro; note swap arith_mult_comm "x" "p"; rewrite [swap]; apply scale_residue; arith }
  note scaled scale "y"
  unfold_at scaled [h1, scale]
  arith
qed

theorem residue_factor_left: !n x y c.
  MOD y 18446744073709551616 = MOD n 18446744073709551616 ==> MOD (x * n) 18446744073709551616 = MOD c 18446744073709551616 ==>
  MOD (y * x) 18446744073709551616 = MOD c 18446744073709551616
proof intro; note turn arith_mult_comm "y" "x"; rewrite [turn]; apply residue_factor "n" >> assumption qed
