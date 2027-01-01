theorem count_limited: !x. wbits x <= 8
proof intro; unfold [wbits_def]; arith qed

theorem count_low_half: !v j.
  MOD (lane_at 1 v j 0) 256 = lane_at 0 v (2 * j) 0
proof
  intro
  have two "pow2 1 = 2" { simp [pow2_num] }
  have at "lane_at 1 v j 0 = vlane 2 v j" { unfold [lane_at_def]; rewrite [two] }
  have digit "vbyte v (2 * j + 0) = MOD (DIV (vlane 2 v j) (octet_limit 0)) 256" { apply lane_byte; arith }
  have off "2 * j + 0 = 2 * j" { arith }
  have one "!x. DIV x 1 = x" { intro; arith }
  have raw "vbyte v (2 * j) = MOD (vlane 2 v j) 256" { unfold_at digit [off, octet_limit_def, one]; assumption }
  rewrite [look_byte, raw, at]
qed

theorem count_neg_half: !m j. j < 8 ==>
  MOD (lane_at 1 (lane_sub 0 (lane_spread 0 0 0 0) (lane_cnt 0 m 0 0) 0) j 0) 256 =
  MOD (DIFF 256 (wbits (lane_at 0 m (2 * j) 0))) 256
proof
  intro
  have neg "lane_at 0 (lane_sub 0 (lane_spread 0 0 0 0) (lane_cnt 0 m 0 0) 0) (2 * j) 0 = MOD (lane_at 0 (lane_spread 0 0 0 0) (2 * j) 0 + DIFF 256 (lane_at 0 (lane_cnt 0 m 0 0) (2 * j) 0)) 256"
  { apply at_sub "0" "1" "256" >> { simp [pow2_num] | arith } }
  have cnt "lane_at 0 (lane_cnt 0 m 0 0) (2 * j) 0 = wbits (lane_at 0 m (2 * j) 0)" { apply at_cnt; arith }
  have add "!x. 0 + x = x" { intro; arith }
  rewrite [count_low_half, neg]; rewrite [cnt, spread_none, lane_none, add]
qed

theorem count_shift: !x y n. x < 4294967296 ==> y < 65536 ==> n <= 8 ==> MOD y 256 = MOD (DIFF 256 n) 256 ==>
  MOD (wushl 32 x (MOD (y * 4) 4294967296)) 4294967296 = DIV x (pow2 (4 * n))
proof
  intro
  have small "MOD (y * 4) 4294967296 = y * 4" { arith }
  rewrite [small]
  cases "n = 0"
  { have zero "n = 0" { assumption }
    have low "MOD (y * 4) 256 = 0" { apply arith_mod "y * 4" "256" "(DIV y 256) * 4" "0" >> { diffs; arith } }
    have one "x * 1 = x" { arith }
    have same "DIV x 1 = x" { arith }
    have fits "MOD x 4294967296 = x" { arith }
    simp [wushl_def, low, zero, pow2_num, one, same, fits] }
  { have low "MOD (y * 4) 256 = DIFF 256 (4 * n)" { apply arith_mod "y * 4" "256" "(DIV y 256) * 4 + 3" >> { diffs; arith } }
    have no "~(DIFF 256 (4 * n) < 32)" { diffs; arith }
    have right "DIFF 256 (DIFF 256 (4 * n)) = 4 * n" { diffs; arith }
    cases "n = 8"
    { have eight "n = 8" { assumption }
      have none "DIV x 4294967296 = 0" { arith }
      simp [wushl_def, low, no, right, eight, pow2_num, none] }
    { have yes "4 * n < 32" { arith }
      have small "DIV x (pow2 (4 * n)) <= x" { apply div_le; apply pow2_pos }
      have fits "MOD (DIV x (pow2 (4 * n))) 4294967296 = DIV x (pow2 (4 * n))" { arith }
      simp [wushl_def, low, no, right, yes, fits] } }
qed

theorem shift_count_word: !m a b i j. i < 4 ==> j < 8 ==>
  lane_at 2 b i 0 = lane_at 1 (lane_sub 0 (lane_spread 0 0 0 0) (lane_cnt 0 m 0 0) 0) j 0 ==>
  lane_at 2 (lane_ushl 2 a (lane_left 2 2 b 0 0) 0) i 0 =
  DIV (lane_at 2 a i 0) (pow2 (4 * wbits (lane_at 0 m (2 * j) 0)))
proof
  intro
  have first "lane_at 2 (lane_ushl 2 a (lane_left 2 2 b 0 0) 0) i 0 = MOD (wushl (8 * 4) (lane_at 2 a i 0) (lane_at 2 (lane_left 2 2 b 0 0) i 0)) 4294967296"
  { apply at_ushl "2" "4" "4294967296" >> { simp [pow2_num] | arith } }
  have second "lane_at 2 (lane_left 2 2 b 0 0) i 0 = MOD (lane_at 2 b i 0 * 4) 4294967296"
  { apply at_left "2" "4" "4294967296" "2" "4" >> { simp [pow2_num] | arith } }
  have size "8 * 4 = 32" { arith }
  rewrite [first, second, size, h3]
  apply count_shift { apply lane_limit; simp [pow2_num] } { apply lane_limit; simp [pow2_num] } { apply count_limited } { apply count_neg_half; assumption }
qed

theorem shift_count_low: !m a i. i < 4 ==>
  lane_at 2 (lane_ushl 2 a (lane_left 2 2 (lane_ziplow 1
    (lane_sub 0 (lane_spread 0 0 0 0) (lane_cnt 0 m 0 0) 0) (lane_spread 1 0 0 0) 0) 0 0) 0) i 0 =
  DIV (lane_at 2 a i 0) (pow2 (4 * wbits (lane_at 0 m (2 * i) 0)))
proof
  intro
  apply shift_count_word { assumption } { arith }
  { apply ziplow_any "1" "1" "2" "2" "4" "65536" >> { simp [pow2_num] | arith } }
qed

theorem shift_count_high: !m a i. i < 4 ==>
  lane_at 2 (lane_ushl 2 a (lane_left 2 2 (lane_ziphigh 1
    (lane_sub 0 (lane_spread 0 0 0 0) (lane_cnt 0 m 0 0) 0) (lane_spread 1 0 0 0) 0) 0 0) 0) i 0 =
  DIV (lane_at 2 a i 0) (pow2 (4 * wbits (lane_at 0 m (8 + 2 * i) 0)))
proof
  intro; have offset "8 + 2 * i = 2 * (DIV 8 2 + i)" { arith }
  rewrite [offset]
  apply shift_count_word { assumption } { arith }
  { have high "!v. lane_at 2 (lane_ziphigh 1 v (lane_spread 1 0 0 0) 0) i 0 = lane_at 1 v (DIV 8 2 + i) 0"
    { intro; apply ziphigh_any "1" "1" "2" "2" "4" "65536" >> { simp [pow2_num] | arith } }
    have half "DIV 8 2 = 4" { arith }
    rewrite [high, half] }
qed

theorem count_nibble: !x. x < 16 ==> wbits x <= 4
proof intro; unfold [wbits_def]; arith qed

theorem count_flags: !a b c d. a <= 1 ==> b <= 1 ==> c <= 1 ==> d <= 1 ==>
  wbits (a + 2 * b + 4 * c + 8 * d) = a + b + c + d
proof
  intro
  have low "MOD (a + 2 * b + 4 * c + 8 * d) 2 = a" { apply arith_mod "a + 2 * b + 4 * c + 8 * d" "2" "b + 2 * c + 4 * d" >> arith }
  have p "DIV (a + 2 * b + 4 * c + 8 * d) 2 = b + 2 * c + 4 * d" { apply arith_div "a + 2 * b + 4 * c + 8 * d" "2" "b + 2 * c + 4 * d" "a" >> arith }
  have q "DIV (a + 2 * b + 4 * c + 8 * d) 4 = c + 2 * d" { apply arith_div "a + 2 * b + 4 * c + 8 * d" "4" "c + 2 * d" "a + 2 * b" >> arith }
  have r "DIV (a + 2 * b + 4 * c + 8 * d) 8 = d" { apply arith_div "a + 2 * b + 4 * c + 8 * d" "8" "d" "a + 2 * b + 4 * c" >> arith }
  have second "MOD (b + 2 * c + 4 * d) 2 = b" { apply arith_mod "b + 2 * c + 4 * d" "2" "c + 2 * d" >> arith }
  have third "MOD (c + 2 * d) 2 = c" { apply arith_mod "c + 2 * d" "2" "d" >> arith }
  unfold [wbits_def]; rewrite [low, p, q, r, second, third]; arith
qed

theorem count_two_bytes: !m i. i < 8 ==>
  lane_at 0 (lane_pairs 0 (lane_cnt 0 m 0 0) (lane_cnt 0 m 0 0) 0) i 0 =
  wbits (lane_at 0 m (2 * i) 0) + wbits (lane_at 0 m (2 * i + 1) 0)
proof
  intro
  have pair "!v. lane_at 0 (lane_pairs 0 v v 0) i 0 = MOD (lane_at 0 (lane_even 0 v v 0) i 0 + lane_at 0 (lane_odd 0 v v 0) i 0) 256"
  { intro; apply at_pairs "0" "1" "256" >> { simp [pow2_num] | arith } }
  have even "!v. lane_at 0 (lane_even 0 v v 0) i 0 = (if i < 8 then lane_at 0 v (2 * i) 0 else lane_at 0 v (2 * DIFF i 8) 0)"
  { intro; apply at_even "0" "1" "256" "8" >> { simp [pow2_num] | arith } }
  have odd "!v. lane_at 0 (lane_odd 0 v v 0) i 0 = (if i < 8 then lane_at 0 v (2 * i + 1) 0 else lane_at 0 v (2 * DIFF i 8 + 1) 0)"
  { intro; apply at_odd "0" "1" "256" "8" >> { simp [pow2_num] | arith } }
  have first "lane_at 0 (lane_cnt 0 m 0 0) (2 * i) 0 = wbits (lane_at 0 m (2 * i) 0)" { apply at_cnt; arith }
  have next "lane_at 0 (lane_cnt 0 m 0 0) (2 * i + 1) 0 = wbits (lane_at 0 m (2 * i + 1) 0)" { apply at_cnt; arith }
  have small "!x y. MOD (wbits x + wbits y) 256 = wbits x + wbits y" { intro; note low count_limited "x"; note high count_limited "y"; arith }
  rewrite [pair, even, odd, h1, select_yes, first, next, small]
qed

theorem count_sub_bytes: !m i. i < 8 ==> lane_at 0 m (2 * i) 0 < 16 ==> lane_at 0 m (2 * i + 1) 0 < 16 ==>
  lane_at 0 (lane_sub 0 (lane_spread 0 8 0 0)
    (lane_pairs 0 (lane_cnt 0 m 0 0) (lane_cnt 0 m 0 0) 0) 0) i 0 =
  DIFF 8 (wbits (lane_at 0 m (2 * i) 0) + wbits (lane_at 0 m (2 * i + 1) 0))
proof
  intro
  have sub "!v. lane_at 0 (lane_sub 0 (lane_spread 0 8 0 0) v 0) i 0 = MOD (lane_at 0 (lane_spread 0 8 0 0) i 0 + DIFF 256 (lane_at 0 v i 0)) 256"
  { intro; apply at_sub "0" "1" "256" >> { simp [pow2_num] | arith } }
  have spread "lane_at 0 (lane_spread 0 8 0 0) i 0 = MOD 8 256"
  { apply at_spread "0" "1" "256" >> { simp [pow2_num] | arith } }
  have count "lane_at 0 (lane_pairs 0 (lane_cnt 0 m 0 0) (lane_cnt 0 m 0 0) 0) i 0 = wbits (lane_at 0 m (2 * i) 0) + wbits (lane_at 0 m (2 * i + 1) 0)" { apply count_two_bytes; assumption }
  have first "wbits (lane_at 0 m (2 * i) 0) <= 4" { apply count_nibble; assumption }
  have next "wbits (lane_at 0 m (2 * i + 1) 0) <= 4" { apply count_nibble; assumption }
  rewrite [sub, spread, count]; diffs; arith
qed

theorem count_extract: !v i. i < 8 ==> vbyte (lane_at 3 v 0 0) i = lane_at 0 v i 0
proof
  intro
  have digit "vbyte v (8 * 0 + i) = MOD (DIV (vlane 8 v 0) (octet_limit i)) 256" { apply lane_byte; assumption }
  have off "8 * 0 + i = i" { arith }
  have eight "pow2 3 = 8" { simp [pow2_num] }
  have raw "vbyte v i = MOD (DIV (vlane 8 v 0) (octet_limit i)) 256" { unfold_at digit [off, arith_add_0l]; assumption }
  rewrite [look_byte, raw]; unfold [vbyte_def, lane_at_def]; rewrite [eight]
qed

theorem count_group: !m i. i < 8 ==> lane_at 0 m (2 * i) 0 < 16 ==> lane_at 0 m (2 * i + 1) 0 < 16 ==>
  vbyte (lane_at 3 (lane_sub 0 (lane_spread 0 8 0 0)
    (lane_pairs 0 (lane_cnt 0 m 0 0) (lane_cnt 0 m 0 0) 0) 0) 0 0) i =
  DIFF 8 (wbits (lane_at 0 m (2 * i) 0) + wbits (lane_at 0 m (2 * i + 1) 0))
proof
  intro
  have extract "!v. vbyte (lane_at 3 v 0 0) i = lane_at 0 v i 0" { intro; apply count_extract; assumption }
  rewrite [extract]; apply count_sub_bytes >> assumption
qed

define count_mark m = lane_or 0 m (lane_spread 1 4096 0 0) 0;

define count_rows a b m =
  lane_or 0 (lane_look 0 a (count_mark m) 0)
    (lane_look 0 b (lane_sub 0 (count_mark m) (lane_spread 0 16 0 0) 0) 0) 0;

theorem count_or_sixteen: !x. x < 16 ==> BOR x 16 = x + 16
proof intro; apply each_byte "\j. BOR j 16 = j + 16" "x" >> { assumption | simp [BOR_def, bitw_num, or_bit_def] } qed

theorem count_mark_at: !m i. i < 16 ==> lane_at 0 m i 0 < 16 ==>
  vbyte (count_mark m) i = lane_at 0 m i 0 + 16 * MOD i 2
proof
  intro
  have join "vbyte (lane_or 0 m (lane_spread 1 4096 0 0) 0) i = BOR (vbyte m i) (vbyte (lane_spread 1 4096 0 0) i)" { apply look_or; assumption }
  have spread "vbyte (lane_spread 1 4096 0 0) i = MOD (DIV 4096 (octet_limit (MOD i 2))) 256"
  { apply spread_digit "1" "2" >> { simp [pow2_num] | arith } }
  unfold [count_mark_def]; rewrite [join, spread, look_byte]
  cases "MOD i 2 = 0"
  { have even "MOD i 2 = 0" { assumption }
    simp [even, octet_pow, pow2_num, look_none]; arith }
  { have odd "MOD i 2 = 1" { arith }
    have marked "BOR (vbyte m i) 16 = vbyte m i + 16" { apply count_or_sixteen; unfold_at h2 [look_byte]; assumption }
    simp [odd, octet_pow, pow2_num, marked] }
qed

theorem count_lookup: !a b m i. i < 16 ==>
  vbyte (count_rows a b m) i =
  BOR (if vbyte (count_mark m) i < 16 then vbyte a (vbyte (count_mark m) i) else 0)
    (if 16 <= vbyte (count_mark m) i /\ vbyte (count_mark m) i < 16 + 16 then vbyte b (DIFF (vbyte (count_mark m) i) 16) else 0)
proof
  intro
  have join "!u v. vbyte (lane_or 0 u v 0) i = BOR (vbyte u i) (vbyte v i)" { intro; apply look_or; assumption }
  have first "vbyte (lane_look 0 a (count_mark m) 0) i = (if vbyte (count_mark m) i < 16 then vbyte a (vbyte (count_mark m) i) else 0)" { apply look_first; assumption }
  have next "vbyte (lane_look 0 b (lane_sub 0 (count_mark m) (lane_spread 0 16 0 0) 0) 0) i = (if 16 <= vbyte (count_mark m) i /\ vbyte (count_mark m) i < 16 + 16 then vbyte b (DIFF (vbyte (count_mark m) i) 16) else 0)"
  { apply look_piece >> arith }
  unfold [count_rows_def]; rewrite [join, first, next]
qed

theorem count_row_even: !a b m j x. j < 8 ==> lane_at 0 m (2 * j) 0 = x ==> x < 16 ==>
  vbyte (count_rows a b m) (2 * j) = vbyte a x
proof
  intro
  have inside "2 * j < 16" { arith }
  have even "MOD (2 * j) 2 = 0" { apply arith_mod "2 * j" "2" "j" >> arith }
  have mark "vbyte (count_mark m) (2 * j) = x"
  { have raw "vbyte (count_mark m) (2 * j) = lane_at 0 m (2 * j) 0 + 16 * MOD (2 * j) 2" { apply count_mark_at >> arith }
    rewrite [raw, even]; arith }
  have no "~(16 <= x)" { arith }
  simp [count_lookup, inside, mark, h3, no, look_none]
qed

theorem count_row_odd: !a b m j y. j < 8 ==> lane_at 0 m (2 * j + 1) 0 = y ==> y < 16 ==>
  vbyte (count_rows a b m) (2 * j + 1) = vbyte b y
proof
  intro
  have inside "2 * j + 1 < 16" { arith }
  have odd "MOD (2 * j + 1) 2 = 1" { apply arith_mod "2 * j + 1" "2" "j" >> arith }
  have mark "vbyte (count_mark m) (2 * j + 1) = y + 16"
  { have raw "vbyte (count_mark m) (2 * j + 1) = lane_at 0 m (2 * j + 1) 0 + 16 * MOD (2 * j + 1) 2" { apply count_mark_at >> arith }
    rewrite [raw, odd]; arith }
  have no "~(y + 16 < 16)" { arith }
  have lo "16 <= y + 16" { arith }
  have hi "y + 16 < 32" { arith }
  have keep "DIFF (y + 16) 16 = y" { diffs; arith }
  simp [count_lookup, inside, mark, no, lo, hi, keep, look_rest]
qed

theorem count_zip_pair: !z a b o j. j < 8 ==>
  z = vput 1 (\i. if MOD i 2 = 0 then vlane 1 a (o + DIV i 2) else vlane 1 b (o + DIV i 2)) ==>
  lane_at 1 z j 0 = vbyte a (o + j) + 256 * vbyte b (o + j)
proof
  intro
  have size "pow2 1 = 2" { simp [pow2_num] }
  have both "vlane 2 z j = vlane 1 z (2 * j) + 256 * vlane 1 z (2 * j + 1)" { apply lane_wide "1" "2" "256" >> { simp [pow2_num] | arith } }
  have even "!(f:num -> num). vlane 1 (vput 1 f) (2 * j) = MOD (f (2 * j)) (pow2 (8 * 1))" { intro; apply vlane_vput; arith }
  have odd "!(f:num -> num). vlane 1 (vput 1 f) (2 * j + 1) = MOD (f (2 * j + 1)) (pow2 (8 * 1))" { intro; apply vlane_vput; arith }
  have m0 "MOD (2 * j) 2 = 0" { apply arith_mod "2 * j" "2" "j" >> arith }
  have m1 "MOD (2 * j + 1) 2 = 1" { apply arith_mod "2 * j + 1" "2" "j" >> arith }
  have d0 "DIV (2 * j) 2 = j" { apply arith_div "2 * j" "2" "j" "0" >> arith }
  have d1 "DIV (2 * j + 1) 2 = j" { apply arith_div "2 * j + 1" "2" "j" "1" >> arith }
  have byte "!v i. vlane 1 v i = vbyte v i" { intro; note raw look_byte "v" "i"; unfold_at raw [lane_at_def, pow2_zero]; assumption }
  have fits "!v i. MOD (vbyte v i) 256 = vbyte v i" { intro; unfold [vbyte_def]; arith }
  unfold [lane_at_def]; rewrite [size, both]; rewrite [h2, even, odd]
  simp [m0, m1, d0, d1, byte, pow2_num, fits]
qed

theorem count_zip_low: !a b j. j < 8 ==>
  lane_at 1 (lane_ziplow 0 a b 0) j 0 = vbyte a j + 256 * vbyte b j
proof
  intro
  have raw "lane_at 1 (lane_ziplow 0 a b 0) j 0 = vbyte a (0 + j) + 256 * vbyte b (0 + j)"
  { apply count_zip_pair { assumption } { unfold [lane_ziplow_def]; rewrite [pow2_zero, arith_add_0l] } }
  unfold_at raw [arith_add_0l]; assumption
qed

theorem count_zip_high: !a b j. j < 8 ==>
  lane_at 1 (lane_ziphigh 0 a b 0) j 0 = vbyte a (8 + j) + 256 * vbyte b (8 + j)
proof
  intro; apply count_zip_pair { assumption } { unfold [lane_ziphigh_def]; simp [pow2_zero] }
qed

theorem count_word_halves: !v i.
  lane_at 2 v i 0 = lane_at 1 v (2 * i) 0 + 65536 * lane_at 1 v (2 * i + 1) 0
proof
  intro; unfold [lane_at_def]; rewrite [pow2_2, pow2_1]; apply lane_wide "2" "4" "65536" >> { simp [pow2_num] | arith }
qed

theorem count_row_word: !m a b c d j x y.
  j < 8 ==> lane_at 0 m (2 * j) 0 = x ==> lane_at 0 m (2 * j + 1) 0 = y ==> x < 16 ==> y < 16 ==>
  vbyte (count_rows a b m) (2 * j) + 256 * vbyte (count_rows c d m) (2 * j) +
    65536 * (vbyte (count_rows a b m) (2 * j + 1) + 256 * vbyte (count_rows c d m) (2 * j + 1)) =
  vbyte a x + 256 * vbyte c x + 65536 * (vbyte b y + 256 * vbyte d y)
proof
  intro
  note a0 count_row_even "a" "b" "m" "j" "x"
  note b0 count_row_odd "a" "b" "m" "j" "y"
  note c0 count_row_even "c" "d" "m" "j" "x"
  note d0 count_row_odd "c" "d" "m" "j" "y"
  rewrite [a0, b0, c0, d0]
qed

theorem count_pack_low: !m a b c d i x y.
  i < 4 ==> lane_at 0 m (2 * i) 0 = x ==> lane_at 0 m (2 * i + 1) 0 = y ==> x < 16 ==> y < 16 ==>
  lane_at 2 (lane_ziplow 0 (count_rows a b m) (count_rows c d m) 0) i 0 =
  vbyte a x + 256 * vbyte c x + 65536 * (vbyte b y + 256 * vbyte d y)
proof
  intro
  have first "2 * i < 8" { arith }
  have last "2 * i + 1 < 8" { arith }
  note lo count_zip_low "count_rows a b m" "count_rows c d m" "2 * i"
  note hi count_zip_low "count_rows a b m" "count_rows c d m" "2 * i + 1"
  rewrite [count_word_halves, lo, hi]
  apply count_row_word >> { assumption | arith }
qed

theorem count_pack_high: !m a b c d i x y.
  i < 4 ==> lane_at 0 m (8 + 2 * i) 0 = x ==> lane_at 0 m (8 + 2 * i + 1) 0 = y ==> x < 16 ==> y < 16 ==>
  lane_at 2 (lane_ziphigh 0 (count_rows a b m) (count_rows c d m) 0) i 0 =
  vbyte a x + 256 * vbyte c x + 65536 * (vbyte b y + 256 * vbyte d y)
proof
  intro
  have first "2 * i < 8" { arith }
  have last "2 * i + 1 < 8" { arith }
  have low "8 + 2 * i = 2 * (4 + i)" { arith }
  have high "8 + (2 * i + 1) = 2 * (4 + i) + 1" { arith }
  note lo count_zip_high "count_rows a b m" "count_rows c d m" "2 * i"
  note hi count_zip_high "count_rows a b m" "count_rows c d m" "2 * i + 1"
  rewrite [count_word_halves, lo, hi]; rewrite [low, high]
  apply count_row_word { arith }
    { unfold_at h2 [low]; assumption }
    { unfold_at h3 [low]; assumption }
    { assumption } { assumption }
qed

define count_low m a b c d =
  lane_ushl 2 (lane_ziplow 0 (count_rows a b m) (count_rows c d m) 0)
    (lane_left 2 2 (lane_ziplow 1 (lane_sub 0 (lane_spread 0 0 0 0) (lane_cnt 0 m 0 0) 0) (lane_spread 1 0 0 0) 0) 0 0) 0;

define count_high m a b c d =
  lane_ushl 2 (lane_ziphigh 0 (count_rows a b m) (count_rows c d m) 0)
    (lane_left 2 2 (lane_ziphigh 1 (lane_sub 0 (lane_spread 0 0 0 0) (lane_cnt 0 m 0 0) 0) (lane_spread 1 0 0 0) 0) 0 0) 0;

theorem count_digit_low: !m a b c d i x y k.
  i < 4 ==> lane_at 0 m (2 * i) 0 = x ==> lane_at 0 m (2 * i + 1) 0 = y ==> x < 16 ==> y < 16 ==>
  MOD (DIV (lane_at 2 (count_low m a b c d) i 0) (pow2 (4 * k))) 16 =
  MOD (DIV (DIV (vbyte a x + 256 * vbyte c x + 65536 * (vbyte b y + 256 * vbyte d y))
    (pow2 (4 * wbits x))) (pow2 (4 * k))) 16
proof
  intro
  note word count_pack_low "m" "a" "b" "c" "d" "i" "x" "y"
  note shift shift_count_low "m" "lane_ziplow 0 (count_rows a b m) (count_rows c d m) 0" "i"
  unfold [count_low_def]; rewrite [shift, word, h2]
qed

theorem count_digit_high: !m a b c d i x y k.
  i < 4 ==> lane_at 0 m (8 + 2 * i) 0 = x ==> lane_at 0 m (8 + 2 * i + 1) 0 = y ==> x < 16 ==> y < 16 ==>
  MOD (DIV (lane_at 2 (count_high m a b c d) i 0) (pow2 (4 * k))) 16 =
  MOD (DIV (DIV (vbyte a x + 256 * vbyte c x + 65536 * (vbyte b y + 256 * vbyte d y))
    (pow2 (4 * wbits x))) (pow2 (4 * k))) 16
proof
  intro
  note word count_pack_high "m" "a" "b" "c" "d" "i" "x" "y"
  note shift shift_count_high "m" "lane_ziphigh 0 (count_rows a b m) (count_rows c d m) 0" "i"
  unfold [count_high_def]; rewrite [shift, word, h2]
qed

define count_tile m a b c d i =
  if i < 4 then count_low m a b c d else count_high m a b c d;

theorem count_digit: !m a b c d i x y k.
  i < 8 ==> lane_at 0 m (2 * i) 0 = x ==> lane_at 0 m (2 * i + 1) 0 = y ==> x < 16 ==> y < 16 ==>
  MOD (DIV (lane_at 2 (count_tile m a b c d i) (MOD i 4) 0) (pow2 (4 * k))) 16 =
  MOD (DIV (DIV (vbyte a x + 256 * vbyte c x + 65536 * (vbyte b y + 256 * vbyte d y))
    (pow2 (4 * wbits x))) (pow2 (4 * k))) 16
proof
  intro
  unfold [count_tile_def]
  cases "i < 4"
  { have low "(i < 4) = T" { simp }
    have at "MOD i 4 = i" { arith }
    rewrite [low, select_yes, at]
    apply count_digit_low >> assumption }
  { have high "(i < 4) = F" { simp }
    have at "8 + 2 * MOD i 4 = 2 * i" { arith }
    rewrite [high, select_no]
    apply count_digit_high { arith } { rewrite [at]; assumption } { rewrite [at]; assumption }
      { assumption } { assumption } }
qed
