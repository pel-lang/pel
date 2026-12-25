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

theorem step_sum: !sf op t n m a x y (ci:bool) d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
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

theorem step_mix: !sf op t n m a x y d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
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

theorem step_part: !sf op n s t x y d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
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

theorem step_three: !sf op o n m a x y w d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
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

theorem step_compare: !sf t n m a x y w q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddR sf 1 1 t 31 n m a) ==> aget sf r n = x ==> aget sf r m = y ==> ashift sf t y a = w ==> x < alim sf ==> w < alim sf ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach r (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have side "ashift sf t y a = w" { assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddR sf 1 1 t 31 n m a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, o1, side, more, select_yes, same, pc]
  { assumption | { simp; assumption } }
qed

theorem step_minus: !sf t n m a x y w d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddR sf 1 1 t d n m a) ==> aget sf r n = x ==> aget sf r m = y ==> ashift sf t y a = w ==> x < alim sf ==> w < alim sf ==> ~(d = 31) ==> MOD (asum sf 1 x w T) (alim sf) = v ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach (UPDATE r d v) (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "aget sf r n = x" { assumption }
  have o1 "aget sf r m = y" { assumption }
  have side "ashift sf t y a = w" { assumption }
  have far "(d = 31) = F" { simp }
  have made "MOD (asum sf 1 x w T) (alim sf) = v" { assumption }
  have zero "(v = 0) = (x = w)" { unfold_at same [made]; assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddR sf 1 1 t d n m a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, o1, side, more, far, select_no, made, zero, pc]
  { assumption | { simp; assumption } }
qed

theorem step_compare_small: !sf n x w q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddI sf 1 1 31 n w) ==> agetsp sf r n = x ==> x < alim sf ==> w < alim sf ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach r (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddI sf 1 1 31 n w)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, more, select_yes, same, pc]
  { assumption | { simp; assumption } }
qed

theorem step_minus_small: !sf n x w d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddI sf 1 1 d n w) ==> agetsp sf r n = x ==> x < alim sf ==> w < alim sf ==> ~(d = 31) ==> MOD (asum sf 1 x w T) (alim sf) = v ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach (UPDATE r d v) (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have far "(d = 31) = F" { simp }
  have made "MOD (asum sf 1 x w T) (alim sf) = v" { assumption }
  have zero "(v = 0) = (x = w)" { unfold_at same [made]; assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddI sf 1 1 d n w)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, more, far, select_no, made, zero, pc]
  { assumption | { simp; assumption } }
qed

theorem step_compare_wide: !sf n m o a x u w q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddX sf 1 1 31 n m o a) ==> agetsp sf r n = x ==> aget 1 r m = u ==> MOD (aext o u * pow2 a) (alim sf) = w ==> x < alim sf ==> w < alim sf ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach r (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have o1 "aget 1 r m = u" { assumption }
  have side "MOD (aext o u * pow2 a) (alim sf) = w" { assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddX sf 1 1 31 n m o a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, o1, side, more, select_yes, same, pc]
  { assumption | { simp; assumption } }
qed

theorem step_minus_wide: !sf n m o a x u w d v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
  f p = Ext (AddX sf 1 1 d n m o a) ==> agetsp sf r n = x ==> aget 1 r m = u ==> MOD (aext o u * pow2 a) (alim sf) = w ==> x < alim sf ==> w < alim sf ==> ~(d = 31) ==> MOD (asum sf 1 x w T) (alim sf) = v ==> WADD p 4 = q ==>
  (!a b. returns f R W (Mach (UPDATE r d v) (x = w) (w <= x) q h a b) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have both "(MOD (asum sf 1 x w T) (alim sf) = 0 <=> x = w) /\ (alim sf <= asum sf 1 x w T <=> w <= x)" { apply compare_any >> assumption }
  cases both
  have same "(MOD (asum sf 1 x w T) (alim sf) = 0) = (x = w)" { assumption }
  have more "(alim sf <= asum sf 1 x w T) = (w <= x)" { assumption }
  have pc "WADD p 4 = q" { assumption }
  have o0 "agetsp sf r n = x" { assumption }
  have o1 "aget 1 r m = u" { assumption }
  have side "MOD (aext o u * pow2 a) (alim sf) = w" { assumption }
  have far "(d = 31) = F" { simp }
  have made "MOD (asum sf 1 x w T) (alim sf) = v" { assumption }
  have zero "(v = 0) = (x = w)" { unfold_at same [made]; assumption }
  have one "(1 = 0) = F" { simp }
  apply enter "Ext (AddX sf 1 1 d n m o a)" { assumption }
  rewrite [go_def, ago_def, aadd_def, one, select_no, reflexive, aput_def, o0, o1, side, more, far, select_no, made, zero, pc]
  { assumption | { simp; assumption } }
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

theorem step_bits: !sf t n m a x y w v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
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

theorem step_bits_put: !sf t n m a x y w v d q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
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

theorem step_bits_small: !sf n nb s t x w v q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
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

theorem step_bits_small_put: !sf n nb s t x w v d q f R W (r:num -> num) z c p (h:num -> num) nf vf P.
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
