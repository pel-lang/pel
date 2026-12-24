theorem or_nothing: !v. v < WORD ==> BOR 0 v = v
proof
  intro; note t bor_disjoint "64" "v" "0"; unfold_at h1 [WORD_def]
  have sum "BOR (0 * pow2 64) v = 0 * pow2 64 + v" { apply t; rewrite [pow2_64]; conjs >> { assumption | arith } }
  unfold_at sum [arith_mult_0l]; arith
qed

theorem mask_load: !k a b v d R W (r:num -> num) z c p (h:num -> num) nf vf. amask 1 k a b = v ==> v < WORD ==>
  ago (LogI 1 1 d 31 k a b) R W r z c p h nf vf = Mach (UPDATE r d v) z c (WADD p 4) h nf vf
proof
  intro
  have none "aget 1 r 31 = 0" { simp [aget_def, alim_def, WORD_def] }
  have one "BOR 0 v = v" { apply or_nothing; assumption }
  have low "MOD v WORD = v" { apply within_word; assumption }
  rewrite [ago_def, alogic_def, h1, none]; simp [alog_def, aputsp_def, alim_def, one, low]
qed

theorem mask_and: !k s t v d n R W (r:num -> num) z c p (h:num -> num) nf vf. amask 1 k s t = v ==> ~(n = 31) ==>
  ago (LogI 1 0 d n k s t) R W r z c p h nf vf = Mach (UPDATE r d (BAND (r n) v)) z c (WADD p 4) h nf vf
proof
  intro
  have own "(n = 31) = F" { simp }
  have low "BAND (MOD (r n) WORD) v = BAND (r n) v" { unfold [BAND_def]; rewrite [word_size]; apply bitw_low }
  note facts band_facts "r n" "v"
  have cut "MOD (BAND (r n) v) WORD = BAND (r n) v" { apply within_word; rewrite [WORD_def]; arith }
  rewrite [ago_def, alogic_def, h1, aget_def, own, select_no, alim_def]; simp [alog_def, aputsp_def, alim_def]
  have big "18446744073709551616 = WORD" { rewrite [WORD_def] }
  rewrite [big, low, cut]
qed

theorem mask_or: !k s t v d n R W (r:num -> num) z c p (h:num -> num) nf vf. amask 1 k s t = v ==> ~(n = 31) ==>
  ago (LogI 1 1 d n k s t) R W r z c p h nf vf = Mach (UPDATE r d (BOR (r n) v)) z c (WADD p 4) h nf vf
proof
  intro
  have own "(n = 31) = F" { simp }
  have low "BOR (MOD (r n) WORD) v = BOR (r n) v" { unfold [BOR_def]; rewrite [word_size]; apply bitw_low }
  note facts bor_facts "r n" "v"
  have cut "MOD (BOR (r n) v) WORD = BOR (r n) v" { apply within_word; rewrite [WORD_def]; arith }
  rewrite [ago_def, alogic_def, h1, aget_def, own, select_no, alim_def]; simp [alog_def, aputsp_def, alim_def]
  have big "18446744073709551616 = WORD" { rewrite [WORD_def] }
  rewrite [big, low, cut]
qed

theorem mask_xor: !k s t v d n R W (r:num -> num) z c p (h:num -> num) nf vf. amask 1 k s t = v ==> ~(n = 31) ==>
  ago (LogI 1 2 d n k s t) R W r z c p h nf vf = Mach (UPDATE r d (BXOR (r n) v)) z c (WADD p 4) h nf vf
proof
  intro
  have own "(n = 31) = F" { simp }
  have low "BXOR (MOD (r n) WORD) v = BXOR (r n) v" { unfold [BXOR_def]; rewrite [word_size]; apply bitw_low }
  note facts bxor_facts "r n" "v"
  have cut "MOD (BXOR (r n) v) WORD = BXOR (r n) v" { apply within_word; rewrite [WORD_def]; arith }
  rewrite [ago_def, alogic_def, h1, aget_def, own, select_no, alim_def]; simp [alog_def, aputsp_def, alim_def]
  have big "18446744073709551616 = WORD" { rewrite [WORD_def] }
  rewrite [big, low, cut]
qed

theorem blend_add: !t k d n m R W (r:num -> num) z c p (h:num -> num) nf vf. ~(d = 31) ==> ~(n = 31) ==> ~(m = 31) ==>
  ago (AddR 1 0 0 t d n m k) R W r z c p h nf vf =
    Mach (UPDATE r d (MOD (MOD (r n) WORD + ashift 1 t (MOD (r m) WORD) k) WORD)) z c (WADD p 4) h nf vf
proof
  intro
  have none "!x. x + 0 = x" { intro; arith }
  simp [ago_def, aadd_def, asum_def, aget_def, aput_def, alim_def, none]
qed

theorem blend_band: !t k d n m R W (r:num -> num) z c p (h:num -> num) nf vf. ~(d = 31) ==> ~(n = 31) ==> ~(m = 31) ==>
  ago (LogR 1 0 0 t d n m k) R W r z c p h nf vf =
    Mach (UPDATE r d (MOD (BAND (MOD (r n) WORD) (ashift 1 t (MOD (r m) WORD) k)) WORD)) z c (WADD p 4) h nf vf
proof intro; simp [ago_def, alogic_def, alog_def, aget_def, aput_def, alim_def] qed

theorem blend_bor: !t k d n m R W (r:num -> num) z c p (h:num -> num) nf vf. ~(d = 31) ==> ~(n = 31) ==> ~(m = 31) ==>
  ago (LogR 1 1 0 t d n m k) R W r z c p h nf vf =
    Mach (UPDATE r d (MOD (BOR (MOD (r n) WORD) (ashift 1 t (MOD (r m) WORD) k)) WORD)) z c (WADD p 4) h nf vf
proof intro; simp [ago_def, alogic_def, alog_def, aget_def, aput_def, alim_def] qed

theorem blend_bxor: !t k d n m R W (r:num -> num) z c p (h:num -> num) nf vf. ~(d = 31) ==> ~(n = 31) ==> ~(m = 31) ==>
  ago (LogR 1 2 0 t d n m k) R W r z c p h nf vf =
    Mach (UPDATE r d (MOD (BXOR (MOD (r n) WORD) (ashift 1 t (MOD (r m) WORD) k)) WORD)) z c (WADD p 4) h nf vf
proof intro; simp [ago_def, alogic_def, alog_def, aget_def, aput_def, alim_def] qed

theorem blend_sum: !x y. x + y < WORD ==> MOD (x + y) WORD = x + y
proof intro; apply within_word; assumption qed

theorem blend_sum_turned: !x y. y + x < WORD ==> MOD (x + y) WORD = y + x
proof intro; have turn "x + y = y + x" { arith }; rewrite [turn]; apply within_word; assumption qed

theorem blend_wide: !x y. MOD (x + y) WORD = MOD (x + y) 18446744073709551616
proof intro; rewrite [WORD_def] qed

theorem blend_wide_turned: !x y. MOD (x + y) WORD = MOD (y + x) 18446744073709551616
proof intro; have turn "x + y = y + x" { arith }; rewrite [turn, WORD_def] qed

theorem blend_and: !x y. MOD (BAND x y) WORD = BAND x y
proof intro; note facts band_facts "x" "y"; apply within_word; rewrite [WORD_def]; arith qed

theorem blend_and_turned: !x y. MOD (BAND x y) WORD = BAND y x
proof intro; have turn "BAND x y = BAND y x" { apply band_comm }; rewrite [turn]; apply blend_and qed

theorem blend_or: !x y. MOD (BOR x y) WORD = BOR x y
proof intro; note facts bor_facts "x" "y"; apply within_word; rewrite [WORD_def]; arith qed

theorem blend_or_turned: !x y. MOD (BOR x y) WORD = BOR y x
proof intro; have turn "BOR x y = BOR y x" { apply bor_comm }; rewrite [turn]; apply blend_or qed

theorem blend_xor: !x y. MOD (BXOR x y) WORD = BXOR x y
proof intro; note facts bxor_facts "x" "y"; apply within_word; rewrite [WORD_def]; arith qed

theorem blend_xor_turned: !x y. MOD (BXOR x y) WORD = BXOR y x
proof intro; have turn "BXOR x y = BXOR y x" { apply bxor_comm }; rewrite [turn]; apply blend_xor qed
