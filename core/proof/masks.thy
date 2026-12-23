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
