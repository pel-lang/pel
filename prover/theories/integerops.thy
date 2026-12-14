theorem a64_word_peel: !q t v. q * WORD + v = t ==> MOD t WORD = MOD v WORD
proof
  intro
  have pos "0 < WORD" { arith [WORD_def] }
  have rem "v = WORD * DIV v WORD + MOD v WORD /\ MOD v WORD < WORD" { apply div_mod; assumption }
  apply arith_mod "t" "WORD" "q + DIV v WORD" "MOD v WORD" >> {
    { have m "DIV v WORD * WORD = WORD * DIV v WORD" { apply arith_mult_comm }
      rewrite [mult_add, m]; cases rem; arith }
    | { cases rem; assumption }
  }
qed

theorem a64_word_times: !x t y. x = t ==> x * y = t * y
proof intro; rewrite [h1] qed

theorem a64_word_left: !x y z. MOD (x * y + z) WORD = MOD (MOD x WORD * y + z) WORD
proof
  intro
  have pos "0 < WORD" { arith [WORD_def] }
  have qr "x = WORD * DIV x WORD + MOD x WORD /\ MOD x WORD < WORD" { apply div_mod; assumption }
  have e "x * y = (WORD * DIV x WORD + MOD x WORD) * y" { apply a64_word_times; cases qr; assumption }
  have a "(DIV x WORD * y) * WORD = WORD * (DIV x WORD * y)" { apply arith_mult_comm }
  apply a64_word_peel "DIV x WORD * y" "x * y + z" "MOD x WORD * y + z"
  rewrite [a, arith_mult_assoc]
  have m "(WORD * DIV x WORD + MOD x WORD) * y = WORD * DIV x WORD * y + MOD x WORD * y" { apply mult_add }
  arith
qed

theorem a64_word_sum: !x y. MOD (x + y) WORD = MOD (MOD x WORD + y) WORD
proof
  intro
  have pos "0 < WORD" { arith [WORD_def] }
  have qr "x = WORD * DIV x WORD + MOD x WORD /\ MOD x WORD < WORD" { apply div_mod; assumption }
  have m "DIV x WORD * WORD = WORD * DIV x WORD" { apply arith_mult_comm }
  apply a64_word_peel "DIV x WORD" "x + y" "MOD x WORD + y"
  rewrite [m]; cases qr; arith
qed

theorem a64_word_tri: !x y a. MOD (MOD a WORD + MOD x WORD * MOD y WORD) WORD = WADD (WMUL x y) a
proof
  intro
  have a0 "a + x * y = x * y + a" { arith }
  have a1 "MOD a WORD + x * y = x * y + MOD a WORD" { arith }
  have a2 "MOD x WORD * MOD y WORD + MOD a WORD = MOD a WORD + MOD x WORD * MOD y WORD" { arith }
  have c1 "MOD x WORD * y = y * MOD x WORD" { apply arith_mult_comm }
  have c2 "MOD y WORD * MOD x WORD = MOD x WORD * MOD y WORD" { apply arith_mult_comm }
  note e1 a64_word_sum "x * y" "a"
  note e2 a64_word_sum "a" "x * y"
  note e3 a64_word_left "x" "y" "MOD a WORD"
  note e4 a64_word_left "y" "MOD x WORD" "MOD a WORD"
  unfold [WADD_def, WMUL_def]
  unfold_at e2 [a0, a1]
  unfold_at e3 [c1]
  unfold_at e4 [c2, a2]
  arith
qed

theorem a64_word_madd [simp]: !r d n m a. d < 31 ==> n < 31 ==> m < 31 ==> a < 31 ==>
  aput 1 r d (adp3 1 0 0 (aget 1 r a) (aget 1 r n) (aget 1 r m)) =
  UPDATE r d (WADD (WMUL (r n) (r m)) (r a))
proof
  intro
  have dn "~(d = 31)" { arith }
  have an "~(a = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have mn "~(m = 31)" { arith }
  simp [aput_def, adp3_def, aget_def, alim_def, dn, an, nn, mn, a64_word_tri]
qed

theorem a64_word_wide_16 [simp]: !r d v. d < 31 ==> v < 65536 ==>
  aput 1 r d (v * pow2 16) = UPDATE r d (v * 65536)
proof
  intro
  have dn "~(d = 31)" { arith }
  have size "pow2 16 = 65536" { simp [pow2_num] }
  have amount "MOD (v * 65536) WORD = v * 65536" {
    apply arith_mod "v * 65536" "WORD" "0" "v * 65536" >> { arith | { unfold [WORD_def]; arith } } }
  simp [aput_def, alim_def, dn, size, amount]
qed

theorem a64_word_wide_32 [simp]: !r d v. d < 31 ==> v < 65536 ==>
  aput 1 r d (v * pow2 32) = UPDATE r d (v * 4294967296)
proof
  intro
  have dn "~(d = 31)" { arith }
  have size "pow2 32 = 4294967296" { simp [pow2_num] }
  have amount "MOD (v * 4294967296) WORD = v * 4294967296" {
    apply arith_mod "v * 4294967296" "WORD" "0" "v * 4294967296" >> { arith | { unfold [WORD_def]; arith } } }
  simp [aput_def, alim_def, dn, size, amount]
qed

theorem a64_word_wide_48 [simp]: !r d v. d < 31 ==> v < 65536 ==>
  aput 1 r d (v * pow2 48) = UPDATE r d (v * 281474976710656)
proof
  intro
  have dn "~(d = 31)" { arith }
  have size "pow2 48 = 281474976710656" { simp [pow2_num] }
  have amount "MOD (v * 281474976710656) WORD = v * 281474976710656" {
    apply arith_mod "v * 281474976710656" "WORD" "0" "v * 281474976710656" >> { arith | { unfold [WORD_def]; arith } } }
  simp [aput_def, alim_def, dn, size, amount]
qed
