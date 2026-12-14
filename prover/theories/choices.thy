theorem a64_sub_ge: !x y. x < WORD ==> y < WORD ==>
  ((aneg 1 (MOD (asum 1 1 x y T) (alim 1)) <=> aov 1 1 x y T) <=> (x < 9223372036854775808 <=> y < 9223372036854775808) /\ y <= x \/ x < 9223372036854775808 /\ 9223372036854775808 <= y)
proof
  intro; unfold_at h1 [WORD_def]; unfold_at h2 [WORD_def]
  unfold [aov_def, asum_def, anot_def, aneg_def, alim_def, WSUB_def, WORD_def]
  have hk "DIV 18446744073709551616 2 = 9223372036854775808" { apply arith_div "18446744073709551616" "2" "9223372036854775808" "0" >> arith }
  have xm "MOD x 18446744073709551616 = x" { apply arith_mod "x" "18446744073709551616" "0" "x" >> arith }
  have ym "MOD y 18446744073709551616 = y" { apply arith_mod "y" "18446744073709551616" "0" "y" >> arith }
  have e1 "DIFF 18446744073709551616 1 = 18446744073709551615" { apply arith_diff; arith }
  simp [e1]
  have dy "18446744073709551615 = y + DIFF 18446744073709551615 y" { apply diff_spec; arith }
  have dw "18446744073709551616 = y + DIFF 18446744073709551616 y" { apply diff_spec; arith }
  have nm "MOD (DIFF 18446744073709551615 y) 18446744073709551616 = DIFF 18446744073709551615 y" { apply arith_mod "DIFF 18446744073709551615 y" "18446744073709551616" "0" "DIFF 18446744073709551615 y" >> arith }
  have sm "MOD (x + DIFF 18446744073709551615 y + 1) 18446744073709551616 = MOD (x + DIFF 18446744073709551616 y) 18446744073709551616" { have e "x + DIFF 18446744073709551615 y + 1 = x + DIFF 18446744073709551616 y" { arith }; rewrite [e] }
  simp [hk, xm, ym, nm, sm]
  cases "y <= x"
  { have dxy "x = y + DIFF x y" { apply diff_spec; assumption }
    have d "MOD (x + DIFF 18446744073709551616 y) 18446744073709551616 = DIFF x y" { apply arith_mod "x + DIFF 18446744073709551616 y" "18446744073709551616" "1" "DIFF x y" >> arith }
    rewrite [d]
    cases "x < 9223372036854775808" >> cases "y < 9223372036854775808" >> auto }
  { have d "MOD (x + DIFF 18446744073709551616 y) 18446744073709551616 = x + DIFF 18446744073709551616 y" { apply arith_mod "x + DIFF 18446744073709551616 y" "18446744073709551616" "0" "x + DIFF 18446744073709551616 y" >> arith }
    rewrite [d]
    cases "x < 9223372036854775808" >> cases "y < 9223372036854775808" >> auto }
qed

theorem a64_pick_true [simp]: !r d n. d < 31 ==> n < 31 ==>
  aput 1 r d (aget 1 r n) = UPDATE r d (MOD (r n) WORD)
proof
  intro
  have dn "~(d = 31)" { arith }
  have nn "~(n = 31)" { arith }
  have small "MOD (r n) WORD < WORD" {
    have both "r n = WORD * DIV (r n) WORD + MOD (r n) WORD /\ MOD (r n) WORD < WORD" {
      apply div_mod; arith [WORD_def] }
    cases both; assumption }
  have red "MOD (MOD (r n) WORD) WORD = MOD (r n) WORD" {
    apply arith_mod "MOD (r n) WORD" "WORD" "0" "MOD (r n) WORD" >> arith }
  simp [aput_def, aget_def, alim_def, dn, nn, red]
qed

theorem a64_pick_false [simp]: !r d m. d < 31 ==> m < 31 ==>
  aput 1 r d (acs 1 0 0 (aget 1 r m)) = UPDATE r d (MOD (r m) WORD)
proof intro; simp [acs_def, a64_pick_true] qed
