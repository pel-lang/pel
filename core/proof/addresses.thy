theorem step_sum: !d n m a b v q f R W r z c p h nf vf P.
  f p = Add d n m ==> WADD p 4 = q ==> r n = a ==> r m = b ==> a + b = v ==> v < WORD ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have e1 "r n = a" { assumption }
  have e2 "r m = b" { assumption }
  have sum "WADD a b = v" { apply wadd_small >> assumption }
  apply enter "Add d n m" { assumption }
  rewrite [go_def, e1, e2, sum, pc]; assumption
qed

theorem step_along: !d n m k w a b v q f R W r z c p h nf vf P.
  f p = Ext (AddR 1 0 0 0 d n m k) ==> WADD p 4 = q ==> ~(d = 31) ==> ~(n = 31) ==> ~(m = 31) ==> pow2 k = w ==>
  r n = a ==> r m = b ==> a + b * w = v ==> v < WORD ==>
  returns f R W (Mach (UPDATE r d v) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro
  have pc "WADD p 4 = q" { assumption }
  have some "0 < w" { have raw "0 < pow2 k" { apply pow2_pos }; have e "pow2 k = w" { assumption }; unfold_at raw [e]; assumption }
  have big "b * 1 <= b * w" { apply arith_le_mul; arith }
  have one "MOD a WORD = a" { apply within_word; arith }
  have two "MOD b WORD = b" { apply within_word; arith }
  have three "MOD (b * w) WORD = b * w" { apply within_word; arith }
  have four "MOD v WORD = v" { apply within_word; assumption }
  have e1 "r n = a" { assumption }
  have e2 "r m = b" { assumption }
  have e3 "pow2 k = w" { assumption }
  have e4 "a + b * w = v" { assumption }
  apply enter "Ext (AddR 1 0 0 0 d n m k)" { assumption }
  have wide "!x. x + 0 = x" { intro; arith }
  have n31 "~(n = 31)" { assumption }
  have m31 "~(m = 31)" { assumption }
  have d31 "~(d = 31)" { assumption }
  rewrite [go_def, ago_def, aadd_def, ashift_def, asum_def]; simp [aget_def, aput_def, alim_def, n31, m31, d31, e1, e2, e3, one, two, three, e4, four, wide, pc]; assumption
qed
