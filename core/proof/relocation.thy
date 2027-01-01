theorem relocate_pair: !a b u p R W r z c h nf vf t.
  fetch h p = a ==> fetch h (p + 4) = b ==>
  go a R W r z c p h nf vf = Mach u z c (p + 4) h nf vf ==>
  go b R W u z c (p + 4) h nf vf = t ==>
  reaches (within p (p + 8) (fetch h)) R W (Mach r z c p h nf vf) t /\
  runs R W (Mach r z c p h nf vf) t
proof
  intro
  have first "within p (p + 8) (fetch h) p = a"
  { have fits "p <= p /\ p + 4 <= p + 8" { split >> arith }
    unfold [within_def]; simp [fits, h1] }
  have second "within p (p + 8) (fetch h) (p + 4) = b"
  { have fits "p <= p + 4 /\ p + 4 + 4 <= p + 8" { split >> arith }
    unfold [within_def]; simp [fits, h2] }
  split
  { apply reaches_rule2; rewrite [step_def, first, h3]
    apply reaches_rule2; rewrite [step_def, second, h4]; apply reaches_rule1 }
  { apply runs_rule2; rewrite [dstep_def, h1, h3]
    apply runs_rule2; rewrite [dstep_def, h2, h4]; apply runs_rule1 }
qed

theorem relocate_adrp: !p R W (r:num -> num) z c (h:num -> num) nf vf d off low v.
  fetch h p = Ext (Pcrel 1 d off) ==> fetch h (p + 4) = Addi d d low ==>
  ~(d = 31) ==> p + 8 < WORD ==> WADD (WADD (DIFF p (MOD p 4096)) off) low = v ==>
  reaches (within p (p + 8) (fetch h)) R W (Mach r z c p h nf vf) (Mach (UPDATE r d v) z c (p + 8) h nf vf) /\
  runs R W (Mach r z c p h nf vf) (Mach (UPDATE r d v) z c (p + 8) h nf vf)
proof
  intro
  have next "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have last "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have cut "!a b. MOD (WADD a b) (alim 1) = WADD a b"
  { intro; simp [alim_def, pow2_num]; unfold [WADD_def, WORD_def]
    note n div_mod "a + b" "18446744073709551616"
    apply arith_mod "MOD (a + b) 18446744073709551616" "18446744073709551616" "0" "MOD (a + b) 18446744073709551616" >> arith }
  have over "!a. UPDATE (UPDATE r d a) d v = UPDATE r d v"
  { intro; unfold [UPDATE_def]; apply ext_eq; intro; cases "x = (d:num)" >> simp }
  apply relocate_pair "Ext (Pcrel 1 d off)" "Addi d d low" "UPDATE r d (WADD (DIFF p (MOD p 4096)) off)"
  { assumption } { assumption }
  { simp [go_def, ago_def, aput_def, cut, next] }
  { rewrite [go_def, update_at, h5, last, over] }
qed

theorem relocate_adr: !p R W (r:num -> num) z c (h:num -> num) nf vf d off v.
  fetch h p = Branch 4 ==> fetch h (p + 4) = Adr d off ==>
  ~(d = 31) ==> p + 8 < WORD ==> WADD (p + 4) off = v ==>
  reaches (within p (p + 8) (fetch h)) R W (Mach r z c p h nf vf) (Mach (UPDATE r d v) z c (p + 8) h nf vf) /\
  runs R W (Mach r z c p h nf vf) (Mach (UPDATE r d v) z c (p + 8) h nf vf)
proof
  intro
  have next "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have last "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  apply relocate_pair "Branch 4" "Adr d off" "r"
  { assumption } { assumption }
  { rewrite [go_def, next] }
  { rewrite [go_def, h5, last] }
qed

theorem relocate_page: !p k b off low. p = 4096 * k + b ==> b < 4096 ==>
  WADD (WADD (DIFF p (MOD p 4096)) off) low = WADD (4096 * k) (off + low)
proof
  intro
  have rest "MOD p 4096 = b" { apply arith_mod "p" "4096" "k" "b" >> arith }
  have page "DIFF p b = 4096 * k" { diffs; arith }
  have join "!x y z. WADD x (y + z) = WADD (WADD x y) z"
  { intro; unfold [WADD_def, WORD_def]
    note a div_mod "x + y" "18446744073709551616"
    note b div_mod "MOD (x + y) 18446744073709551616 + z" "18446744073709551616"
    apply arith_mod "x + (y + z)" "18446744073709551616" "DIV (x + y) 18446744073709551616 + DIV (MOD (x + y) 18446744073709551616 + z) 18446744073709551616" "MOD (MOD (x + y) 18446744073709551616 + z) 18446744073709551616" >> arith }
  rewrite [rest, page, join]
qed
