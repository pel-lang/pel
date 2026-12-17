define cst_test p r z c A cc b s K D E =
  cst p r z c A s K D E /\ (aholds cc z c (nfl s) (vfl s) <=> b);

define word_ge x y =
  ((x < 9223372036854775808 <=> y < 9223372036854775808) /\ y <= x \/ x < 9223372036854775808 /\ 9223372036854775808 <= y);

define word_test cc x y =
  if cc = 0 then x = y else if cc = 1 then ~(x = y) else if cc = 2 then y <= x else if cc = 3 then ~(y <= x) else word_ge x y;

theorem word_cmp_test: !cc x y. cc = 0 \/ cc = 1 \/ cc = 2 \/ cc = 3 \/ cc = 10 ==> x < WORD ==> y < WORD ==>
  (aholds cc (x = y) (y <= x) (aneg 1 (MOD (asum 1 1 x y T) (alim 1))) (aov 1 1 x y T) <=> word_test cc x y)
proof
  intro
  have sel "(aneg 1 (MOD (asum 1 1 x y T) (alim 1)) <=> aov 1 1 x y T) <=> (x < 9223372036854775808 <=> y < 9223372036854775808) /\ y <= x \/ x < 9223372036854775808 /\ 9223372036854775808 <= y" { apply a64_sub_ge >> assumption }
  cases h1 >> { simp [h1, aholds_def, word_test_def, word_ge_def, sel] | { cases h1 >> { simp [h1, aholds_def, word_test_def, word_ge_def, sel] | { cases h1 >> { simp [h1, aholds_def, word_test_def, word_ge_def, sel] | { cases h1 >> simp [h1, aholds_def, word_test_def, word_ge_def, sel] } } } } } }
qed

theorem cst_cmp_test: !f p p1 r z c A a b cc z1 c1 test.
  f p = Cmp a b ==> WADD p 4 = p1 ==> cc = 0 \/ cc = 1 \/ cc = 2 \/ cc = 3 \/ cc = 10 ==>
  ((r a = r b) <=> z1) ==> ((r b <= r a) <=> c1) ==> (word_test cc (r a) (r b) <=> test) ==>
  tri f (cst p r z c A) (cst_test p1 r z1 c1 A cc test)
proof
  intro
  apply tri_go "f" "p" "Cmp a b" >> { assumption | { intro; have st "cst p r z c A s K D E" { assumption }; unfold_at st [cst_def]; assumption } | {
    intro
    have st "cst p r z c A (Mach ra za ca p ha nfa vfa) K D E" { assumption }
    unfold_at st [cst_def, regs_def, memory_def, zf_def, cf_def]
    have fn "fine ra ha" { assumption }
    have er "ra = r" { assumption }
    have ez "za = z" { assumption }
    have ec "ca = c" { assumption }
    have ek "K = (\i. T)" { assumption }
    unfold_at fn [fine_def, er]
    have rw "!y. r y < WORD" { assumption }
    have fs "fines (go (Cmp a b) R W r z c p ha nfa vfa)" { apply go_fine; conjs >> { simp [tame_def] | { unfold [fine_def]; conjs >> assumption } } }
    rewrite [er, ez, ec]
    conjs
    { assumption }
    { rewrite [go_def]; exists "K" "D" "E"
      conjs
      { unfold [cst_test_def, cst_def, mpc_def, regs_def, memory_def, zf_def, cf_def, nfl_def, vfl_def]
        conjs >> { assumption | simp [h2, h4, h5] | { have res "aholds cc (r a = r b) (r b <= r a) (aneg 1 (MOD (asum 1 1 (r a) (r b) T) (alim 1))) (aov 1 1 (r a) (r b) T) <=> word_test cc (r a) (r b)" { apply word_cmp_test >> { assumption | apply rw } }
                    unfold_at res [h4, h5, h6]; assumption } } }
      { apply inside_refl }
      { rewrite [ek]; apply keeps_all; unfold [memory_def]; simp [] } } } }
qed

theorem a64_choice_operand: !r d n. d < 31 ==> r n < WORD ==>
  aput 1 r d (aget 1 r n) = UPDATE r d (if n = 31 then 0 else r n)
proof
  intro
  have dn "~(d = 31)" { arith }
  have mn "MOD (r n) WORD = r n" { apply arith_mod "r n" "WORD" "0" "r n" >> arith }
  have zero "MOD 0 WORD = 0" { unfold [WORD_def]; simp }
  cases "n = 31" >> simp [aput_def, aget_def, alim_def, dn, mn, zero]
qed

theorem a64_choice_alternate: !r d m inc. d < 31 ==> r m < WORD ==>
  aput 1 r d (acs 1 0 inc (aget 1 r m)) = UPDATE r d (if inc = 0 then (if m = 31 then 0 else r m) else (if m = 31 then 1 else WADD (r m) 1))
proof
  intro
  have dn "~(d = 31)" { arith }
  have mn "MOD (r m) WORD = r m" { apply arith_mod "r m" "WORD" "0" "r m" >> arith }
  have zero "MOD 0 WORD = 0" { unfold [WORD_def]; simp }
  have one "MOD 1 WORD = 1" { unfold [WORD_def]; simp }
  cases "inc = 0" >> cases "m = 31" >> simp [aput_def, aget_def, acs_def, alim_def, dn, mn, zero, one, WADD_def]
qed

theorem cst_sel_test: !f p p1 r z c A d n m inc cc test v.
  f p = Ext (Csel 1 0 inc d n m cc) ==> WADD p 4 = p1 ==> d < 31 /\ n <= 31 /\ m <= 31 ==>
  (if test then (if n = 31 then 0 else r n) else (if inc = 0 then (if m = 31 then 0 else r m) else (if m = 31 then 1 else WADD (r m) 1))) = v ==>
  tri f (cst_test p r z c A cc test) (cst p1 (UPDATE r d v) z c A)
proof
  intro
  apply tri_go "f" "p" "Ext (Csel 1 0 inc d n m cc)" >> { assumption | { intro; have st "cst_test p r z c A cc test s K D E" { assumption }; unfold_at st [cst_test_def, cst_def]; assumption } | {
    intro
    have st "cst_test p r z c A cc test (Mach ra za ca p ha nfa vfa) K D E" { assumption }
    unfold_at st [cst_test_def, cst_def, regs_def, memory_def, zf_def, cf_def, nfl_def, vfl_def]
    have fn "fine ra ha" { assumption }
    have er "ra = r" { assumption }
    have ez "za = z" { assumption }
    have ec "ca = c" { assumption }
    have ek "K = (\i. T)" { assumption }
    have pred "aholds cc z c nfa vfa <=> test" { assumption }
    unfold_at fn [fine_def, er]
    have rw "!y. r y < WORD" { assumption }
    have sel "aput 1 r d (if test then aget 1 r n else acs 1 0 inc (aget 1 r m)) = UPDATE r d (if test then (if n = 31 then 0 else r n) else (if inc = 0 then (if m = 31 then 0 else r m) else (if m = 31 then 1 else WADD (r m) 1)))" {
      have yes "aput 1 r d (aget 1 r n) = UPDATE r d (if n = 31 then 0 else r n)" { apply a64_choice_operand >> { assumption | apply rw } }
      have no "aput 1 r d (acs 1 0 inc (aget 1 r m)) = UPDATE r d (if inc = 0 then (if m = 31 then 0 else r m) else (if m = 31 then 1 else WADD (r m) 1))" { apply a64_choice_alternate >> { assumption | apply rw } }
      cases "test" >> simp [yes, no] }
    have fs "fines (go (Ext (Csel 1 0 inc d n m cc)) R W r z c p ha nfa vfa)" { apply go_fine; conjs >> { simp [tame_def] | { unfold [fine_def]; conjs >> assumption } } }
    rewrite [er, ez, ec]
    conjs
    { assumption }
    { rewrite [go_def, ago_def, pred, sel, h6, h2]; exists "K" "D" "E"
      conjs
      { unfold [cst_def, mpc_def, regs_def, memory_def, zf_def, cf_def]
        conjs >> { assumption | simp [] } }
      { apply inside_refl }
      { rewrite [ek]; apply keeps_all; unfold [memory_def]; simp [] } } } }
qed

theorem cs_cmp_sel: !p1 p2 f p a b d n m inc cc r z c A Q z1 c1 test.
  f p = Cmp a b ==> WADD p 4 = p1 ==> f p1 = Ext (Csel 1 0 inc d n m cc) ==> WADD p 8 = p2 ==>
  d < 31 /\ n <= 31 /\ m <= 31 ==> cc = 0 \/ cc = 1 \/ cc = 2 \/ cc = 3 \/ cc = 10 ==>
  ((r a = r b) <=> z1) ==> ((r b <= r a) <=> c1) ==> (word_test cc (r a) (r b) <=> test) ==>
  (test ==> tri f (cst p2 (UPDATE r d (if n = 31 then 0 else r n)) z1 c1 A) Q) ==>
  (~test ==> tri f (cst p2 (UPDATE r d (if inc = 0 then (if m = 31 then 0 else r m) else (if m = 31 then 1 else WADD (r m) 1))) z1 c1 A) Q) ==>
  tri f (cst p r z c A) Q
proof
  intro
  have w8 "WADD (WADD p 4) 4 = WADD p 8" { have x "WADD (WADD p 4) 4 = WADD p (4 + 4)" { apply wadd_twice }; have y "4 + 4 = 8" { arith }; unfold_at x [y]; assumption }
  unfold_at w8 [h2, h4]
  apply tri_seq "f" "cst p r z c A" "cst_test p1 r z1 c1 A cc test" "Q"
  { apply cst_cmp_test "f" "p" "p1" "r" "z" "c" "A" "a" "b" >> assumption }
  { apply tri_seq "f" "cst_test p1 r z1 c1 A cc test" "cst p2 (UPDATE r d (if test then (if n = 31 then 0 else r n) else (if inc = 0 then (if m = 31 then 0 else r m) else (if m = 31 then 1 else WADD (r m) 1)))) z1 c1 A" "Q"
    { apply cst_sel_test "f" "p1" "p2" "r" "z1" "c1" "A" "d" "n" "m" "inc" >> { assumption | simp [] } }
    { cases "test"
      { simp []; apply h12; assumption }
      { simp []; apply h13; assumption } } }
qed

theorem word_test_eq [simp]: !x y. word_test 0 x y <=> x = y
proof simp [word_test_def] qed

theorem word_test_hs [simp]: !x y. word_test 2 x y <=> y <= x
proof simp [word_test_def] qed

theorem word_test_ge [simp]: !x y. word_test 10 x y <=>
  (x < 9223372036854775808 <=> y < 9223372036854775808) /\ y <= x \/ x < 9223372036854775808 /\ 9223372036854775808 <= y
proof simp [word_test_def, word_ge_def] qed


theorem word_test_ne [simp]: !x y. word_test 1 x y <=> ~(x = y)
proof simp [word_test_def] qed

theorem word_test_lo [simp]: !x y. word_test 3 x y <=> ~(y <= x)
proof simp [word_test_def] qed
