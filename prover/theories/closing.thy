theorem cs_words: !f p r z c A Q. ((!y. r y < WORD) ==> tri f (cst p r z c A) Q) ==> tri f (cst p r z c A) Q
proof
  intro; unfold [tri_def]; intro
  have a "cst p r z c A s K D E" { assumption }
  have fs "fines s" { assumption }
  have w "!y. r y < WORD" {
    intro
    use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    unfold_at fs [se, fines_def, fine_def]
    unfold_at a [cst_def, se, regs_def]
    have er "x0 = r" { assumption }
    have ww "!y. x0 y < WORD" { assumption }
    use ww "y"; have g "x0 y < WORD" { assumption }; unfold_at g [er]; assumption }
  apply tri_at "f" "cst p r z c A" >> { { apply h1; assumption } | assumption }
qed

theorem diff_div_mod: !k n. 0 < n ==> DIFF k (DIV k n * n) = MOD k n
proof
  intro
  have d "k = n * DIV k n + MOD k n /\ MOD k n < n" { apply div_mod; assumption }
  have c "DIV k n * n = n * DIV k n" { apply arith_mult_comm }
  rewrite [c]
  have e "MOD k n + n * DIV k n = k" { arith }
  have f "DIFF (MOD k n + n * DIV k n) (n * DIV k n) = MOD k n" { apply diff_cancel2 }
  simp_at f [e]; assumption
qed

theorem diff_div_mod2: !k n. 0 < n ==> DIFF k (n * DIV k n) = MOD k n
proof
  intro
  have c "n * DIV k n = DIV k n * n" { apply arith_mult_comm }
  rewrite [c]; apply diff_div_mod; assumption
qed

theorem one_bytes: !x a n s U V D E h. rep_one x U V D E h ==> (x = Mu a n s \/ x = Ro a n s) ==> (!q. h q < 256) ==> !i. i < n ==> sq_at s i < 256
proof
  intro
  have hb "!q. h q < 256" { assumption }
  cases h2
  { have e "x = Mu a n s" { assumption }; have r "rep_one x U V D E h" { assumption }; unfold_at r [e, rep_one_def, rep_mut_def, reads_def]
    have y "!i. i < n ==> U (a + i) /\ h (a + i) = sq_at s i" { assumption }
    use y "i"; have z "h (a + i) = sq_at s i" { assumption }; have w "h (a + i) < 256" { apply hb }; unfold_at w [z]; assumption }
  { have e "x = Ro a n s" { assumption }; have r "rep_one x U V D E h" { assumption }; unfold_at r [e, rep_one_def, rep_ro_def, reads_def]
    have y "!i. i < n ==> U (a + i) /\ h (a + i) = sq_at s i" { assumption }
    use y "i"; have z "h (a + i) = sq_at s i" { assumption }; have w "h (a + i) < 256" { apply hb }; unfold_at w [z]; assumption }
qed

theorem stars_bytes: !xs k a n s U V D E h. stars xs U V D E h ==> (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> (!q. h q < 256) ==> !i. i < n ==> sq_at s i < 256
proof
  apply pieces_induct
  { intro; have e "pnth Pend k = Mu a n s \/ pnth Pend k = Ro a n s" { assumption }; unfold_at e [pnth_def]
    cases h5 { have q "Ro 0 0 (sq_of 0 (\i. 0)) = Mu a n s" { assumption }; have nq "~(Ro 0 0 (sq_of 0 (\i. 0)) = Mu a n s)" { apply piece_Ro_Mu }; absurd } { have q "Ro 0 0 (sq_of 0 (\i. 0)) = Ro a n s" { assumption }; unfold_at q [piece_Ro_inj]; have n0 "0 = n" { cases h6; cases h8; assumption }; arith } }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
    take "st"; take "pn"; take "hb"
    obtain "?D1 E1 D2 E2. D = cup D1 D2 /\ E = cup E1 E2 /\ seps D1 E1 D2 E2 /\ rep_one x0 U V D1 E1 h /\ stars x1 U V D2 E2 h" { have s "stars (Pcons x0 x1) U V D E h" { assumption }; unfold_at s [stars_def, star_def]; exists "D1" "E1" "D2" "E2"; conjs >> assumption }
    cases "k = 0"
    { have k0 "k = 0" { assumption }
      have pk "x0 = Mu a n s \/ x0 = Ro a n s" { have q "pnth (Pcons x0 x1) k = Mu a n s \/ pnth (Pcons x0 x1) k = Ro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      apply one_bytes "x0" "a" "n" "s" "U" "V" "D1" "E1" "h" >> assumption }
    { have k0 "~(k = 0)" { assumption }
      have pk "pnth x1 (DIFF k 1) = Mu a n s \/ pnth x1 (DIFF k 1) = Ro a n s" { have q "pnth (Pcons x0 x1) k = Mu a n s \/ pnth (Pcons x0 x1) k = Ro a n s" { assumption }; simp_at q [pnth_def, k0]; assumption }
      apply h1 "DIFF k 1" "a" "n" "s" "U" "V" "D2" "E2" "h" >> assumption } }
qed

theorem cs_bytes: !k a n s xs f p r z c U V Q. (pnth xs k = Mu a n s \/ pnth xs k = Ro a n s) ==> ((!i. i < n ==> sq_at s i < 256) ==> tri f (cst p r z c (stars xs U V)) Q) ==> tri f (cst p r z c (stars xs U V)) Q
proof
  intro
  apply cs_know "f" "p" "r" "z" "c" "stars xs U V" "Q" "!i. i < n ==> sq_at s i < 256" >> { assumption | { intro; apply stars_bytes "xs" "k" "a" "n" "s" "U" "V" "D" "E" "h" >> assumption } }
qed

theorem flag_two: !a b. (WADD (if a then 1 else 0) (if b then 1 else 0) = 2) <=> a /\ b
proof
  intro
  have e0 "WADD 0 0 = 0" { apply wadd_small >> arith [WORD_def] }
  have e1 "WADD 0 1 = 1" { apply wadd_small >> arith [WORD_def] }
  have e2 "WADD 1 0 = 1" { apply wadd_small >> arith [WORD_def] }
  have e3 "WADD 1 1 = 2" { apply wadd_small >> arith [WORD_def] }
  cases "a" { cases "b" { simp [e0, e1, e2, e3] } { simp [e0, e1, e2, e3] } } { cases "b" { simp [e0, e1, e2, e3] } { simp [e0, e1, e2, e3] } }
qed

theorem flag_none: !a b. (WADD (if a then 1 else 0) (if b then 1 else 0) = 0) <=> ~a /\ ~b
proof
  intro
  have e0 "WADD 0 0 = 0" { apply wadd_small >> arith [WORD_def] }
  have e1 "WADD 0 1 = 1" { apply wadd_small >> arith [WORD_def] }
  have e2 "WADD 1 0 = 1" { apply wadd_small >> arith [WORD_def] }
  have e3 "WADD 1 1 = 2" { apply wadd_small >> arith [WORD_def] }
  cases "a" { cases "b" { simp [e0, e1, e2, e3] } { simp [e0, e1, e2, e3] } } { cases "b" { simp [e0, e1, e2, e3] } { simp [e0, e1, e2, e3] } }
qed

theorem flag_inv: !b. (if b then 0 else 1) = (if ~b then 1 else 0)
proof intro; cases "b" { simp [] } { simp [] } qed

theorem sq_put_fold: !s i v. sq_of (sq_len s) (\j. if j = i then v else sq_at s j) = sq_put s i v
proof intro; simp [sq_put_def] qed
