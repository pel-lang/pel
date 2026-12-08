define pel_copy_code = Cons (Movz 10 8) (Cons (Udiv 6 1 10) (Cons (Movz 4 0) (Cons (Cmp 4 6) (Cons (Bhs 20) (Cons (Ldrq 11 0 4) (Cons (Strq 11 2 4) (Cons (Addi 4 4 1) (Cons (Branch 18446744073709551596) (Cons (Mul 5 6 10) (Cons (Cmp 5 1) (Cons (Bhs 20) (Cons (Ldrb 11 0 5) (Cons (Strb 11 2 5) (Cons (Addi 5 5 1) (Cons (Branch 18446744073709551596) (Cons (Mov 0 1) (Cons Ret Nil)))))))))))))))));

theorem copy_word: !n (h:num -> num) (g:num -> num) a b j. (!x. g x < 256) ==> j < n ==> store n h a (load n g b) (a + j) = g (b + j)
proof
  apply num_induct
  { intro; arith }
  { intro; rewrite [store_def, load_def]
    have small "(g:num -> num) b < 256" { apply h2 }
    have m "MOD (g b + 256 * load n g (b + 1)) 256 = g b" { apply arith_mod "g b + 256 * load n g (b + 1)" "256" "load n g (b + 1)" "g b" { arith } { assumption } }
    have d "DIV (g b + 256 * load n g (b + 1)) 256 = load n g (b + 1)" { apply arith_div "g b + 256 * load n g (b + 1)" "256" "load n g (b + 1)" "g b" { arith } { assumption } }
    rewrite [m, d]
    cases "j < 1"
    { have aj "a + j = a" { arith }
      have bj "b + j = b" { arith }
      have o "store n (UPDATE h a (g b)) (a + 1) (load n g (b + 1)) a = UPDATE h a (g b) a" { apply store_outside; left; arith }
      rewrite [aj, bj, o, update_at] }
    { note ds diff_spec "j" "1"
      have je "j = 1 + DIFF j 1" { apply ds; arith }
      have aj "a + j = a + 1 + DIFF j 1" { arith }
      have bj "b + j = b + 1 + DIFF j 1" { arith }
      have t "store n (UPDATE h a (g b)) (a + 1) (load n g (b + 1)) (a + 1 + DIFF j 1) = g (b + 1 + DIFF j 1)" { apply h1 { assumption } { arith } }
      rewrite [aj, bj, t] } }
qed

theorem store_small: !n (h:num -> num) a v. (!p. h p < 256) ==> !p. store n h a v p < 256
proof
  apply num_induct
  { intro; rewrite [store_def]; apply h1 }
  { intro1; intro1; intro1; intro1; intro1; intro1; rewrite [store_def]
    obtain "?e. e = 0 /\ v = 256 * DIV v 256 + MOD v 256 /\ MOD v 256 < 256" { exists "0"; split { simp } { apply div_mod; simp } }
    apply h1; intro; cases "p = a"
    { simp [UPDATE_def]; assumption }
    { simp [UPDATE_def]; apply h2 } }
qed

theorem pel_copy_pro: !f R W q (r:num -> num) z c h (s_src:seq) (s_dst:seq) nf vf.
  installed pel_copy_code f q /\
  q + 72 < WORD /\
  (!y. r y < WORD) /\
  (!p. h p < 256) /\
  r 0 + r 1 < WORD /\
  (!i. i < r 1 ==> R (r 0 + i) /\ h (r 0 + i) = sq_at s_src i) /\
  r 2 + r 3 < WORD /\
  (!i. i < r 3 ==> R (r 2 + i) /\ h (r 2 + i) = sq_at s_dst i) /\
  (!i. i < r 3 ==> W (r 2 + i)) /\
  sq_len s_src = r 1 /\
  sq_len s_dst = r 3 /\
  (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\
  pel_copy_requires s_src s_dst ==>
  ?u. reaches f R W (Mach r z c q h nf vf) u /\ (at u (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ pel_copy_ensures s_src s_dst (sq_of (r 3) (\i. h1 (r 2 + i))) (k 0)))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed pel_copy_code f q" { assumption }
  unfold_at t [pel_copy_code_def, installed_def, add_assoc]
  have rq "pel_copy_requires s_src s_dst" { assumption }
  unfold_at rq [pel_copy_requires_def]
  have rin0 "!i. i < r 1 ==> h (r 0 + i) = sq_at s_src i" { intro; auto }
  obtain "?e. e = 0 /\ r 1 = 8 * DIV (r 1) 8 + MOD (r 1) 8 /\ MOD (r 1) 8 < 8" { exists "0"; split { simp } { apply div_mod; simp } }
  have dv1 "8 * DIV (r 1) 8 <= r 1" { arith }
  have dv2 "r 1 < 8 * DIV (r 1) 8 + 8" { arith }
  have mk0 "0 = 0" { arith }
  at_state {
  have lt2 "!t. at t (\k z1 c1 p1 h1. p1 = q + 40 /\ k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\ k 30 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ k 5 <= r 1 /\ (!x. x < k 5 ==> h1 (r 2 + x) = sq_at s_src x)) ==> ?u. reaches f R W t u /\ (($G) u)"
    { apply mloop "f" "R" "W" "\u. at u (\k z1 c1 p1 h1. p1 = q + 40 /\ k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\ k 30 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ k 5 <= r 1 /\ (!x. x < k 5 ==> h1 (r 2 + x) = sq_at s_src x))" "\u. DIFF (r 1) ((regs u) 5)" "$G"
      apply at_all
      intro_as "k2" "zz2" "cc2" "pp2" "h2" "nf2" "vf2"
      intro_role inv2x
      rewrite [inv2x_0]
      repeat { unfold [regs_def] }
      repeat { unfold [mheap_def] }
      have rd "!i. i < r 1 ==> h2 (r 0 + i) = sq_at s_src i" { apply frame_read "h2" "h" "r 2" "r 3" "r 0" "r 1" "sq_at s_src" >> { assumption | { intro; auto } | auto } }
      run_to "q + 40" "q + 64" [] >> {
        { at_pc "q + 40"; at_state { words []; apply reach_here; right; simp [at_def, regs_def, mheap_def, update_same]
          have lim "k2 5 < r 3" { arith }
          have sb "h2 (r 0 + k2 5) = sq_at s_src (k2 5)" { apply rd; arith }
          have sc "sq_at s_src (k2 5) < 256" { have e "h (r 0 + k2 5) = sq_at s_src (k2 5)" { apply rin0; arith }; have s "h (r 0 + k2 5) < 256" { apply pre_3 }; arith }
          have sm "MOD (sq_at s_src (k2 5)) 256 = sq_at s_src (k2 5)" { apply arith_mod "sq_at s_src (k2 5)" "256" "0" "sq_at s_src (k2 5)" { arith } { assumption } }
          conjs >> {
            { repeat { apply upd_low { arith } }; assumption }
          | { apply upd_inside >> { assumption | arith } }
          | arith
          | { intro; cases "x < k2 5"
              { have ne "~(r 2 + x = r 2 + k2 5)" { intro; arith }
                have o "UPDATE h2 (r 2 + k2 5) (MOD (h2 (r 0 + k2 5)) 256) (r 2 + x) = h2 (r 2 + x)" { apply update_same; assumption }
                have i8 "!x. x < k2 5 ==> h2 (r 2 + x) = sq_at s_src x" { assumption }
                rewrite [o]; apply i8; assumption }
              { have e "x = k2 5" { arith }
                rewrite [e, update_at, sb, sm] } }
          | { apply diff_down; arith } } } }
      | { at_pc "q + 64"; at_state { words []; run_to "r 30" [] >> { at_pc "r 30"; apply reach_here; left; simp [at_def, UPDATE_def, pel_copy_ensures_def]; split
          { intro; have ne "~(y = 0)" { intro; arith }; simp [ne] }
          { intro; auto } } } } } }
  have wm "WMUL (DIV (r 1) 8) 8 = 8 * DIV (r 1) 8" { unfold [WMUL_def]; have s "r 1 < WORD" { apply pre_2 }; apply arith_mod "DIV (r 1) 8 * 8" "WORD" "0" "8 * DIV (r 1) 8" { arith } { arith } }
  have lt1 "!t. at t (\k z1 c1 p1 h1. p1 = q + 12 /\ k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\ k 6 = DIV (r 1) 8 /\ k 10 = 8 /\ k 30 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ (!p. h1 p < 256) /\ k 4 <= DIV (r 1) 8 /\ (!x. x < 8 * k 4 ==> h1 (r 2 + x) = sq_at s_src x)) ==> ?u. reaches f R W t u /\ at u (\k z1 c1 p1 h1. p1 = q + 40 /\ k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\ k 30 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ k 5 <= r 1 /\ (!x. x < k 5 ==> h1 (r 2 + x) = sq_at s_src x))"
    { apply mloop "f" "R" "W" "\u. at u (\k z1 c1 p1 h1. p1 = q + 12 /\ k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\ k 6 = DIV (r 1) 8 /\ k 10 = 8 /\ k 30 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ (!p. h1 p < 256) /\ k 4 <= DIV (r 1) 8 /\ (!x. x < 8 * k 4 ==> h1 (r 2 + x) = sq_at s_src x))" "\u. DIFF (DIV (r 1) 8) ((regs u) 4)" "\u. at u (\k z1 c1 p1 h1. p1 = q + 40 /\ k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\ k 30 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ k 5 <= r 1 /\ (!x. x < k 5 ==> h1 (r 2 + x) = sq_at s_src x))"
      apply at_all
      intro_as "k2" "zz2" "cc2" "pp2" "h2" "nf2" "vf2"
      intro_role inv1x
      rewrite [inv1x_0]
      repeat { unfold [regs_def] }
      repeat { unfold [mheap_def] }
      have rd "!i. i < r 1 ==> h2 (r 0 + i) = sq_at s_src i" { apply frame_read "h2" "h" "r 2" "r 3" "r 0" "r 1" "sq_at s_src" >> { assumption | { intro; auto } | auto } }
      run_to "q + 20" "q + 36" [] >> {
        { at_pc "q + 20"; at_state { words []
          have b1 "8 * k2 4 + 8 <= r 1" { arith }
          have b3 "8 * k2 4 + 8 <= r 3" { arith }
          have rr "!j. j < 8 ==> R (r 0 + 8 * k2 4 + j)" { intro; have e "r 0 + 8 * k2 4 + j = r 0 + (8 * k2 4 + j)" { arith }; rewrite [e]; have lj "8 * k2 4 + j < r 1" { arith }; auto }
          have ww "!j. j < 8 ==> W (r 2 + 8 * k2 4 + j)" { intro; have e "r 2 + 8 * k2 4 + j = r 2 + (8 * k2 4 + j)" { arith }; rewrite [e]; apply pre_8; arith }
          run_to "q + 12" [] >> { at_pc "q + 12"; at_state { words []; apply reach_here; right; simp [at_def, regs_def, mheap_def, update_same]
            conjs >> {
              { repeat { apply upd_low { arith } }; assumption }
            | { intro; have o "store 8 h2 (r 2 + 8 * k2 4) (load 8 h2 (r 0 + 8 * k2 4)) p = h2 p" { apply store_outside; cases "p < r 2" { left; arith } { have nb "~(p < r 2 + r 3)" { intro; have x "r 2 <= p /\ p < r 2 + r 3" { split >> arith }; absurd }; right; arith } }; rewrite [o]; apply inv1x_8; assumption }
            | { apply store_small; assumption }
            | arith
            | { intro; cases "x < 8 * k2 4"
                { have o "store 8 h2 (r 2 + 8 * k2 4) (load 8 h2 (r 0 + 8 * k2 4)) (r 2 + x) = h2 (r 2 + x)" { apply store_outside; left; arith }
                  rewrite [o]; apply inv1x_11; assumption }
                { note ds diff_spec "x" "8 * k2 4"
                  obtain "?j. x = 8 * k2 4 + j" { exists "DIFF x (8 * k2 4)"; apply ds; arith }
                  have xe "x = 8 * k2 4 + j" { assumption }
                  have cw "store 8 h2 (r 2 + 8 * k2 4) (load 8 h2 (r 0 + 8 * k2 4)) (r 2 + 8 * k2 4 + j) = h2 (r 0 + 8 * k2 4 + j)" { apply copy_word { assumption } { arith } }
                  have a1 "r 2 + (8 * k2 4 + j) = r 2 + 8 * k2 4 + j" { arith }
                  have a0 "r 0 + 8 * k2 4 + j = r 0 + (8 * k2 4 + j)" { arith }
                  rewrite [xe, a1, cw, a0]; apply rd; arith } }
            | { apply diff_down; arith } } } } } }
      | { at_pc "q + 36"; at_state { words []; run_to "q + 40" [] >> { at_pc "q + 40"; at_state { words []; apply reach_here; left; simp [at_def, regs_def, mheap_def, update_same, inv1x_4, inv1x_5, wm]
          conjs >> {
            { repeat { apply upd_low { arith } }; assumption }
          | assumption
          | arith
          | { intro; have e "k2 4 = DIV (r 1) 8" { arith }; apply inv1x_11; arith } } } } } } } }
  run_to "q + 12" [] >> { at_pc "q + 12"; at_state { words []
    obtain "?w. reaches f R W (Mach $R $Z $C $P $H $N $V) w /\ at w (\k z1 c1 p1 h1. p1 = q + 40 /\ k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\ k 30 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ k 5 <= r 1 /\ (!x. x < k 5 ==> h1 (r 2 + x) = sq_at s_src x))" { apply lt1; simp [at_def, UPDATE_def, WDIV_def]
      conjs >> { assumption | arith | { intro; arith } | { intro; apply pre_3 } | auto } }
    have g2 "at w (\k z1 c1 p1 h1. p1 = q + 40 /\ k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\ k 30 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ k 5 <= r 1 /\ (!x. x < k 5 ==> h1 (r 2 + x) = sq_at s_src x))" { assumption }
    obtain "?w2. reaches f R W w w2 /\ at w2 (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ pel_copy_ensures s_src s_dst (sq_of (r 3) (\i. h1 (r 2 + i))) (k 0))" { apply lt2; assumption }
    have tr "reaches f R W (Mach $R $Z $C $P $H $N $V) w2" { apply reaches_trans "f" "R" "W" "Mach $R $Z $C $P $H $N $V" "w" { assumption } { assumption } }
    exists "w2"; split { assumption } { assumption } } }
  }
qed

theorem pel_copy_runs: !f R W q (r:num -> num) z c h (s_src:seq) (s_dst:seq) nf vf.
  installed pel_copy_code f q /\
  q + 72 < WORD /\
  (!y. r y < WORD) /\
  (!p. h p < 256) /\
  r 0 + r 1 < WORD /\
  (!i. i < r 1 ==> R (r 0 + i) /\ h (r 0 + i) = sq_at s_src i) /\
  r 2 + r 3 < WORD /\
  (!i. i < r 3 ==> R (r 2 + i) /\ h (r 2 + i) = sq_at s_dst i) /\
  (!i. i < r 3 ==> W (r 2 + i)) /\
  sq_len s_src = r 1 /\
  sq_len s_dst = r 3 /\
  (!i j. i < r 3 ==> j < r 1 ==> ~(r 2 + i = r 0 + j)) /\
  pel_copy_requires s_src s_dst ==>
  ?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\ p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ pel_copy_ensures s_src s_dst (sq_of (r 3) (\i. h1 (r 2 + i))) (k 0)
proof
  intro
  obtain "?u. reaches f R W (Mach r z c q h nf vf) u /\ (at u (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ pel_copy_ensures s_src s_dst (sq_of (r 3) (\i. h1 (r 2 + i))) (k 0)))" { apply pel_copy_pro "f" "R" "W" "q" "r" "z" "c" "h" "s_src" "s_dst" "nf" "vf" >> assumption }
  have all "?w. reaches f R W (Mach r z c q h nf vf) w /\ at w (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ pel_copy_ensures s_src s_dst (sq_of (r 3) (\i. h1 (r 2 + i))) (k 0))"
    { cases "at u (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ pel_copy_ensures s_src s_dst (sq_of (r 3) (\i. h1 (r 2 + i))) (k 0))"
      { exists "u"; split >> assumption }
      { meson } }
  obtain "?w. reaches f R W (Mach r z c q h nf vf) w /\ at w (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ pel_copy_ensures s_src s_dst (sq_of (r 3) (\i. h1 (r 2 + i))) (k 0))" { assumption }
  apply at_reach "f" "R" "W" "Mach r z c q h nf vf" "w" >> assumption
qed

theorem pel_copy_contract: !f q n. installed pel_copy_code f q /\ q + pel_copy_size < WORD ==>
  meets f q n pel_copy_writes pel_copy_spec
proof
  intro
  have sz "q + 72 < WORD" { have a "q + pel_copy_size < WORD" { assumption }; unfold_at a [pel_copy_size_def]; assumption }
  unfold [meets_def]
  intro
  have fn "fine r h" { assumption }
  unfold_at fn [fine_def]
  have sp "pel_copy_spec (safe R r n) (safe W r n) r h Q" { assumption }
  unfold_at sp [pel_copy_spec_def, pel_copy_call_def, contract_def, contract_sq_def, contract_sqn_def, reads_def, readq_def, safe_def]
  have cq "!w v. pel_copy_ensures s_src s_dst w v ==> (!h1. sq_len w = r 3 /\ (!i. i < r 3 ==> h1 (r 2 + i) = sq_at w i) ==> (Q:num -> (num -> num) -> bool) v h1)" { assumption }
  obtain "?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\ p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 2 <= p /\ p < r 2 + r 3) ==> h1 p = h p) /\ pel_copy_ensures s_src s_dst (sq_of (r 3) (\i. h1 (r 2 + i))) (k 0)"
    { apply pel_copy_runs "f" "R" "W" "q" "r" "z" "c" "h" "s_src" "s_dst" "nf" "vf" >> { assumption | auto } }
  exists "k" "z1" "c1" "h1" "nf1" "vf1"
  have pe "p1 = r 30" { assumption }
  conjs >> { { have e "r 30 = p1" { rewrite [pe] }; rewrite [e]; assumption }
    | { apply cq "sq_of (r 3) (\i. h1 (r 2 + i))" >> { assumption | { apply sq_len_of } | { intro; simp [] } } }
    | { unfold [abi_def]; intro1; intro; auto }
    | { intro1; intro
        have nw "~(r 2 <= p /\ p < r 2 + r 3)"
          { intro
            have ow "pel_copy_writes r p"
              { unfold [pel_copy_writes_def]; apply owned_take "(UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared)" "lens r" "r" "2" "p" >> { simp [UPDATE_def] | { simp [lens_def]; arith } | arith } }
            absurd }
        auto } }
qed
