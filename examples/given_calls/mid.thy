define pel_mid_code = Cons (Subsp 112) (Cons (Strx 19 0) (Cons (Strx 20 8) (Cons (Strx 21 16) (Cons (Strx 22 24) (Cons (Strx 29 32) (Cons (Strx 30 40) (Cons (Adr 29 132) (Cons (Spadd 5 96) (Cons (Movz 6 8) (Cons (Movz 4 1) (Cons (Movz 10 8) (Cons (Subi 8 10 0) (Cons (Mov 19 0) (Cons (Mov 20 1) (Cons (Mov 21 2) (Cons (Mov 22 3) (Cons (Mov 0 5) (Cons (Mov 1 8) (Cons (Mov 7 4) (Cons (Blr 29) (Cons (Mov 10 0) (Cons (Mov 0 19) (Cons (Mov 1 20) (Cons (Mov 2 21) (Cons (Mov 3 22) (Cons (Mov 7 10) (Cons (Movz 4 0) (Cons (Mov 7 4) (Cons (Blr 29) (Cons (Mov 4 0) (Cons (Mov 0 4) (Cons (Ldrx 19 0) (Cons (Ldrx 20 8) (Cons (Ldrx 21 16) (Cons (Ldrx 22 24) (Cons (Ldrx 29 32) (Cons (Ldrx 30 40) (Cons (Addsp 112) (Cons Ret (Nil))))))))))))))))))))))))))))))))))))))));

define pel_mid_inner = Cons (Spadd 5 96) (Cons (Movz 6 8) (Cons (Movz 4 1) (Cons (Movz 10 8) (Cons (Subi 8 10 0) (Cons (Mov 19 0) (Cons (Mov 20 1) (Cons (Mov 21 2) (Cons (Mov 22 3) (Cons (Mov 0 5) (Cons (Mov 1 8) (Cons (Mov 7 4) (Cons (Blr 29) (Cons (Mov 10 0) (Cons (Mov 0 19) (Cons (Mov 1 20) (Cons (Mov 2 21) (Cons (Mov 3 22) (Cons (Mov 7 10) (Cons (Movz 4 0) (Cons (Mov 7 4) (Cons (Blr 29) (Cons (Mov 4 0) Nil))))))))))))))))))))));

define pel_mid_frame = (Spill 19 (Spill 20 (Spill 21 (Spill 22 (Spill 29 (Spill 30 Kept))))));

theorem pel_mid_shape: pel_mid_code = (gfunc pel_mid_frame pel_mid_inner 4 16)
proof
  unfold [pel_mid_code_def, gfunc_def, pel_mid_inner_def]
  simp [pel_mid_frame_def, clen_def, slen_def]
qed

theorem pel_mid_inner_size: size pel_mid_inner = 92
proof simp [pel_mid_inner_def, size_def] qed

theorem pel_mid_contract: !f q n. (!p. tame (f p)) /\ installed pel_mid_code f q /\ q + pel_mid_size < WORD /\
  meets f (q + pel_mid_size) n (pickm pel_copy_writes pel_mark_writes) (pick pel_copy_spec pel_mark_spec) ==> meets f q (n + 96 + 16) pel_mid_writes pel_mid_spec
proof
  intro
  have ic "installed (gfunc pel_mid_frame pel_mid_inner 4 16) f q" { have x "installed pel_mid_code f q" { assumption }; unfold_at x [pel_mid_shape]; assumption }
  have sz "pel_mid_size = size (gfunc pel_mid_frame pel_mid_inner 4 16)" { unfold [pel_mid_size_def, gfunc_size, pel_mid_inner_size, pel_mid_frame_def]; simp [clen_def] }
  have mz "meets f (q + size (gfunc pel_mid_frame pel_mid_inner 4 16)) n (pickm pel_copy_writes pel_mark_writes) (pick pel_copy_spec pel_mark_spec)" { have m "meets f (q + pel_mid_size) n (pickm pel_copy_writes pel_mark_writes) (pick pel_copy_spec pel_mark_spec)" { assumption }; unfold_at m [sz]; assumption }
  unfold [pel_mid_writes_def]
  apply func_frame_g "pel_mid_frame" "24" "f" "q" "n" "n + 96 + 16" "pel_mid_inner" "(UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared)" "4" "pel_mid_spec" "16"
  { simp [pel_mid_frame_def, clen_def] }
  { simp [pel_mid_frame_def, slen_def] }
  { simp [pel_mid_frame_def, has_def] }
  { simp [pel_mid_frame_def, has_def] }
  { simp [pel_mid_frame_def, has_def] }
  { simp [pel_mid_frame_def, has_def] }
  { simp }
  { simp }
  { assumption }
  { assumption }
  { have a "q + pel_mid_size < WORD" { assumption }; unfold_at a [sz]; assumption }
  { intro1; intro1; intro1; intro1; intro1; intro
    have sp "pel_mid_spec U V r h Q" { assumption }
    unfold_at sp [pel_mid_spec_def]
    obtain "?i. i < lens r 2 /\ q' = r 2 + i" { apply owned_only "(UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared)" "lens r" "r" "q'" "2" >> { assumption | { apply only_add; apply only_one } | apply only_one } }
    have li "i < lens r 2" { assumption }
    unfold_at li [lens_def]
    have e "q' = r 2 + i" { assumption }
    have vv "!i. i < r 3 ==> (V:num -> bool) (r 2 + i)" { assumption }
    rewrite [e]; apply vv; assumption }
  { intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro
    have hs "pel_mid_spec (safe R r (n + 96 + 16)) (safe W r (n + 96 + 16)) r h Q" { assumption }
    unfold_at hs [pel_mid_spec_def, pel_mid_call_def, contract_def, contract_sq_def, contract_sqn_def, pel_mid_requires_def, reads_def, readq_def, safe_def]
    have ins "installed pel_mid_inner f (q + 4 + 24 + 4)" { assumption }
    unfold_at ins [pel_mid_inner_def, installed_def, add_assoc]
    have bnd "q + 124 < WORD" { have b "q + 4 + 24 + 4 + size pel_mid_inner < WORD" { assumption }; unfold_at b [pel_mid_inner_size]; arith }
    have fk "fine (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16))) (pushed pel_mid_frame 0 (UPDATE r 31 sp) h)" { assumption }
    have rinbtop "!a. (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) a < 256" { intro; apply byte_small "(UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16)))"; assumption }
    have sk "stack R W (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16))) n" { assumption }
    have ox "!x. x < sp \/ sp + 96 <= x ==> (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) x = h x" { assumption }
    have cq "!w v. pel_mid_ensures s_src s_dst w v ==> (!h1. sq_len w = r 3 /\ (!i. i < r 3 ==> h1 (r 2 + i) = sq_at w i) ==> (Q:num -> (num -> num) -> bool) v h1)" { assumption }
    have ar0 "!x. sp + 96 <= x /\ x < sp + 96 + 16 ==> (R:num -> bool) x /\ (W:num -> bool) x" { assumption }
    have arr0 "!x. sp + 96 <= x /\ x < sp + 96 + 16 ==> (R:num -> bool) x" { focus [ar]; auto 50 [] }
    have arw0 "!x. sp + 96 <= x /\ x < sp + 96 + 16 ==> (W:num -> bool) x" { focus [ar]; auto 50 [] }
    have fr0 "fine r h" { assumption }
    have wd0 "!y. r y < WORD" { unfold_at fr0 [fine_def]; assumption }
    note top0 wd0 "31"
    have wsp96 "WADD sp 96 = sp + 96" { apply wadd_small { arith } { arith } }
    have mm0 "!i. i < r 1 ==> ((R:num -> bool) (r 0 + i) /\ ~(r 31 <= r 0 + i + (n + 96 + 16) /\ r 0 + i < r 31)) /\ h (r 0 + i) = (sq_at s_src) i" { assumption }
    have lens0 "lens r 0 = r 1" { simp [lens_def] }
    have rr0 "!i. i < r 1 ==> (R:num -> bool) (r 0 + i)" { intro; use mm0 "i"; assumption }
    have ok0 "!i. i < r 1 ==> ~(sp <= r 0 + i + n /\ r 0 + i < sp)"
      { intro1; intro; intro
        use mm0 "i"
        have no "~(r 31 <= r 0 + i + (n + 96 + 16) /\ r 0 + i < r 31)" { assumption }
        have yes "r 31 <= r 0 + i + (n + 96 + 16) /\ r 0 + i < r 31" { split >> arith }
        absurd }
    have rrx0 "!x. r 0 <= x /\ x < r 0 + r 1 ==> (R:num -> bool) x"
      { intro; have e0 "x = r 0 + DIFF x (r 0)" { apply diff_spec; assumption }
        obtain "?i. i < r 1 /\ x = r 0 + i" { exists "DIFF x (r 0)"; split >> { arith | assumption } }
        { { have e "x = r 0 + i" { assumption }; rewrite [e]; apply rr0; assumption } | { apply rr0; assumption } } }
    have okx0 "!x. r 0 <= x /\ x < r 0 + r 1 ==> ~(sp <= x + n /\ x < sp)"
      { intro1; intro; intro; have e0 "x = r 0 + DIFF x (r 0)" { apply diff_spec; assumption }
        obtain "?i. i < r 1 /\ x = r 0 + i" { exists "DIFF x (r 0)"; split >> { arith | assumption } }
        use ok0 "i"
        have yes "sp <= r 0 + i + n /\ r 0 + i < sp" { split >> arith }
        absurd }
    have rin0 "!i. i < r 1 ==> (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) (r 0 + i) = (sq_at s_src) i"
      { intro
        use mm0 "i"
        have no "~(r 31 <= r 0 + i + (n + 96 + 16) /\ r 0 + i < r 31)" { assumption }
        have e1 "(pushed pel_mid_frame 0 (UPDATE r 31 sp) h) (r 0 + i) = h (r 0 + i)"
          { apply ox; cases "r 0 + i < sp" { left; assumption } { right; cases "sp + 96 <= r 0 + i" { assumption } { have yes "r 31 <= r 0 + i + (n + 96 + 16) /\ r 0 + i < r 31" { split >> arith }; absurd } } }
        rewrite [e1]; assumption }
    have dj0 "!j. j < r 1 ==> ~(sp + 96 <= r 0 + j /\ r 0 + j < sp + 96 + 16)"
      { intro1; intro; intro; use mm0 "j"
        have no "~(r 31 <= r 0 + j + (n + 96 + 16) /\ r 0 + j < r 31)" { assumption }
        have yes "r 31 <= r 0 + j + (n + 96 + 16) /\ r 0 + j < r 31" { split >> arith }
        absurd }
    have djx0 "!x. r 0 <= x /\ x < r 0 + r 1 ==> ~(sp + 96 <= x /\ x < sp + 96 + 16)"
      { intro1; intro; intro; have e0 "x = r 0 + DIFF x (r 0)" { apply diff_spec; assumption }
        obtain "?i. i < r 1 /\ x = r 0 + i" { exists "DIFF x (r 0)"; split >> { arith | assumption } }
        use dj0 "i"
        have yes "sp + 96 <= r 0 + i /\ r 0 + i < sp + 96 + 16" { split >> arith }
        absurd }
    have mm2 "!i. i < r 3 ==> ((R:num -> bool) (r 2 + i) /\ ~(r 31 <= r 2 + i + (n + 96 + 16) /\ r 2 + i < r 31)) /\ h (r 2 + i) = (sq_at s_dst) i" { assumption }
    have lens2 "lens r 2 = r 3" { simp [lens_def] }
    have rr2 "!i. i < r 3 ==> (R:num -> bool) (r 2 + i)" { intro; use mm2 "i"; assumption }
    have ok2 "!i. i < r 3 ==> ~(sp <= r 2 + i + n /\ r 2 + i < sp)"
      { intro1; intro; intro
        use mm2 "i"
        have no "~(r 31 <= r 2 + i + (n + 96 + 16) /\ r 2 + i < r 31)" { assumption }
        have yes "r 31 <= r 2 + i + (n + 96 + 16) /\ r 2 + i < r 31" { split >> arith }
        absurd }
    have rrx2 "!x. r 2 <= x /\ x < r 2 + r 3 ==> (R:num -> bool) x"
      { intro; have e0 "x = r 2 + DIFF x (r 2)" { apply diff_spec; assumption }
        obtain "?i. i < r 3 /\ x = r 2 + i" { exists "DIFF x (r 2)"; split >> { arith | assumption } }
        { { have e "x = r 2 + i" { assumption }; rewrite [e]; apply rr2; assumption } | { apply rr2; assumption } } }
    have okx2 "!x. r 2 <= x /\ x < r 2 + r 3 ==> ~(sp <= x + n /\ x < sp)"
      { intro1; intro; intro; have e0 "x = r 2 + DIFF x (r 2)" { apply diff_spec; assumption }
        obtain "?i. i < r 3 /\ x = r 2 + i" { exists "DIFF x (r 2)"; split >> { arith | assumption } }
        use ok2 "i"
        have yes "sp <= r 2 + i + n /\ r 2 + i < sp" { split >> arith }
        absurd }
    have rin2 "!i. i < r 3 ==> (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) (r 2 + i) = (sq_at s_dst) i"
      { intro
        use mm2 "i"
        have no "~(r 31 <= r 2 + i + (n + 96 + 16) /\ r 2 + i < r 31)" { assumption }
        have e1 "(pushed pel_mid_frame 0 (UPDATE r 31 sp) h) (r 2 + i) = h (r 2 + i)"
          { apply ox; cases "r 2 + i < sp" { left; assumption } { right; cases "sp + 96 <= r 2 + i" { assumption } { have yes "r 31 <= r 2 + i + (n + 96 + 16) /\ r 2 + i < r 31" { split >> arith }; absurd } } }
        rewrite [e1]; assumption }
    have dj2 "!j. j < r 3 ==> ~(sp + 96 <= r 2 + j /\ r 2 + j < sp + 96 + 16)"
      { intro1; intro; intro; use mm2 "j"
        have no "~(r 31 <= r 2 + j + (n + 96 + 16) /\ r 2 + j < r 31)" { assumption }
        have yes "r 31 <= r 2 + j + (n + 96 + 16) /\ r 2 + j < r 31" { split >> arith }
        absurd }
    have djx2 "!x. r 2 <= x /\ x < r 2 + r 3 ==> ~(sp + 96 <= x /\ x < sp + 96 + 16)"
      { intro1; intro; intro; have e0 "x = r 2 + DIFF x (r 2)" { apply diff_spec; assumption }
        obtain "?i. i < r 3 /\ x = r 2 + i" { exists "DIFF x (r 2)"; split >> { arith | assumption } }
        use dj2 "i"
        have yes "sp + 96 <= r 2 + i /\ r 2 + i < sp + 96 + 16" { split >> arith }
        absurd }
    have ww2 "!i. i < r 3 ==> (W:num -> bool) (r 2 + i)" { intro; have m "!i. i < r 3 ==> (W:num -> bool) (r 2 + i) /\ ~(r 31 <= r 2 + i + (n + 96 + 16) /\ r 2 + i < r 31)" { assumption }; use m "i"; assumption }
    have wwx2 "!x. r 2 <= x /\ x < r 2 + r 3 ==> (W:num -> bool) x"
      { intro; have e0 "x = r 2 + DIFF x (r 2)" { apply diff_spec; assumption }
        obtain "?i. i < r 3 /\ x = r 2 + i" { exists "DIFF x (r 2)"; split >> { arith | assumption } }
        { { have e "x = r 2 + i" { assumption }; rewrite [e]; apply ww2; assumption } | { apply ww2; assumption } } }
    have rr5 "!i. i < 8 ==> (R:num -> bool) (sp + 96 + i)"
      { intro; have a1 "sp + 96 <= sp + 96 + i" { arith }; have a2 "sp + 96 + i < sp + 96 + 16" { arith }; use ar0 "sp + 96 + i"; assumption }
    have ww5 "!i. i < 8 ==> (W:num -> bool) (sp + 96 + i)"
      { intro; have a1 "sp + 96 <= sp + 96 + i" { arith }; have a2 "sp + 96 + i < sp + 96 + 16" { arith }; use ar0 "sp + 96 + i"; assumption }
    have ok5 "!i. i < 8 ==> ~(sp <= sp + 96 + i + n /\ sp + 96 + i < sp)" { intro; intro; arith }
    have rrx5 "!x. sp + 96 <= x /\ x < sp + 96 + 8 ==> (R:num -> bool) x"
      { intro; have a1 "sp + 96 <= x" { arith }; have a2 "x < sp + 96 + 16" { arith }; use ar0 "x"; assumption }
    have wwx5 "!x. sp + 96 <= x /\ x < sp + 96 + 8 ==> (W:num -> bool) x"
      { intro; have a1 "sp + 96 <= x" { arith }; have a2 "x < sp + 96 + 16" { arith }; use ar0 "x"; assumption }
    have okx5 "!x. sp + 96 <= x /\ x < sp + 96 + 8 ==> ~(sp <= x + n /\ x < sp)" { intro; intro; arith }
    have rin5 "!i. i < 8 ==> (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) (sp + 96 + i) = (\i. h (sp + 96 + i)) i"
      { intro; have e1 "(pushed pel_mid_frame 0 (UPDATE r 31 sp) h) (sp + 96 + i) = h (sp + 96 + i)" { apply ox; right; arith }; rewrite [e1]; simp [] }
    have ap5_0 "!i j. i < 8 ==> j < r 1 ==> ~(sp + 96 + i = r 0 + j)"
      { intro1; intro1; intro; intro; use mm0 "j"
        have no "~(r 31 <= r 0 + j + (n + 96 + 16) /\ r 0 + j < r 31)" { assumption }
        have yes "r 31 <= r 0 + j + (n + 96 + 16) /\ r 0 + j < r 31" { split >> arith }
        absurd }
    have pa0_5 "!j i. j < r 1 ==> i < 8 ==> ~(r 0 + j = sp + 96 + i)"
      { intro1; intro1; intro; intro; use mm0 "j"
        have no "~(r 31 <= r 0 + j + (n + 96 + 16) /\ r 0 + j < r 31)" { assumption }
        have yes "r 31 <= r 0 + j + (n + 96 + 16) /\ r 0 + j < r 31" { split >> arith }
        absurd }
    have ap5_2 "!i j. i < 8 ==> j < r 3 ==> ~(sp + 96 + i = r 2 + j)"
      { intro1; intro1; intro; intro; use mm2 "j"
        have no "~(r 31 <= r 2 + j + (n + 96 + 16) /\ r 2 + j < r 31)" { assumption }
        have yes "r 31 <= r 2 + j + (n + 96 + 16) /\ r 2 + j < r 31" { split >> arith }
        absurd }
    have pa2_5 "!j i. j < r 3 ==> i < 8 ==> ~(r 2 + j = sp + 96 + i)"
      { intro1; intro1; intro; intro; use mm2 "j"
        have no "~(r 31 <= r 2 + j + (n + 96 + 16) /\ r 2 + j < r 31)" { assumption }
        have yes "r 31 <= r 2 + j + (n + 96 + 16) /\ r 2 + j < r 31" { split >> arith }
        absurd }
    obtain "?u. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16))) z c (q + 4 + 24 + 4) (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) nf vf) u /\ at u (\k z1 c1 p1 h1. p1 = q + 124 /\ Q (k 4) h1 /\ (!y. outs pel_mid_frame y ==> k y = (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16))) y) /\ (!x. ~(sp <= x + n /\ x < sp) /\ ~(owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x \/ (sp + 96 <= x /\ x < sp + 96 + 16)) ==> h1 x = (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) x))"
      { have pc0 "q + 4 + 24 + 4 = q + 32" { arith }
        rewrite [pc0]
        run_to "q + 52" [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] >> {
        { at_pc "q + 52"; at_state {
      words [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def]
      apply call_into "pel_mid_frame" "f" "R" "W" "n" "(pickm pel_copy_writes pel_mark_writes)" "(pick pel_copy_spec pel_mark_spec)" "(Move 19 0 (Move 20 1 (Move 21 2 (Move 22 3 (Move 0 5 (Move 1 8 (Move 7 4 Stay)))))))" "(Move 10 0 (Move 0 19 (Move 1 20 (Move 2 21 (Move 3 22 (Move 7 10 Stay))))))" "(UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4)" "(\y. y = 0 \/ y = 1 \/ y = 2 \/ y = 3)" "7" "$R" "$Z" "$C" "$P" "$H" "\g v h2. ?w1. pel_mark_ensures (sq_of (g 1) (\i. (\i. h (sp + 96 + i)) (0 + i))) w1 v /\ sq_len w1 = g 1 /\ (!i. i < g 1 ==> h2 (g 0 + i) = sq_at w1 i)" "$G"
      { simp [mcode_def, UPDATE_def]; unfold [installed_def, add_assoc]; conjs >> assumption }
      { simp [mlen_def]; arith }
      { assumption }
      { repeat { assumption | apply fine_update | apply fine_byte | arith | apply div_word | {{ apply mod_byte }} | { unfold [WORD_def]; arith } | { unfold [WADD_def, WSUB_def, WMUL_def]; apply mod_less } | { apply byte_word "(UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16)))"; assumption } | { unfold [fine_def]; conjs >> assumption } | { focus [kw, wd, rinl]; decide } | { focus [kw, wd, rinl]; meson 4000 } | { focus [kw, wd, rinb]; auto 100 [WORD_def] } } }
      { apply stack_same "(UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16)))" >> { assumption | simp [update_at, update_same, wsp96] } }
      { have e "$R 29 = q + size (gfunc pel_mid_frame pel_mid_inner 4 16)" { simp [update_at, update_same, wsp96] }; rewrite [e]; assumption }
      { simp [tucked_def, has_def, pel_mid_frame_def] }
      { simp [tucked_def, has_def, pel_mid_frame_def] }
      { intro1; apply below_eight; conjs >> simp [moved_def, UPDATE_def] }
      { intro1; intro1; intro; split { simp [moved_def, UPDATE_def] } { apply below_ten; conjs >> simp [moved_def, UPDATE_def] } }
      { label "line 8: the requires of mark at this call" { intro_as "gz1"; intro
          have gj "!j. j < 8 ==> gz1 j = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) j)" { assumption }
          have t0 "gz1 0 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 0)" { apply gj; arith }
          have t1 "gz1 1 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 1)" { apply gj; arith }
          have t2 "gz1 2 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 2)" { apply gj; arith }
          have t3 "gz1 3 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 3)" { apply gj; arith }
          have t4 "gz1 4 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 4)" { apply gj; arith }
          have t5 "gz1 5 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 5)" { apply gj; arith }
          have t6 "gz1 6 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 6)" { apply gj; arith }
          have t7 "gz1 7 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 7)" { apply gj; arith }
          apply pick_at "0"
          { simp [t7, update_at, update_same] }
          unfold [pel_mark_spec_def, pel_mark_call_def, contract_sq_def, pel_mark_requires_def, reads_def, readq_def, safe_def]
          repeat { simp [update_at, update_same] }
          exists "(sq_of (gz1 1) (\i. (\i. h (sp + 96 + i)) (0 + i)))"
          simp [t0, t1, t2, t3, t4, t5, t6, t7, update_at, update_same]
          conjs >> { assumption | { intro_as "pk"; intro; conjs >> { { apply rr0; assumption } | { apply ok0; assumption } | { apply rr2; assumption } | { apply ok2; assumption } | { apply ww2; assumption } | { apply rr5; assumption } | { apply ok5; assumption } | { apply ww5; assumption } | { apply rin0; assumption } | { apply rin2; assumption } | { apply rin5; assumption } | { apply wwx5; arith } | { apply rrx5; arith } | { focus [dj]; auto 300 [] } | { apply okx5; arith } | { focus [rin5]; auto 300 [] } | { note cx rin5 "(0) + pk"; focus [cx, rinp]; auto 100 [] } | { note cx rin5 "(0) + pk"; simp_keep cx [update_at, update_same, wsp96]; focus [cx, rinp]; auto 100 [] } | assumption | simp [] | { simp []; { { apply rr0; assumption } | { apply ok0; assumption } | { apply rr2; assumption } | { apply ok2; assumption } | { apply ww2; assumption } | { apply rr5; assumption } | { apply ok5; assumption } | { apply ww5; assumption } | { apply rin0; assumption } | { apply rin2; assumption } | { apply rin5; assumption } | { apply wwx5; arith } | { apply rrx5; arith } | { focus [dj]; auto 300 [] } | { apply okx5; arith } | { focus [rin5]; auto 300 [] } | { note cx rin5 "(0) + pk"; focus [cx, rinp]; auto 100 [] } | { note cx rin5 "(0) + pk"; simp_keep cx [update_at, update_same, wsp96]; focus [cx, rinp]; auto 100 [] } | assumption } } } } | { intro; conjs >> { { apply rr0; assumption } | { apply ok0; assumption } | { apply rr2; assumption } | { apply ok2; assumption } | { apply ww2; assumption } | { apply rr5; assumption } | { apply ok5; assumption } | { apply ww5; assumption } | { apply rin0; assumption } | { apply rin2; assumption } | { apply rin5; assumption } | { apply wwx5; arith } | { apply rrx5; arith } | { focus [dj]; auto 300 [] } | { apply okx5; arith } | { focus [rin5]; auto 300 [] } | assumption | simp [] | { simp []; { { apply rr0; assumption } | { apply ok0; assumption } | { apply rr2; assumption } | { apply ok2; assumption } | { apply ww2; assumption } | { apply rr5; assumption } | { apply ok5; assumption } | { apply ww5; assumption } | { apply rin0; assumption } | { apply rin2; assumption } | { apply rin5; assumption } | { apply wwx5; arith } | { apply rrx5; arith } | { focus [dj]; auto 300 [] } | { apply okx5; arith } | { focus [rin5]; auto 300 [] } | assumption } } } } | { intro; assumption } | { intro; exists "w"; split >> { assumption | { intro; simp [] } | { intro; assumption } } } | arith | { unfold [WORD_def]; arith } | { { focus []; auto 300 [pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [iv]; auto 50 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [ap, as]; auto 300 [pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [ap, as, rin]; auto 300 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } } } } }
      { intro_as "k1" "z1" "c1" "h1" "g1"; intro
          have kr1 "!y. y < 10 /\ ~(y = 7) /\ (y = 0 \/ y = 1 \/ y = 2 \/ y = 3) ==> k1 y = $R y" { assumption }
          have kw1 "!y. k1 y < WORD" { have fk1 "fine k1 h1" { assumption }; unfold_at fk1 [fine_def]; { assumption | { intro; meson } } }
          have k0_1 "k1 0 = $R 0" { apply kr1 >> { arith | { simp [] } } }
          simp_keep k0_1 [update_at, update_same, wsp96]
          have k1_1 "k1 1 = $R 1" { apply kr1 >> { arith | { simp [] } } }
          simp_keep k1_1 [update_at, update_same, wsp96]
          have k2_1 "k1 2 = $R 2" { apply kr1 >> { arith | { simp [] } } }
          simp_keep k2_1 [update_at, update_same, wsp96]
          have k3_1 "k1 3 = $R 3" { apply kr1 >> { arith | { simp [] } } }
          simp_keep k3_1 [update_at, update_same, wsp96]
          have k29_1 "k1 29 = $R 29" { assumption }
          simp_keep k29_1 [update_at, update_same, wsp96]
          have k31_1 "k1 31 = $R 31" { assumption }
          simp_keep k31_1 [update_at, update_same, wsp96]
          have gj1 "!j. j < 8 ==> g1 j = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) j)" { assumption }
          have c0_1 "g1 0 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 0)" { apply gj1; arith }
          simp_keep c0_1 [update_at, update_same, wsp96]
          have c1_1 "g1 1 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 1)" { apply gj1; arith }
          simp_keep c1_1 [update_at, update_same, wsp96]
          have c2_1 "g1 2 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 2)" { apply gj1; arith }
          simp_keep c2_1 [update_at, update_same, wsp96]
          have c3_1 "g1 3 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 3)" { apply gj1; arith }
          simp_keep c3_1 [update_at, update_same, wsp96]
          have c4_1 "g1 4 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 4)" { apply gj1; arith }
          simp_keep c4_1 [update_at, update_same, wsp96]
          have c5_1 "g1 5 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 5)" { apply gj1; arith }
          simp_keep c5_1 [update_at, update_same, wsp96]
          have c6_1 "g1 6 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 6)" { apply gj1; arith }
          simp_keep c6_1 [update_at, update_same, wsp96]
          have c7_1 "g1 7 = $R ((UPDATE (UPDATE (UPDATE (\j. j) 0 5) 1 8) 7 4) 7)" { apply gj1; arith }
          simp_keep c7_1 [update_at, update_same, wsp96]
          have mo1 "moves_out pel_mid_frame n ((pickm pel_copy_writes pel_mark_writes) g1) $R $H k1 h1" { assumption }
          unfold_at mo1 [moves_out_def]
          have hm1 "!x. ~($R 31 <= x + n /\ x < $R 31) /\ ~(pickm pel_copy_writes pel_mark_writes) g1 x ==> h1 x = $H x" { assumption }
          simp_keep hm1 [update_at, update_same, wsp96]
          have kout1 "!y. outs pel_mid_frame y ==> k1 y = $R y" { assumption }
          have kb1 "!y. outs pel_mid_frame y ==> k1 y = (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16))) y" { apply outs_trans "$R" >> { { apply kout1 } | repeat { assumption | apply outs_refl | apply outs_upd | { apply outs_low; simp } } } }
          have qe1 "pel_mark_ensures (sq_of (g1 1) (\i. (\i. h (sp + 96 + i)) (0 + i))) w1 (k1 7)" { assumption | { conjs >> assumption } | { rewrite []; { assumption | { conjs >> assumption } } } | { simp []; { assumption | { conjs >> assumption } } } }
          simp_keep qe1 [c0_1, c1_1, c2_1, c3_1, c4_1, c5_1, c6_1, c7_1, update_at, update_same, wsp96]
          have hl1 "sq_len w1 = g1 1" { assumption }
          simp_keep hl1 [c0_1, c1_1, c2_1, c3_1, c4_1, c5_1, c6_1]
          have hw1 "!i. i < g1 1 ==> h1 (g1 0 + i) = sq_at w1 i" { assumption }
          simp_keep hw1 [c0_1, c1_1, c2_1, c3_1, c4_1, c5_1, c6_1]
          have pb1 "(sp + 96) <= g1 0 /\ g1 0 + g1 1 <= (sp + 96) + 8" { { split >> arith } | { focus [c0_1, c1_1, iv, ap, as]; auto 300 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } }
          have mem1 "!x. ~(sp <= x + n /\ x < sp) /\ ~(g1 0 <= x /\ x < g1 0 + g1 1) ==> h1 x = $H x"
            { intro1; intro
              apply hm1 { assumption }
              { intro
                have p0 "(pickm pel_copy_writes pel_mark_writes) g1 x" { assumption }
                have p1 "pel_mark_writes (UPDATE g1 7 0) x" { apply pickm_skip "pel_copy_writes" "pel_mark_writes" "g1" "x" "0" >> { { apply p0 } | assumption | { simp [c7_1] } } }
                have wr "pel_mark_writes (UPDATE g1 7 0) x" { apply p1 }
                unfold_at wr [pel_mark_writes_def]
                have ow1 "owned (UPDATE (\y. Dead) 0 Unique) (lens (UPDATE g1 7 0)) (UPDATE g1 7 0) x" { assumption }
                have rg "(UPDATE g1 7 0) 0 <= x /\ x < (UPDATE g1 7 0) 0 + (UPDATE g1 7 0) (0 + 1)" { apply owned_one; assumption }
                simp_keep rg [update_at, update_same]
                absurd } }
          have memo1 "!x. ~(sp <= x + n /\ x < sp) /\ ~(owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x \/ (sp + 96 <= x /\ x < sp + 96 + 16)) ==> h1 x = (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) x"
            { intro1; intro
              apply mem1 >> { assumption | { intro; have ow "owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x" { apply owned_take "(UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared)" "lens r" "r" "5" "x" >> { simp [UPDATE_def] | { rewrite [lens5]; arith } | arith } }; absurd } | { intro; have ow "owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x \/ (sp + 96 <= x /\ x < sp + 96 + 16)" { right; arith }; absurd } | { intro; have ow "owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x \/ (sp + 96 <= x /\ x < sp + 96 + 16)" { left; apply owned_take "(UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared)" "lens r" "r" "5" "x" >> { simp [UPDATE_def] | { rewrite [lens5]; arith } | arith } }; absurd } } }
          have rin0_1 "!i. i < r 1 ==> h1 (r 0 + i) = (sq_at s_src) i"
            { intro; have a "h1 (r 0 + i) = $H (r 0 + i)" { apply mem1 >> { { apply ok0; assumption } | { have dz "~((sp + 96) <= r 0 + i /\ r 0 + i < (sp + 96) + 8)" { apply disj_range "r 0" "r 1" "(sp + 96)" "8" >> assumption }; intro; have yes "(sp + 96) <= r 0 + i /\ r 0 + i < (sp + 96) + 8" { split >> arith }; absurd } | { intro; arith } | { intro; auto 100 [] } } }; rewrite [a]; apply rin0 ; assumption }
          have rin2_1 "!i. i < r 3 ==> h1 (r 2 + i) = (sq_at s_dst) i"
            { intro; have a "h1 (r 2 + i) = $H (r 2 + i)" { apply mem1 >> { { apply ok2; assumption } | { have dz "~((sp + 96) <= r 2 + i /\ r 2 + i < (sp + 96) + 8)" { apply disj_range "r 2" "r 3" "(sp + 96)" "8" >> assumption }; intro; have yes "(sp + 96) <= r 2 + i /\ r 2 + i < (sp + 96) + 8" { split >> arith }; absurd } | { intro; arith } | { intro; auto 100 [] } } }; rewrite [a]; apply rin2 ; assumption }
          obtain "?u1. !i. h1 ((sp + 96) + i) = u1 i" { exists "\i. h1 ((sp + 96) + i)"; simp }
          have uo1 "!i. h1 ((sp + 96) + i) = u1 i" { assumption }
          have rin5_1 "!i. i < 8 ==> h1 ((sp + 96) + i) = u1 i" { intro; apply uo1 }
          have rinp1 "!i. i < DIFF (8) (0) ==> u1 ((0) + i) = sq_at w1 i" { repeat { simp [update_at, update_same, wsp96] }; focus [uo1, hw1]; auto 300 [] }
          simp_keep rinp1 [update_at, update_same, wsp96]
          have rino1 "!i. i < 8 ==> ~((0) <= i /\ i < (8)) ==> u1 i = (\i. h (sp + 96 + i)) i"
            { repeat { simp [update_at, update_same, wsp96] }; intro
              have a "h1 ((sp + 96) + i) = $H ((sp + 96) + i)" { apply mem1 >> { { apply ok5; assumption } | { intro; arith } | { intro; auto 100 [] } } }
              have b "$H ((sp + 96) + i) = (\i. h (sp + 96 + i)) i" { { apply rin5; assumption } | { simp [] } }
              have c "h1 ((sp + 96) + i) = u1 i" { apply uo1 }
              focus [a, b, c]; auto 50 [] }
          simp_keep rino1 [update_at, update_same, wsp96]
          have pc1 "q + 52 + mlen (Move 19 0 (Move 20 1 (Move 21 2 (Move 22 3 (Move 0 5 (Move 1 8 (Move 7 4 Stay))))))) + 4 + mlen (Move 10 0 (Move 0 19 (Move 1 20 (Move 2 21 (Move 3 22 (Move 7 10 Stay)))))) = q + 108" { simp [mlen_def]; arith }
          rewrite [pc1]
          run_to "q + 112" [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] >> {
          { at_pc "q + 112"; at_state {
      words [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def]
      apply call_into "pel_mid_frame" "f" "R" "W" "n" "(pickm pel_copy_writes pel_mark_writes)" "(pick pel_copy_spec pel_mark_spec)" "(Move 7 4 Stay)" "Stay" "(UPDATE (\j. j) 7 4)" "(\y. F)" "0" "$R" "$Z" "$C" "$P" "$H" "\g v h2. ?w2. pel_copy_ensures s_src s_dst w2 v /\ sq_len w2 = g 3 /\ (!i. i < g 3 ==> h2 (g 2 + i) = sq_at w2 i)" "$G"
      { simp [mcode_def, UPDATE_def]; unfold [installed_def, add_assoc]; conjs >> assumption }
      { simp [mlen_def]; arith }
      { assumption }
      { repeat { assumption | apply fine_update | apply fine_byte | arith | apply div_word | {{ apply mod_byte }} | { unfold [WORD_def]; arith } | { unfold [WADD_def, WSUB_def, WMUL_def]; apply mod_less } | { apply byte_word "k1"; assumption } | { unfold [fine_def]; conjs >> assumption } | { focus [kw, wd, rinl]; decide } | { focus [kw, wd, rinl]; meson 4000 } | { focus [kw, wd, rinb]; auto 100 [WORD_def] } } }
      { apply stack_same "k1" >> { assumption | simp [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1] } }
      { have e "$R 29 = q + size (gfunc pel_mid_frame pel_mid_inner 4 16)" { simp [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1] }; rewrite [e]; assumption }
      { simp [tucked_def, has_def, pel_mid_frame_def] }
      { simp [tucked_def, has_def, pel_mid_frame_def] }
      { intro1; apply below_eight; conjs >> simp [moved_def, UPDATE_def] }
      { intro1; intro1; intro; split { simp [moved_def, UPDATE_def] } { apply below_ten; conjs >> simp [moved_def, UPDATE_def] } }
      { label "line 9: the requires of copy at this call" { intro_as "gz2"; intro
          have gj "!j. j < 8 ==> gz2 j = $R ((UPDATE (\j. j) 7 4) j)" { assumption }
          have t0 "gz2 0 = $R ((UPDATE (\j. j) 7 4) 0)" { apply gj; arith }
          have t1 "gz2 1 = $R ((UPDATE (\j. j) 7 4) 1)" { apply gj; arith }
          have t2 "gz2 2 = $R ((UPDATE (\j. j) 7 4) 2)" { apply gj; arith }
          have t3 "gz2 3 = $R ((UPDATE (\j. j) 7 4) 3)" { apply gj; arith }
          have t4 "gz2 4 = $R ((UPDATE (\j. j) 7 4) 4)" { apply gj; arith }
          have t5 "gz2 5 = $R ((UPDATE (\j. j) 7 4) 5)" { apply gj; arith }
          have t6 "gz2 6 = $R ((UPDATE (\j. j) 7 4) 6)" { apply gj; arith }
          have t7 "gz2 7 = $R ((UPDATE (\j. j) 7 4) 7)" { apply gj; arith }
          apply pick_first
          { simp [t7, update_at, update_same] }
          unfold [pel_copy_spec_def, pel_copy_call_def, contract_sq_def, pel_copy_requires_def, reads_def, readq_def, safe_def]
          repeat { simp [update_at, update_same] }
          exists "s_src" "s_dst"
          simp [t0, t1, t2, t3, t4, t5, t6, t7, update_at, update_same]
          conjs >> { assumption | { intro; conjs >> { { apply rr0; assumption } | { apply ok0; assumption } | { apply rr2; assumption } | { apply ok2; assumption } | { apply ww2; assumption } | { apply rr5; assumption } | { apply ok5; assumption } | { apply ww5; assumption } | { apply rin0_1; assumption } | { apply rin2_1; assumption } | { apply rin5_1; assumption } | assumption | simp [] | { simp []; { { apply rr0; assumption } | { apply ok0; assumption } | { apply rr2; assumption } | { apply ok2; assumption } | { apply ww2; assumption } | { apply rr5; assumption } | { apply ok5; assumption } | { apply ww5; assumption } | { apply rin0_1; assumption } | { apply rin2_1; assumption } | { apply rin5_1; assumption } | assumption } } } } | { intro; assumption } | { intro; exists "w"; split >> { assumption | { intro; simp [] } | { intro; assumption } } } | arith | { unfold [WORD_def]; arith } | { { focus []; auto 300 [pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [iv]; auto 50 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [ap, as]; auto 300 [pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [ap, as, rin]; auto 300 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } } } } }
      { intro_as "k2" "z2" "c2" "h2" "g2"; intro
          have kw2 "!y. k2 y < WORD" { have fk2 "fine k2 h2" { assumption }; unfold_at fk2 [fine_def]; { assumption | { intro; meson } } }
          have k29_2 "k2 29 = $R 29" { assumption }
          simp_keep k29_2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have k31_2 "k2 31 = $R 31" { assumption }
          simp_keep k31_2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have gj2 "!j. j < 8 ==> g2 j = $R ((UPDATE (\j. j) 7 4) j)" { assumption }
          have c0_2 "g2 0 = $R ((UPDATE (\j. j) 7 4) 0)" { apply gj2; arith }
          simp_keep c0_2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have c1_2 "g2 1 = $R ((UPDATE (\j. j) 7 4) 1)" { apply gj2; arith }
          simp_keep c1_2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have c2_2 "g2 2 = $R ((UPDATE (\j. j) 7 4) 2)" { apply gj2; arith }
          simp_keep c2_2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have c3_2 "g2 3 = $R ((UPDATE (\j. j) 7 4) 3)" { apply gj2; arith }
          simp_keep c3_2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have c4_2 "g2 4 = $R ((UPDATE (\j. j) 7 4) 4)" { apply gj2; arith }
          simp_keep c4_2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have c5_2 "g2 5 = $R ((UPDATE (\j. j) 7 4) 5)" { apply gj2; arith }
          simp_keep c5_2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have c6_2 "g2 6 = $R ((UPDATE (\j. j) 7 4) 6)" { apply gj2; arith }
          simp_keep c6_2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have c7_2 "g2 7 = $R ((UPDATE (\j. j) 7 4) 7)" { apply gj2; arith }
          simp_keep c7_2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have mo2 "moves_out pel_mid_frame n ((pickm pel_copy_writes pel_mark_writes) g2) $R $H k2 h2" { assumption }
          unfold_at mo2 [moves_out_def]
          have hm2 "!x. ~($R 31 <= x + n /\ x < $R 31) /\ ~(pickm pel_copy_writes pel_mark_writes) g2 x ==> h2 x = $H x" { assumption }
          simp_keep hm2 [update_at, update_same, k0_1, k1_1, k2_1, k3_1, k29_1, k31_1]
          have kout2 "!y. outs pel_mid_frame y ==> k2 y = $R y" { assumption }
          have kb2 "!y. outs pel_mid_frame y ==> k2 y = (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16))) y" { apply outs_trans "$R" >> { { apply kout2 } | repeat { assumption | apply outs_refl | apply outs_upd | { apply outs_low; simp } } } }
          have qe2 "pel_copy_ensures s_src s_dst w2 (k2 0)" { assumption | { conjs >> assumption } | { rewrite []; { assumption | { conjs >> assumption } } } | { simp []; { assumption | { conjs >> assumption } } } }
          simp_keep qe2 [c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2, c7_2]
          have hl2 "sq_len w2 = g2 3" { assumption }
          simp_keep hl2 [c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2]
          have hw2 "!i. i < g2 3 ==> h2 (g2 2 + i) = sq_at w2 i" { assumption }
          simp_keep hw2 [c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2]
          have mem2 "!x. ~(sp <= x + n /\ x < sp) /\ ~(r 2 <= x /\ x < r 2 + r 3) ==> h2 x = $H x"
            { intro1; intro
              apply hm2 { assumption }
              { intro
                have p0 "(pickm pel_copy_writes pel_mark_writes) g2 x" { assumption }
                have pw "pel_copy_writes g2 x" { apply pickm_stop "pel_copy_writes" "pel_mark_writes" "g2" "x" >> { { apply p0 } | assumption | { simp [c7_2] } } }
                have wr "pel_copy_writes g2 x" { apply pw }
                unfold_at wr [pel_copy_writes_def]
                have ow1 "owned (UPDATE (\y. Dead) 2 Unique) (lens g2) g2 x" { apply owned_drop "(UPDATE (\y. Dead) 2 Unique)" "0"; assumption }
                have rg "g2 2 <= x /\ x < g2 2 + g2 (2 + 1)" { apply owned_one; assumption }
                simp_keep rg [update_at, update_same, c0_2, c1_2, c2_2, c3_2, c4_2, c5_2, c6_2, c7_2]
                absurd } }
          have memo2 "!x. ~(sp <= x + n /\ x < sp) /\ ~(owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x \/ (sp + 96 <= x /\ x < sp + 96 + 16)) ==> h2 x = (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) x"
            { intro1; intro
              have a "h2 x = $H x" { apply mem2 >> { assumption | { intro; have ow "owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x" { apply owned_take "(UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared)" "lens r" "r" "2" "x" >> { simp [UPDATE_def] | { rewrite [lens2]; arith } | arith } }; absurd } | { intro; have ow "owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x \/ (sp + 96 <= x /\ x < sp + 96 + 16)" { right; arith }; absurd } | { intro; have ow "owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x \/ (sp + 96 <= x /\ x < sp + 96 + 16)" { left; apply owned_take "(UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared)" "lens r" "r" "2" "x" >> { simp [UPDATE_def] | { rewrite [lens2]; arith } | arith } }; absurd } } }
              rewrite [a]; apply memo1 >> assumption }
          have rin0_2 "!i. i < r 1 ==> h2 (r 0 + i) = (sq_at s_src) i"
            { intro; have a "h2 (r 0 + i) = $H (r 0 + i)" { apply mem2 >> { { apply ok0; assumption } | { apply disj_range "r 0" "r 1" "r 2" "r 3" >> assumption } } }; rewrite [a]; apply rin0_1 ; assumption }
          have rin2_2 "!i. i < r 3 ==> h2 (r 2 + i) = sq_at w2 i" { assumption }
          have rin5_2 "!i. i < 8 ==> h2 ((sp + 96) + i) = u1 i"
            { intro; have a "h2 ((sp + 96) + i) = $H ((sp + 96) + i)" { apply mem2 >> { { apply ok5; assumption } | { apply disj_range "(sp + 96)" "8" "r 2" "r 3" >> assumption } } }; rewrite [a]; apply rin5_1 ; assumption }
          have pc2 "q + 112 + mlen (Move 7 4 Stay) + 4 + mlen Stay = q + 120" { simp [mlen_def]; arith }
          rewrite [pc2]
          run_to "q + 124" [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] >> {
          { at_pc "q + 124"; at_state {
            words [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def]
            label "line 10: the ensures of mid at this return" { at_pc "q + 124"; apply reach_here; unfold [at_def]; words [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def]
            conjs >> { simp | { simp [update_at, update_same]; apply cq "w2" >> { { unfold [pel_mid_ensures_def]; conjs >> { assumption | arith | { diffs; arith } | { intro; have gd "v_j < r 3" { arith }; simp [gd]; { assumption | { decide "memo" } | { focus [ap, as]; meson 20000 } } } | { intro; decide "memo" } | { focus [ap, as]; intro; meson 20000 } | { { focus []; auto 300 [pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [iv]; auto 50 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [ap, as]; auto 300 [pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [ap, as, rin]; auto 300 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [ap, as, iv, rin]; auto 300 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def, pel_mid_ensures_def] } | { focus [ap, as]; intro; meson } } } } | assumption | { apply sq_len_of } | { intro; simp [] } | { focus [rin]; intro; auto } | arith | { diffs; arith } | { diffs; unfold [WORD_def]; arith } | { focus [rinb]; auto 50 [WORD_def] } | { focus []; auto 300 [pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def, WORD_def] } } } | { apply cq "w2" >> { { unfold [pel_mid_ensures_def]; conjs >> { assumption | arith | { diffs; arith } | { intro; have gd "v_j < r 3" { arith }; simp [gd]; { assumption | { decide "memo" } | { focus [ap, as]; meson 20000 } } } | { intro; decide "memo" } | { focus [ap, as]; intro; meson 20000 } | { { focus []; auto 300 [pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [iv]; auto 50 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [ap, as]; auto 300 [pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [ap, as, rin]; auto 300 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def] } | { focus [ap, as, iv, rin]; auto 300 [spec_digit_def, spec_run_def, pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def, pel_mid_ensures_def] } | { focus [ap, as]; intro; meson } } } } | assumption | { apply sq_len_of } | { intro; simp [] } | { focus [rin]; intro; auto } | arith | { diffs; arith } | { diffs; unfold [WORD_def]; arith } | { focus [rinb]; auto 50 [WORD_def] } | { focus []; auto 300 [pel_copy_ensures_def, pel_mark_ensures_def, pel_mid_requires_def, WORD_def] } } } | { apply outs_trans "k2" >> { assumption | repeat { assumption | apply outs_refl | apply outs_upd | { apply outs_low; simp } } } } | { intro; apply memo2 >> assumption } | { intro; simp [] } } } } } } } } } } } } } } }
    obtain "?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16))) z c (q + 4 + 24 + 4) (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\ p1 = q + 124 /\ Q (k 4) h1 /\ (!y. outs pel_mid_frame y ==> k y = (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16))) y) /\ (!x. ~(sp <= x + n /\ x < sp) /\ ~(owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x \/ (sp + 96 <= x /\ x < sp + 96 + 16)) ==> h1 x = (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) x)"
      { apply at_reach "f" "R" "W" "Mach (UPDATE (UPDATE r 31 sp) 29 (q + size (gfunc pel_mid_frame pel_mid_inner 4 16))) z c (q + 4 + 24 + 4) (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) nf vf" "u" >> assumption }
    have pe "p1 = q + 124" { assumption }
    have ep3 "q + 4 + 24 + 4 + 92 = p1" { rewrite [pe]; arith }
    exists "k" "z1" "c1" "h1" "nf1" "vf1"; conjs >> { { rewrite [pel_mid_inner_size, ep3]; assumption } | assumption | { intro; have mg "!x. ~(sp <= x + n /\ x < sp) /\ ~(owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r x \/ (sp + 96 <= x /\ x < sp + 96 + 16)) ==> h1 x = (pushed pel_mid_frame 0 (UPDATE r 31 sp) h) x" { assumption }; apply mg { assumption } { intro; have c "owned (UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared) (lens r) r q' \/ (sp + 96 <= q' /\ q' < sp + 96 + 16)" { assumption }; cases c { absurd } { have t "sp + 96 <= q' /\ q' < sp + 96 + 16" { split >> assumption }; absurd } } } } }
qed
