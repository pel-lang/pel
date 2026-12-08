define pel_bump_code = Cons (Movz 2 0) (Cons (Movz 10 0) (Cons (Ldrq 3 0 10) (Cons (Movz 10 0) (Cons (Addi 11 3 1) (Cons (Strq 11 0 10) (Cons (Mov 2 3) (Cons (Mov 0 2) (Cons Ret (Nil)))))))));

theorem pel_bump_pro: !f R W q (r:num -> num) z c h (s_a:seq) nf vf.
  installed pel_bump_code f q /\
  q + 36 < WORD /\
  (!y. r y < WORD) /\
  (!p. h p < 256) /\
  r 0 + 8 * r 1 < WORD /\
  (!p. r 0 <= p /\ p < r 0 + 8 * r 1 ==> R p) /\
  (!i. i < r 1 ==> load 8 h (r 0 + 8 * i) = sq_at s_a i) /\
  (!p. r 0 <= p /\ p < r 0 + 8 * r 1 ==> W p) /\
  sq_len s_a = r 1 /\
  pel_bump_requires s_a ==>
  ?u. reaches f R W (Mach r z c q h nf vf) u /\ (at u (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 0 <= p /\ p < r 0 + 8 * r 1) ==> h1 p = h p) /\ pel_bump_ensures s_a (sq_of (r 1) (\i. load 8 h1 (r 0 + 8 * i))) (k 0)))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have t "installed pel_bump_code f q" { assumption }
  unfold_at t [pel_bump_code_def, installed_def, add_assoc]
  have rq "pel_bump_requires s_a" { assumption }
  unfold_at rq [pel_bump_requires_def]
  have rin0 "!i. i < r 1 ==> load 8 h (r 0 + 8 * i) = (sq_at s_a) i" { assumption }
  have rdqm "!v. v < WORD ==> word_fit v = v" { intro; apply word_fit_small; assumption }
  have rdw0 "!i. i < r 1 ==> (sq_at s_a) i < WORD" { intro; have e "load 8 h (r 0 + 8 * i) = (sq_at s_a) i" { apply rin0; assumption }; have lb "load 8 h (r 0 + 8 * i) < room 8" { apply load_less; assumption }; simp_at lb [room_word, e]; assumption }
  have mk0 "0 = 0" { arith }
  at_state {
  run_to "q + 32" [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] >> {
  { at_pc "q + 32"; at_state {
            words [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2]
            run_to "r 30" [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] >> { at_pc "r 30"; label "line 7: the ensures of bump at this return" { apply reach_here; { { simp [at_def]; conjs >> { { repeat { apply upd_low { arith } }; intro; simp } | { simp [UPDATE_def, storeq_read, storeq_k0, storeq_k1, storeq_k2, storeq_k3, storeq_k4, storeq_k5, storeq_k6, storeq_k7, storeq_k8, storeq_k9, storeq_k10, storeq_k11, storeq_k12, storeq_k13, storeq_k14, storeq_k15, storeq_at]; { { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2, pel_bump_ensures_def] } | { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2, pel_bump_ensures_def, WORD_def] } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2, pel_bump_ensures_def] | { antisym; simp_all [diff_cancel2]; have sl0 "sq_len s_a = r 1" { assumption }; unfold [pel_bump_ensures_def, sl0]; { { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] | { conjs >> { assumption | arith | { intro; auto } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } } } } | { antisym; simp_all [diff_cancel2]; unfold [pel_bump_ensures_def]; conjs >> { assumption | arith | { intro; auto } | { right; unfold [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel]; conjs >> { assumption | arith | { simp [diff_cancel, diff_cancel2]; assumption } | { intro; auto } } } | { intro; unfold [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel]; conjs >> { assumption | arith | { simp [diff_cancel, diff_cancel2]; assumption } | { intro; auto } } } | { left; conjs >> { assumption | arith | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } } | { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } } } } | { { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2, pel_bump_ensures_def] } | { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2, pel_bump_ensures_def, WORD_def] } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2, pel_bump_ensures_def] | { antisym; simp_all [diff_cancel2]; have sl0 "sq_len s_a = r 1" { assumption }; unfold [pel_bump_ensures_def, sl0]; { { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] | { conjs >> { assumption | arith | { intro; auto } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } } } } | { antisym; simp_all [diff_cancel2]; unfold [pel_bump_ensures_def]; conjs >> { assumption | arith | { intro; auto } | { right; unfold [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel]; conjs >> { assumption | arith | { simp [diff_cancel, diff_cancel2]; assumption } | { intro; auto } } } | { intro; unfold [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel]; conjs >> { assumption | arith | { simp [diff_cancel, diff_cancel2]; assumption } | { intro; auto } } } | { left; conjs >> { assumption | arith | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } } | { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } } } } } | { simp [at_def, UPDATE_def, storeq_read, storeq_k0, storeq_k1, storeq_k2, storeq_k3, storeq_k4, storeq_k5, storeq_k6, storeq_k7, storeq_k8, storeq_k9, storeq_k10, storeq_k11, storeq_k12, storeq_k13, storeq_k14, storeq_k15, storeq_at]; { { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2, pel_bump_ensures_def] } | { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2, pel_bump_ensures_def, WORD_def] } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2, pel_bump_ensures_def] | { antisym; simp_all [diff_cancel2]; have sl0 "sq_len s_a = r 1" { assumption }; unfold [pel_bump_ensures_def, sl0]; { { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] | { conjs >> { assumption | arith | { intro; auto } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } } } } | { antisym; simp_all [diff_cancel2]; unfold [pel_bump_ensures_def]; conjs >> { assumption | arith | { intro; auto } | { right; unfold [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel]; conjs >> { assumption | arith | { simp [diff_cancel, diff_cancel2]; assumption } | { intro; auto } } } | { intro; unfold [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel]; conjs >> { assumption | arith | { simp [diff_cancel, diff_cancel2]; assumption } | { intro; auto } } } | { left; conjs >> { assumption | arith | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } } | { focus [pre, rd]; auto 300 [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } | auto [spec_digit_def, spec_run_def, spec_shows_def, diff_cancel, diff_cancel2] } } } } } } } } } } }
qed

theorem pel_bump_runs: !f R W q (r:num -> num) z c h (s_a:seq) nf vf.
  installed pel_bump_code f q /\
  q + 36 < WORD /\
  (!y. r y < WORD) /\
  (!p. h p < 256) /\
  r 0 + 8 * r 1 < WORD /\
  (!p. r 0 <= p /\ p < r 0 + 8 * r 1 ==> R p) /\
  (!i. i < r 1 ==> load 8 h (r 0 + 8 * i) = sq_at s_a i) /\
  (!p. r 0 <= p /\ p < r 0 + 8 * r 1 ==> W p) /\
  sq_len s_a = r 1 /\
  pel_bump_requires s_a ==>
  ?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\ p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 0 <= p /\ p < r 0 + 8 * r 1) ==> h1 p = h p) /\ pel_bump_ensures s_a (sq_of (r 1) (\i. load 8 h1 (r 0 + 8 * i))) (k 0)
proof
  intro
  obtain "?u. reaches f R W (Mach r z c q h nf vf) u /\ (at u (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 0 <= p /\ p < r 0 + 8 * r 1) ==> h1 p = h p) /\ pel_bump_ensures s_a (sq_of (r 1) (\i. load 8 h1 (r 0 + 8 * i))) (k 0)))" { apply pel_bump_pro "f" "R" "W" "q" "r" "z" "c" "h" "s_a" "nf" "vf" >> assumption }
  have all "?w. reaches f R W (Mach r z c q h nf vf) w /\ at w (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 0 <= p /\ p < r 0 + 8 * r 1) ==> h1 p = h p) /\ pel_bump_ensures s_a (sq_of (r 1) (\i. load 8 h1 (r 0 + 8 * i))) (k 0))"
    { cases "at u (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 0 <= p /\ p < r 0 + 8 * r 1) ==> h1 p = h p) /\ pel_bump_ensures s_a (sq_of (r 1) (\i. load 8 h1 (r 0 + 8 * i))) (k 0))"
      { exists "u"; split >> assumption }
      { meson } }
  obtain "?w. reaches f R W (Mach r z c q h nf vf) w /\ at w (\k z1 c1 p1 h1. p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 0 <= p /\ p < r 0 + 8 * r 1) ==> h1 p = h p) /\ pel_bump_ensures s_a (sq_of (r 1) (\i. load 8 h1 (r 0 + 8 * i))) (k 0))" { assumption }
  apply at_reach "f" "R" "W" "Mach r z c q h nf vf" "w" >> assumption
qed

theorem pel_bump_flat: !f q n. installed pel_bump_code f q /\ q + pel_bump_size < WORD ==>
  meets f q n pel_bump_writes pel_bump_spec
proof
  intro
  have sz "q + 36 < WORD" { have a "q + pel_bump_size < WORD" { assumption }; unfold_at a [pel_bump_size_def]; assumption }
  unfold [meets_def]
  intro
  have fn "fine r h" { assumption }
  unfold_at fn [fine_def]
  have sp "pel_bump_spec (safe R r n) (safe W r n) r h Q" { assumption }
  unfold_at sp [pel_bump_spec_def, pel_bump_call_def, contract_def, contract_sq_def, contract_sqn_def, reads_def, readq_def, safe_def]
  have cq "!w v. pel_bump_ensures s_a w v ==> (!h1. sq_len w = r 1 /\ (!i. i < r 1 ==> load 8 h1 (r 0 + 8 * i) = sq_at w i) ==> (Q:num -> (num -> num) -> bool) v h1)" { assumption }
  obtain "?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\ p1 = r 30 /\ (!y. 16 <= y ==> k y = r y) /\ (!p. ~(r 0 <= p /\ p < r 0 + 8 * r 1) ==> h1 p = h p) /\ pel_bump_ensures s_a (sq_of (r 1) (\i. load 8 h1 (r 0 + 8 * i))) (k 0)"
    { apply pel_bump_runs "f" "R" "W" "q" "r" "z" "c" "h" "s_a" "nf" "vf" >> { assumption | auto } }
  exists "k" "z1" "c1" "h1" "nf1" "vf1"
  have pe "p1 = r 30" { assumption }
  conjs >> { { have e "r 30 = p1" { rewrite [pe] }; rewrite [e]; assumption }
    | { apply cq "sq_of (r 1) (\i. load 8 h1 (r 0 + 8 * i))" >> { assumption | { apply sq_len_of } | { intro; simp [] } } }
    | { unfold [abi_def]; intro1; intro; auto }
    | { intro1; intro
        have nw "~(r 0 <= p /\ p < r 0 + 8 * r 1)"
          { intro
            have ow "pel_bump_writes r p" { unfold [pel_bump_writes_def]; arith }
            absurd }
        auto } }
qed


theorem pel_bump_contract: !f q n. installed pel_bump_code f q /\ q + pel_bump_size < WORD ==>
  meets f q n pel_bump_writes pel_bump_vspec
proof
  rewrite [pel_bump_vspec_back]; intro; apply pel_bump_flat >> assumption
qed
