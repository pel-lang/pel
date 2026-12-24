define base j = if j = 1 then 8192 else 8194;

define start_word j = if j = 1 then 8200 else 8216;

define done_word j = if j = 1 then 8208 else 8224;

define kid_regs j = \d:num. if d = 2 then 7 else if d = 3 then start_word j else if d = 6 then done_word j else if d = 7 then 1 else if d = 9 then base j else 0;

define lead_regs a b = \d:num. if d = 1 then a else if d = 2 then 7 else if d = 3 then 8200 else if d = 6 then 8208 else if d = 7 then 1 else if d = 8 then b
  else if d = 9 then 8192 else if d = 10 then 8194 else if d = 11 then 8216 else if d = 12 then 8224 else 0;

define four = \q. 8192 <= q /\ q < 8196;

define trio = Pool 3 start_word done_word (\j. 7) (\j q. q = base j) (\j q. q = base j + 1) (\j. regs (UPDATE (kid_regs j) 4 7) 4152 zero) four four;

theorem trio_child: !j. child trio j <=> j = 1 \/ j = 2
proof intro; unfold [child_def, trio_def]; rewrite [parts_def]; split { intro; by_cases "j = 1" { left; assumption } { right; arith } } { intro; cases h1 >> { split >> arith } } qed

theorem trio_is: !j. start_at trio j = start_word j /\ done_at trio j = done_word j /\ number trio j = 7 /\ part_entry trio j = regs (UPDATE (kid_regs j) 4 7) 4152 zero
proof intro; unfold [trio_def]; simp [start_at_def, done_at_def, number_def, part_entry_def] qed

theorem trio_sets: !j q. (part_reads trio j q <=> q = base j) /\ (part_writes trio j q <=> q = base j + 1) /\ (all_reads trio q <=> 8192 <= q /\ q < 8196) /\ (all_writes trio q <=> 8192 <= q /\ q < 8196)
proof intro; unfold [trio_def, four_def]; simp [part_reads_def, part_writes_def, all_reads_def, all_writes_def] qed

theorem places: base 1 = 8192 /\ base 2 = 8194 /\ start_word 1 = 8200 /\ start_word 2 = 8216 /\ done_word 1 = 8208 /\ done_word 2 = 8224
proof unfold [base_def, start_word_def, done_word_def]; simp qed

theorem trio_words: word_ok trio
proof
  note pl places; cases pl
  unfold [word_ok_def]; conjs
  { intro; have c "child trio j" { assumption }; unfold_at c [trio_child]; have c2 "j = 1 \/ j = 2" { assumption }; note d trio_is "j"; cases d
    cases c2 >> { have e "start_at trio j = start_word j" { assumption }; have f "done_at trio j = done_word j" { assumption }; have g "number trio j = 7" { assumption }; have k "j = 1 \/ j = 2" { assumption }
      rewrite [e, f, g]; unfold [cell_ok_def, WORD_def, start_word_def, done_word_def]; simp } }
  { intro; have c "child trio i" { assumption }; unfold_at c [trio_child]; have c2 "i = 1 \/ i = 2" { assumption }; have k "child trio j" { assumption }; unfold_at k [trio_child]; have k2 "j = 1 \/ j = 2" { assumption }
    note d trio_is "i"; cases d; note e trio_is "j"; cases e
    have a1 "start_at trio i = start_word i" { assumption }; have a2 "done_at trio i = done_word i" { assumption }; have b1 "start_at trio j = start_word j" { assumption }; have b2 "done_at trio j = done_word j" { assumption }
    rewrite [a1, a2, b1, b2]; unfold [start_word_def, done_word_def]
    cases c2 { have i1 "i = 1" { assumption }; cases k2 { have j1 "j = 1" { assumption }; simp [i1, j1] } { have j1 "j = 2" { assumption }; simp [i1, j1] } }
    { have i1 "i = 2" { assumption }; cases k2 { have j1 "j = 1" { assumption }; simp [i1, j1] } { have j1 "j = 2" { assumption }; simp [i1, j1] } } }
  { intro; unfold_at h7 [word_byte_def]; note d trio_is "j"; cases d; note s trio_sets "j" "q"; cases s
    have a1 "start_at trio j = start_word j" { assumption }; have a2 "done_at trio j = done_word j" { assumption }
    have o "cell 8 (start_at trio j) q \/ cell 8 (done_at trio j) q" { assumption }
    have low "8200 <= start_word j /\ 8200 <= done_word j" { unfold [start_word_def, done_word_def]; by_cases "j = 1" { simp [h17] } { simp [h17] } }
    cases low
    have big "8200 <= q" { cases o { have c "cell 8 (start_at trio j) q" { assumption }; unfold_at c [a1, cell_def]; arith } { have c "cell 8 (done_at trio j) q" { assumption }; unfold_at c [a2, cell_def]; arith } }
    have r "all_reads trio q <=> 8192 <= q /\ q < 8196" { assumption }; have w "all_writes trio q <=> 8192 <= q /\ q < 8196" { assumption }
    rewrite [r, w]; split >> { intro; arith } }
qed

theorem kid_parts: !j x. UPDATE (kid_regs j) 4 x 2 = 7 /\ UPDATE (kid_regs j) 4 x 3 = start_word j /\ UPDATE (kid_regs j) 4 x 4 = x /\ UPDATE (kid_regs j) 4 x 5 = 0 /\ UPDATE (kid_regs j) 4 x 6 = done_word j /\
  UPDATE (kid_regs j) 4 x 7 = 1 /\ UPDATE (kid_regs j) 4 x 9 = base j
proof intro; unfold [UPDATE_def, kid_regs_def]; simp qed

theorem over_again: !(r:num -> num) i a b. UPDATE (UPDATE r i a) i b = UPDATE r i b
proof intro; ext; unfold [UPDATE_def]; by_cases "x = i" { simp [h1] } { simp [h1] } qed

theorem hops: WADD 4096 4 = 4100 /\ WADD 4100 4 = 4104 /\ WADD 4104 4 = 4108 /\ WADD 4108 4 = 4112 /\ WADD 4112 4 = 4116 /\ WADD 4116 4 = 4120 /\ WADD 4120 4 = 4124 /\ WADD 4120 18446744073709551608 = 4112 /\
  WADD 4124 4 = 4128 /\ WADD 4128 4 = 4132 /\ WADD 4132 4 = 4136 /\ WADD 4132 18446744073709551608 = 4124 /\ WADD 4136 4 = 4140 /\ WADD 4140 4 = 4144 /\ WADD 4148 4 = 4152 /\ WADD 4152 4 = 4156 /\
  WADD 4156 4 = 4160 /\ WADD 4156 18446744073709551608 = 4148 /\ WADD 4160 4 = 4164 /\ WADD 4164 4 = 4168 /\ WADD 4168 4 = 4172 /\ WADD 4172 4 = 4176 /\ WADD 8192 0 = 8192 /\ WADD 8192 1 = 8193 /\ WADD 8194 0 = 8194 /\ WADD 8194 1 = 8195
proof unfold [WADD_def, WORD_def]; conjs >> arith qed

theorem base_hops: !j. WADD (base j) 0 = base j /\ WADD (base j) 1 = base j + 1
proof intro; unfold [base_def, WADD_def, WORD_def]; by_cases "j = 1" { simp [h1] } { simp [h1] } qed

theorem asks_regs: !act r p m s. act p = First 8 1 4 s ==> asks_word act (regs r p m) s 4
proof intro; unfold [asks_word_def]; note k regs_parts "r" "p" "m"; cases k; exists "1"; rewrite [h2]; split { assumption } { simp } qed

theorem tells_regs: !act r p m s b. act p = Last 8 T 2 s ==> r s = b ==> r 2 = 7 ==> tells_word act (regs r p m) b 7
proof
  intro; unfold [tells_word_def]; note k regs_parts "r" "p" "m"; cases k; exists "2"; exists "s"; rewrite [h4, h6]; conjs { assumption } { assumption }
  { unfold [aget_def, alim_def]; simp [h3]; unfold [WORD_def]; arith }
qed

define kid_poll j (u:mach) = ?x. u = regs (UPDATE (kid_regs j) 4 x) 4148 zero;

define kid_left (u:mach) = ?r. u = regs r 4176 zero;

theorem trio_waits: !j. child_code trio_code trio_act trio j (kid_poll j) kid_left
proof
  intro; note h hops; cases h; note kp kid_parts "j"
  have a0 "trio_act 4148 = First 8 1 4 3 /\ trio_act 4176 = Rest" { split >> simp [trio_act_def] }; cases a0
  have c0 "trio_code 4152 = Sub 4 4 2 /\ trio_code 4156 = Ext (Cbr 1 1 4 18446744073709551608)" { split >> simp [trio_code_def] }; cases c0
  note d trio_is "j"; cases d
  unfold [child_code_def]; split
  { unfold [poll_stop_def]; intro; have pu "kid_poll j u" { assumption }; unfold_at pu [kid_poll_def]; have e "u = regs (UPDATE (kid_regs j) 4 x) 4148 zero" { assumption }
    note k regs_parts "UPDATE (kid_regs j) 4 x" "4148" "zero"; cases k; note kx kid_parts "j" "x"; cases kx
    have bk "bank (regs (UPDATE (kid_regs j) 4 x) 4148 zero) = UPDATE (kid_regs j) 4 x" { assumption }; have w "WADD 4148 4 = 4152" { assumption }
    have d1 "start_at trio j = start_word j" { assumption }; have d3 "number trio j = 7" { assumption }; have d4 "part_entry trio j = regs (UPDATE (kid_regs j) 4 7) 4152 zero" { assumption }
    have r3 "UPDATE (kid_regs j) 4 x 3 = start_word j" { assumption }
    right; exists "4"; exists "3"; conjs
    { rewrite [e]; apply asks_regs; assumption }
    { rewrite [e, bk, d1, r3] }
    { rewrite [e, d3, d4]; have g "gain (regs (UPDATE (kid_regs j) 4 x) 4148 zero) 4 7 = regs (UPDATE (UPDATE (kid_regs j) 4 x) 4 7) (WADD 4148 4) zero" { apply regs_gain; unfold [WORD_def]; arith }; rewrite [g, w, over_again] }
    { intro; have g "gain (regs (UPDATE (kid_regs j) 4 x) 4148 zero) 4 v = regs (UPDATE (UPDATE (kid_regs j) 4 x) 4 v) (WADD 4148 4) zero" { apply regs_gain; assumption }
      have n7 "~(v = 7)" { have z "~(v = number trio j)" { assumption }; unfold_at z [d3]; assumption }
      note kv kid_parts "j" "v"; cases kv
      rewrite [e, g, w, over_again]; unfold [heads_def]; exists "regs (UPDATE (kid_regs j) 4 (WSUB v 7)) 4148 zero"; split
      { have r "reaches trio_code nothing nothing (regs (UPDATE (kid_regs j) 4 v) 4152 zero) (regs (UPDATE (UPDATE (kid_regs j) 4 v) 4 (WSUB v 7)) (if v = 7 then 4160 else 4148) zero)" { apply run_back "trio_code" "UPDATE (kid_regs j) 4 v" "4152" "4156" "4160" "4148" "v" >> assumption }
        unfold_at r [over_again]; have r2 "reaches trio_code nothing nothing (regs (UPDATE (kid_regs j) 4 v) 4152 zero) (regs (UPDATE (kid_regs j) 4 (WSUB v 7)) (if v = 7 then 4160 else 4148) zero)" { assumption }; simp_at r2 [n7]; assumption }
      { unfold [kid_poll_def]; exists "WSUB v 7"; simp } } }
  { unfold [alone_stop_def]; intro; have pu "kid_left u" { assumption }; unfold_at pu [kid_left_def]; have e "u = regs r 4176 zero" { assumption }
    left; note k regs_parts "r" "4176" "zero"; cases k; have cn "counter (regs r 4176 zero) = 4176" { assumption }; rewrite [e, cn]; assumption }
qed

define finished j m = UPDATE m (base j + 1) (result (m (base j)));

define last_regs j a = UPDATE (UPDATE (UPDATE (kid_regs j) 4 (WSUB 7 7)) 0 a) 0 (WADD a 1);

theorem last_parts: !j a. last_regs j a 0 = WADD a 1 /\ last_regs j a 2 = 7 /\ last_regs j a 6 = done_word j /\ last_regs j a 7 = 1 /\ last_regs j a 9 = base j
proof intro; unfold [last_regs_def, UPDATE_def, kid_regs_def]; simp qed

theorem trio_goes: !j m a. m (base j) = a ==> a < 256 ==>
  reaches trio_code (part_reads trio j) (part_writes trio j) (placed_on (part_entry trio j) m) (regs (last_regs j a) 4172 (finished j m))
proof
  intro; note h hops; cases h; note d trio_is "j"; cases d; note bh base_hops "j"; cases bh
  have en "part_entry trio j = regs (UPDATE (kid_regs j) 4 7) 4152 zero" { assumption }
  note s1 trio_sets "j" "base j"; cases s1; note s2 trio_sets "j" "base j + 1"; cases s2
  have rd "part_reads trio j (base j)" { have e "part_reads trio j (base j) <=> base j = base j" { assumption }; rewrite [e] }
  have wr "part_writes trio j (base j + 1)" { have e "part_writes trio j (base j + 1) <=> base j + 1 = base j + 1" { assumption }; rewrite [e] }
  have ma "m (base j) = a" { assumption }; have w0 "WADD (base j) 0 = base j" { assumption }; have w1 "WADD (base j) 1 = base j + 1" { assumption }
  have sm "MOD (WADD a 1) 256 = result a /\ MOD a 256 = a" { apply small_sum; assumption }; cases sm; have ms "MOD (WADD a 1) 256 = result a" { assumption }
  note k7 kid_parts "j" "7"; cases k7; note k0 kid_parts "j" "WSUB 7 7"; cases k0; note kl last_parts "j" "a"; cases kl
  have g9 "UPDATE (kid_regs j) 4 (WSUB 7 7) 9 = base j" { assumption }; have g5 "UPDATE (kid_regs j) 4 (WSUB 7 7) 5 = 0" { assumption }
  have l9 "last_regs j a 9 = base j" { assumption }; have l7 "last_regs j a 7 = 1" { assumption }; have l0 "last_regs j a 0 = WADD a 1" { assumption }
  rewrite [en, regs_on]
  apply reaches_trans "trio_code" "part_reads trio j" "part_writes trio j" "regs (UPDATE (kid_regs j) 4 7) 4152 m" "regs (UPDATE (kid_regs j) 4 (WSUB 7 7)) 4160 m"
  { have r "reaches trio_code (part_reads trio j) (part_writes trio j) (regs (UPDATE (kid_regs j) 4 7) 4152 m) (regs (UPDATE (UPDATE (kid_regs j) 4 7) 4 (WSUB 7 7)) (if 7 = 7 then 4160 else 4148) m)" { apply run_back "trio_code" "UPDATE (kid_regs j) 4 7" "4152" "4156" "4160" "4148" "7" >> { assumption | { simp [trio_code_def] } | { unfold [WORD_def]; arith } } }
    unfold_at r [over_again]; have r2 "reaches trio_code (part_reads trio j) (part_writes trio j) (regs (UPDATE (kid_regs j) 4 7) 4152 m) (regs (UPDATE (kid_regs j) 4 (WSUB 7 7)) (if 7 = 7 then 4160 else 4148) m)" { assumption }; simp_at r2 []; assumption }
  apply go_next "trio_code" "part_reads trio j" "part_writes trio j" "regs (UPDATE (kid_regs j) 4 (WSUB 7 7)) 4160 m" "regs (UPDATE (UPDATE (kid_regs j) 4 (WSUB 7 7)) 0 a) 4164 m"
  { have s "step (regs (UPDATE (kid_regs j) 4 (WSUB 7 7)) 4160 m) trio_code (part_reads trio j) (part_writes trio j) = regs (UPDATE (UPDATE (kid_regs j) 4 (WSUB 7 7)) 0 (m (base j))) 4164 m" { apply run_ldrb "trio_code" "UPDATE (kid_regs j) 4 (WSUB 7 7)" "4160" "4164" "0" "9" "5" "base j" { simp [trio_code_def] } { assumption } { rewrite [g9, g5, w0] } { assumption } }; rewrite [s, ma] }
  apply go_next "trio_code" "part_reads trio j" "part_writes trio j" "regs (UPDATE (UPDATE (kid_regs j) 4 (WSUB 7 7)) 0 a) 4164 m" "regs (last_regs j a) 4168 m"
  { have s "step (regs (UPDATE (UPDATE (kid_regs j) 4 (WSUB 7 7)) 0 a) 4164 m) trio_code (part_reads trio j) (part_writes trio j) = regs (UPDATE (UPDATE (UPDATE (kid_regs j) 4 (WSUB 7 7)) 0 a) 0 (WADD (UPDATE (UPDATE (kid_regs j) 4 (WSUB 7 7)) 0 a 0) 1)) 4168 m" { apply run_addi { simp [trio_code_def] } { assumption } }; rewrite [s]; rewrite [update_at]; unfold [last_regs_def]; simp }
  apply go_next "trio_code" "part_reads trio j" "part_writes trio j" "regs (last_regs j a) 4168 m" "regs (last_regs j a) 4172 (finished j m)"
  { have s "step (regs (last_regs j a) 4168 m) trio_code (part_reads trio j) (part_writes trio j) = regs (last_regs j a) 4172 (UPDATE m (base j + 1) (MOD (last_regs j a 0) 256))" { apply run_strb "trio_code" "last_regs j a" "4168" "4172" "0" "9" "7" "base j + 1" { simp [trio_code_def] } { assumption } { rewrite [l9, l7, w1] } { assumption } }; rewrite [s, l0, ms]; unfold [finished_def]; rewrite [ma] }
  apply reaches_rule1
qed

theorem trio_tells: !j a m. tells_word trio_act (regs (last_regs j a) 4172 m) (done_at trio j) (number trio j)
proof
  intro; note d trio_is "j"; cases d; have d1 "done_at trio j = done_word j" { assumption }; have d2 "number trio j = 7" { assumption }; note kl last_parts "j" "a"; cases kl
  rewrite [d1, d2]; apply tells_regs "trio_act" "last_regs j a" "4172" "m" "6" { simp [trio_act_def] } { assumption } { assumption }
qed

theorem trio_done: !j m a. m (base j) = a ==> a < 256 ==> part_ends trio_code trio_act trio j kid_left m
proof
  intro; note h hops; cases h; have w "WADD 4172 4 = 4176" { assumption }
  unfold [part_ends_def]; exists "regs (last_regs j a) 4172 (finished j m)"; conjs { apply trio_goes >> assumption } { apply trio_tells }
  { rewrite [regs_shed, regs_pass, w]; unfold [heads_def]; exists "regs (last_regs j a) 4176 zero"; split { apply reaches_rule1 } { unfold [kid_left_def]; exists "last_regs j a"; simp } }
qed
