define loop_start a n = \i:num. Self (if i = 0 then regs (rg a n 0 0 0) 4096 zero else regs (rg 0 0 i 0 0) 4140 zero) (\q. 0) 0 0 0 0 0 (\t. F);

theorem loop_free: !a n i. core (loop_start a n i) = (if i = 0 then regs (rg a n 0 0 0) 4096 zero else regs (rg 0 0 i 0 0) 4140 zero) /\ seen (loop_start a n i) = (\q. 0) /\ owed (loop_start a n i) = (\t. F) /\
  rfloor (loop_start a n i) = 0 /\ wfloor (loop_start a n i) = 0
proof intro; unfold [loop_start_def]; simp [core_def, seen_def, owed_def, rfloor_def, wfloor_def] qed

define words_new n h = !j. 0 < j ==> j <= n ==> ~(MOD (load 8 h 8200) WORD = j) /\ ~(MOD (load 8 h 8208) WORD = j);

theorem loop_opens: !a n h. words_new n h ==> opening loop_act (rounds n) (polls loop_code loop_poll) h no_notes 0 0 (loop_start a n) (regs (rg a n 0 0 0) 4096 h)
proof
  intro; unfold_at h1 [words_new_def]; note s0 loop_free "a" "n" "0"; cases s0
  have c0 "core (loop_start a n 0) = (if 0 = 0 then regs (rg a n 0 0 0) 4096 zero else regs (rg 0 0 0 0 0) 4140 zero)" { assumption }
  have e0 "seen (loop_start a n 0) = (\q. 0)" { assumption }; have o0 "owed (loop_start a n 0) = (\t. F)" { assumption }
  have c1 "core (loop_start a n 0) = regs (rg a n 0 0 0) 4096 zero" { rewrite [c0]; simp }
  note k regs_parts "rg a n 0 0 0" "4096" "h"; cases k; have mm "memory (regs (rg a n 0 0 0) 4096 h) = h" { assumption }
  have un "!x v. ~(MOD (load 8 h x) WORD = v) ==> unused no_notes 0 h x v"
  { intro; unfold [unused_def]; split { assumption } { intro; have z "spans (no_notes t) q" { assumption }; unfold_at z [no_notes_def, spans_def]; absurd } }
  unfold [opening_def]; conjs
  { unfold [settled_at_def]; conjs { arith } { arith } { arith } { intro; rewrite [e0]; arith } { intro; have z "owed (loop_start a n 0) t" { assumption }; unfold_at z [o0]; absurd } { intro; arith } }
  { rewrite [c1, regs_shed, regs_shed] }
  { rewrite [mm]; ext; have l "last no_notes 0 x 0" { unfold [last_def]; split { left; simp } { intro; arith } }
    have nn "newest no_notes h 0 x = (if 0 = 0 then h x else carries (no_notes 0) x)" { apply newest_is; assumption }; rewrite [nn]; simp }
  { intro; note s loop_free "a" "n" "i"; cases s; have e1 "seen (loop_start a n i) = (\q. 0)" { assumption }; rewrite [e1]; arith }
  { intro; have cj "child (rounds n) j" { assumption }; have nz "~(j = 0)" { apply child_not "rounds n"; assumption }; unfold_at cj [rounds_child]
    have cl "~(MOD (load 8 h 8200) WORD = j) /\ ~(MOD (load 8 h 8208) WORD = j)" { apply h1 >> assumption }; cases cl
    note s loop_free "a" "n" "j"; cases s; have o1 "owed (loop_start a n j) = (\t. F)" { assumption }; have c2 "core (loop_start a n j) = (if j = 0 then regs (rg a n 0 0 0) 4096 zero else regs (rg 0 0 j 0 0) 4140 zero)" { assumption }
    have c3 "core (loop_start a n j) = regs (rg 0 0 j 0 0) 4140 zero" { rewrite [c2]; simp [nz] }
    note d rounds_is "n" "j"; cases d; have d1 "start_at (rounds n) j = 8200" { assumption }; have d2 "done_at (rounds n) j = 8208" { assumption }; have d3 "number (rounds n) j = j" { assumption }
    rewrite [d1, d2, d3]; conjs
    { intro; have z2 "owed (loop_start a n j) t" { assumption }; unfold_at z2 [o1]; absurd }
    { unfold [polls_def, heads_def]; exists "regs (rg 0 0 j 0 0) 4140 zero"; split { rewrite [c3, regs_shed]; apply reaches_rule1 } { unfold [loop_poll_def]; exists "0"; simp } }
    { apply un; assumption } { apply un; assumption } }
qed

theorem loop_runs: !a n h Y N k. a < 256 ==> 0 < n ==> n < WORD ==> words_new n h ==>
  late loop_code loop_act h (n + 1) (loop_start a n) no_notes 0 Y N k ==> counter (core (Y 0)) = 65536 ==>
  bank (core (Y 0)) 0 = MOD (a + n) 256 /\ newest N h k 8192 = MOD (a + n) 256
proof
  intro; note h0 loop_hops; cases h0; have la "a < 256" { assumption }; have nw "n < WORD" { assumption }; have np "0 < n" { assumption }
  have ma "MOD a 256 = a" { arith }; have g0 "a = grown a 0" { unfold [grown_def]; have z "a + 0 = a" { arith }; rewrite [z, ma] }
  have two "parts (rounds n) = n + 1" { unfold [rounds_def]; rewrite [parts_def] }
  have lt "late loop_code loop_act h (parts (rounds n)) (loop_start a n) no_notes 0 Y N k" { rewrite [two]; assumption }
  have nb "!j. ~blank j" { apply blank_is }
  have fr "(may_see (rounds n) blank 8192 <=> 8192 = 8192 \/ 8192 = 8193) /\ (may_set (rounds n) blank 8192 <=> 8192 = 8192 \/ 8192 = 8193)" { apply rounds_free; assumption }; cases fr
  have ok "may_set (rounds n) blank 8192" { have e1 "may_set (rounds n) blank 8192 <=> 8192 = 8192 \/ 8192 = 8193" { assumption }; rewrite [e1]; left; simp }
  have so "soon loop_code (rounds n) (loop_stop a n) (regs (rg a n 0 0 0) 4096 h) blank blank"
  { unfold [soon_def]; exists "regs (rg a n (0 + 1) 0 0) 4104 (UPDATE h 8192 a)"; split
    { apply go_next "loop_code" "may_see (rounds n) blank" "may_set (rounds n) blank" "regs (rg a n 0 0 0) 4096 h" "regs (rg a n 0 0 0) 4100 (UPDATE h 8192 a)"
      { note k1 rg_at "a" "n" "0" "0" "0"; cases k1; have r9 "rg a n 0 0 0 9 = 8192" { assumption }; have r5 "rg a n 0 0 0 5 = 0" { assumption }; have r1 "rg a n 0 0 0 1 = a" { assumption }; have w0 "WADD 8192 0 = 8192" { assumption }
        have s "step (regs (rg a n 0 0 0) 4096 h) loop_code (may_see (rounds n) blank) (may_set (rounds n) blank) = regs (rg a n 0 0 0) 4100 (UPDATE h 8192 (MOD (rg a n 0 0 0 1) 256))" { apply run_strb "loop_code" "rg a n 0 0 0" "4096" "4100" "1" "9" "5" "8192" { simp [loop_code_def] } { assumption } { rewrite [r9, r5, w0] } { assumption } }
        rewrite [s, r1, ma] }
      apply go_next "loop_code" "may_see (rounds n) blank" "may_set (rounds n) blank" "regs (rg a n 0 0 0) 4100 (UPDATE h 8192 a)" "regs (rg a n (0 + 1) 0 0) 4104 (UPDATE h 8192 a)"
      { note k1 rg_at "a" "n" "0" "0" "0"; cases k1; have r2 "rg a n 0 0 0 2 = 0" { assumption }
        have s "step (regs (rg a n 0 0 0) 4100 (UPDATE h 8192 a)) loop_code (may_see (rounds n) blank) (may_set (rounds n) blank) = regs (UPDATE (rg a n 0 0 0) 2 (WADD (rg a n 0 0 0 2) 1)) 4104 (UPDATE h 8192 a)" { apply run_addi { simp [loop_code_def] } { assumption } }
        have w "WADD 0 1 = 0 + 1" { have q "WADD 0 1 = 0 + 1 /\ 0 + 1 < WORD /\ 0 < WORD" { apply next_number "0" "n" >> assumption }; cases q; assumption }
        rewrite [s, r2, w, rg_j] }
      apply reaches_rule1 }
    { unfold [loop_stop_def]; left; exists "0"; exists "0"; exists "0"; exists "UPDATE h 8192 a"; conjs { simp } { assumption } { rewrite [update_at]; assumption } { assumption } { intro; have z "~blank k'" { apply nb }; absurd } } }
  obtain "?v out gave. loop_stop a n v out gave /\ (!j. ~out j) /\ shed v = shed (core (Y 0)) /\ !q. own (all_reads (rounds n)) (all_writes (rounds n)) q ==> newest N h k q = memory v q"
  { apply block_runs_on "loop_code" "loop_act" "h" "rounds n" "loop_poll" "\j. loop_left" "loop_stop a n" "loop_start a n" "no_notes" "0" "0" "Y" "N" "k" "regs (rg a n 0 0 0) 4096 h"
    { apply rounds_words; assumption } { rewrite [two]; arith } { apply loop_decent }
    { intro; have cj "child (rounds n) j" { assumption }; unfold_at cj [rounds_child]; have jn "j <= n" { assumption }; apply loop_waits; arith }
    { apply loop_stops >> assumption } { assumption } { apply loop_opens; assumption }
    { unfold [honest_def]; exists "loop_start a n 0"; exists "no_notes"; exists "0"; split { apply alone_rule1 }
      { intro; note s loop_free "a" "n" "0"; cases s; have o "owed (loop_start a n 0) = (\t. F)" { assumption }; have z "owed (loop_start a n 0) t" { assumption }; unfold_at z [o]; absurd } }
    { assumption } { have c "counter (core (Y 0)) = 65536" { assumption }; rewrite [c]; simp [loop_act_def] } }
  have sv "shed v = shed (core (Y 0))" { assumption }; have c "counter (core (Y 0)) = 65536" { assumption }
  have bk "bank v = bank (core (Y 0))" { have x "bank (shed v) = bank (shed (core (Y 0)))" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have pc "counter v = 65536" { have z "counter v = counter (core (Y 0))" { apply shed_counter; assumption }; rewrite [z]; assumption }
  have me "!q. own (all_reads (rounds n)) (all_writes (rounds n)) q ==> newest N h k q = memory v q" { assumption }
  have n1 "newest N h k 8192 = memory v 8192" { apply me; unfold [own_def]; note s rounds_sets "n" "1" "8192"; cases s; left; have r "all_reads (rounds n) 8192 <=> 8192 = 8192 \/ 8192 = 8193" { assumption }; rewrite [r]; left; simp }
  have sp "loop_stop a n v out gave" { assumption }; unfold_at sp [loop_stop_def]
  have three "(?i x y m. v = regs (rg a n (i + 1) x y) 4104 m /\ i < n /\ m 8192 = grown a i /\ (!k. ~out k) /\ (!k. gave k ==> k <= i)) \/ (?i x y m. v = regs (rg a n (i + 1) x y) 4108 m /\ i < n /\ m 8192 = grown a i /\ (!k. out k <=> k = i + 1) /\ (!k. gave k ==> k <= i + 1)) \/ (?j x m. v = regs (rg a n j x (grown a n)) 65536 m /\ m 8192 = grown a n /\ (!k. ~out k))" { assumption }
  cases three
  { have ve "v = regs (rg a n (i + 1) x y) 4104 m" { assumption }; note k1 regs_parts "rg a n (i + 1) x y" "4104" "m"; cases k1; have cv "counter (regs (rg a n (i + 1) x y) 4104 m) = 4104" { assumption }; have q "4104 = 65536" { unfold_at pc [ve, cv]; assumption }; arith }
  { have ve "v = regs (rg a n (i + 1) x y) 4108 m" { assumption }; note k1 regs_parts "rg a n (i + 1) x y" "4108" "m"; cases k1; have cv "counter (regs (rg a n (i + 1) x y) 4108 m) = 4108" { assumption }; have q "4108 = 65536" { unfold_at pc [ve, cv]; assumption }; arith }
  { have ve "v = regs (rg a n j x (grown a n)) 65536 m" { assumption }; note k1 regs_parts "rg a n j x (grown a n)" "65536" "m"; cases k1
    have mv "memory (regs (rg a n j x (grown a n)) 65536 m) = m" { assumption }; have bv "bank (regs (rg a n j x (grown a n)) 65536 m) = rg a n j x (grown a n)" { assumption }; have m1 "m 8192 = grown a n" { assumption }
    note kr rg_at "a" "n" "j" "x" "grown a n"; cases kr; have r0 "rg a n j x (grown a n) 0 = grown a n" { assumption }
    have b0 "bank (core (Y 0)) 0 = bank v 0" { rewrite [bk] }
    split { rewrite [b0, ve, bv, r0]; unfold [grown_def]; simp } { rewrite [n1, ve, mv, m1]; unfold [grown_def]; simp } }
qed
