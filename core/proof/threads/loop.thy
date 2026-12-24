define loop_code p =
  if p = 4096 then Strb 1 9 5 else if p = 4100 then Addi 2 2 1
  else if p = 4112 then Sub 4 4 2 else if p = 4116 then Ext (Cbr 1 1 4 18446744073709551608)
  else if p = 4120 then Ldrb 0 9 7 else if p = 4124 then Strb 0 9 5 else if p = 4128 then Sub 4 10 2 else if p = 4132 then Ext (Cbr 1 1 4 18446744073709551584) else if p = 4136 then Ret
  else if p = 4144 then Sub 4 4 2 else if p = 4148 then Ext (Cbr 1 1 4 18446744073709551608)
  else if p = 4152 then Ldrb 0 9 5 else if p = 4156 then Addi 0 0 1 else if p = 4160 then Strb 0 9 7 else if p = 4168 then Ret else Undefined;

define loop_act p =
  if p = 4104 then Last 8 T 2 3 else if p = 4108 then First 8 1 4 6 else if p = 4140 then First 8 1 4 3 else if p = 4164 then Last 8 T 2 6 else if p = 65536 then Rest else Quiet;

theorem loop_decent: decent loop_code loop_act
proof
  unfold [decent_def]; intro; unfold [loop_act_def, loop_code_def]
  by_cases "p = 4104" { right; simp [h1] }
  by_cases "p = 4108" { right; simp [h2] }
  by_cases "p = 4140" { right; simp [h3] }
  by_cases "p = 4164" { right; simp [h4] }
  by_cases "p = 65536" { right; simp [h5] }
  left; simp [h1, h2, h3, h4, h5]
qed

define rg a n j x y = \d:num. if d = 0 then y else if d = 1 then a else if d = 2 then j else if d = 3 then 8200 else if d = 4 then x
  else if d = 6 then 8208 else if d = 7 then 1 else if d = 9 then 8192 else if d = 10 then n else if d = 30 then 65536 else 0;

theorem rg_at: !a n j x y. rg a n j x y 0 = y /\ rg a n j x y 1 = a /\ rg a n j x y 2 = j /\ rg a n j x y 3 = 8200 /\ rg a n j x y 4 = x /\ rg a n j x y 5 = 0 /\ rg a n j x y 6 = 8208 /\
  rg a n j x y 7 = 1 /\ rg a n j x y 9 = 8192 /\ rg a n j x y 10 = n /\ rg a n j x y 30 = 65536
proof intro; unfold [rg_def]; simp qed

theorem rg_x: !a n j x y v. UPDATE (rg a n j x y) 4 v = rg a n j v y
proof intro; ext; unfold [UPDATE_def, rg_def]; by_cases "x' = 4" { simp [h1] } { simp [h1] } qed

theorem rg_y: !a n j x y v. UPDATE (rg a n j x y) 0 v = rg a n j x v
proof intro; ext; unfold [UPDATE_def, rg_def]; by_cases "x' = 0" { simp [h1] } { simp [h1] } qed

theorem rg_j: !a n j x y v. UPDATE (rg a n j x y) 2 v = rg a n v x y
proof intro; ext; unfold [UPDATE_def, rg_def]; by_cases "x' = 2" { simp [h1] } { simp [h1] } qed

theorem loop_hops: WADD 4096 4 = 4100 /\ WADD 4100 4 = 4104 /\ WADD 4104 4 = 4108 /\ WADD 4108 4 = 4112 /\ WADD 4112 4 = 4116 /\ WADD 4116 4 = 4120 /\ WADD 4116 18446744073709551608 = 4108 /\ WADD 4120 4 = 4124 /\
  WADD 4124 4 = 4128 /\ WADD 4128 4 = 4132 /\ WADD 4132 4 = 4136 /\ WADD 4132 18446744073709551584 = 4100 /\ WADD 4140 4 = 4144 /\ WADD 4144 4 = 4148 /\ WADD 4148 4 = 4152 /\ WADD 4148 18446744073709551608 = 4140 /\
  WADD 4152 4 = 4156 /\ WADD 4156 4 = 4160 /\ WADD 4160 4 = 4164 /\ WADD 4164 4 = 4168 /\ WADD 8192 0 = 8192 /\ WADD 8192 1 = 8193
proof unfold [WADD_def, WORD_def]; conjs >> arith qed

theorem run_sub: !f r p q d n k m R W. f p = Sub d n k ==> WADD p 4 = q ==> step (regs r p m) f R W = regs (UPDATE r d (WSUB (r n) (r k))) q m
proof intro; unfold [regs_def]; rewrite [step_def, h1, go_def, h2] qed

theorem run_cbr: !f r p q s o x m R W. f p = Ext (Cbr 1 1 4 o) ==> WADD p 4 = q ==> WADD p o = s ==> r 4 = x ==> x < WORD ==> step (regs r p m) f R W = regs r (if x = 0 then q else s) m
proof
  intro; unfold [regs_def]; have r4 "aget 1 r 4 = x" { unfold [aget_def, alim_def]; simp [h4]; apply word_same; assumption }
  rewrite [step_def, h1, go_def, ago_def, r4, h2, h3]; by_cases "x = 0" { simp [h6] } { simp [h6] }
qed

define rounds n = Pool (n + 1) (\j. 8200) (\j. 8208) (\j. j) (\j q. q = 8192) (\j q. q = 8193) (\j. regs (rg 0 0 j j 0) 4144 zero) both both;

theorem rounds_child: !n j. child (rounds n) j <=> 0 < j /\ j <= n
proof intro; unfold [child_def, rounds_def]; rewrite [parts_def]; split { intro; split >> arith } { intro; split >> arith } qed

theorem rounds_is: !n j. start_at (rounds n) j = 8200 /\ done_at (rounds n) j = 8208 /\ number (rounds n) j = j /\ part_entry (rounds n) j = regs (rg 0 0 j j 0) 4144 zero
proof intro; unfold [rounds_def]; simp [start_at_def, done_at_def, number_def, part_entry_def] qed

theorem rounds_sets: !n j q. (part_reads (rounds n) j q <=> q = 8192) /\ (part_writes (rounds n) j q <=> q = 8193) /\ (all_reads (rounds n) q <=> q = 8192 \/ q = 8193) /\ (all_writes (rounds n) q <=> q = 8192 \/ q = 8193)
proof intro; unfold [rounds_def, both_def]; simp [part_reads_def, part_writes_def, all_reads_def, all_writes_def] qed

theorem rounds_words: !n. n < WORD ==> word_ok (rounds n)
proof
  intro; have big "n < WORD" { assumption }; unfold [word_ok_def]; conjs
  { intro; have c "child (rounds n) j" { assumption }; unfold_at c [rounds_child]; have c2 "j <= n" { assumption }; note d rounds_is "n" "j"; cases d
    have d1 "start_at (rounds n) j = 8200" { assumption }; have d2 "done_at (rounds n) j = 8208" { assumption }; have d3 "number (rounds n) j = j" { assumption }
    rewrite [d1, d2, d3]; unfold_at big [WORD_def]; unfold [cell_ok_def, WORD_def]; conjs >> { { right; simp } | arith | simp } }
  { intro; note d rounds_is "n" "i"; cases d; note e rounds_is "n" "j"; cases e
    have a1 "start_at (rounds n) i = 8200" { assumption }; have b2 "done_at (rounds n) j = 8208" { assumption }
    have a3 "number (rounds n) i = i" { assumption }; have b3 "number (rounds n) j = j" { assumption }; have q "number (rounds n) i = number (rounds n) j" { assumption }; unfold_at q [a3, b3]
    conjs { intro; assumption } { intro; assumption } { rewrite [a1, b2]; simp } }
  { intro; have w "word_byte (rounds n) q" { assumption }; unfold_at w [word_byte_def]; note d rounds_is "n" "j"; cases d; note s rounds_sets "n" "j" "q"; cases s
    have a1 "start_at (rounds n) j = 8200" { assumption }; have a2 "done_at (rounds n) j = 8208" { assumption }
    have o "cell 8 (start_at (rounds n) j) q \/ cell 8 (done_at (rounds n) j) q" { assumption }
    have far "8200 <= q" { cases o { have c "cell 8 (start_at (rounds n) j) q" { assumption }; unfold_at c [a1, cell_def]; arith } { have c "cell 8 (done_at (rounds n) j) q" { assumption }; unfold_at c [a2, cell_def]; arith } }
    have r "all_reads (rounds n) q <=> q = 8192 \/ q = 8193" { assumption }; have w2 "all_writes (rounds n) q <=> q = 8192 \/ q = 8193" { assumption }
    rewrite [r, w2]; split >> { intro; have o2 "q = 8192 \/ q = 8193" { assumption }; cases o2 >> arith } }
qed

define loop_poll j (u:mach) = ?x. u = regs (rg 0 0 j x 0) 4140 zero;

define loop_left (u:mach) = ?r. u = regs r 65536 zero;

theorem loop_waits: !n j. j < WORD ==> child_code loop_code loop_act (rounds n) j (loop_poll j) loop_left
proof
  intro; have jw "j < WORD" { assumption }; note h loop_hops; cases h; note d rounds_is "n" "j"; cases d
  have d1 "start_at (rounds n) j = 8200" { assumption }; have d3 "number (rounds n) j = j" { assumption }; have d4 "part_entry (rounds n) j = regs (rg 0 0 j j 0) 4144 zero" { assumption }
  have w "WADD 4140 4 = 4144" { assumption }
  unfold [child_code_def]; split
  { unfold [poll_stop_def]; intro; have pu "loop_poll j u" { assumption }; unfold_at pu [loop_poll_def]; have e "u = regs (rg 0 0 j x 0) 4140 zero" { assumption }
    note k regs_parts "rg 0 0 j x 0" "4140" "zero"; cases k; have bk "bank (regs (rg 0 0 j x 0) 4140 zero) = rg 0 0 j x 0" { assumption }; note kr rg_at "0" "0" "j" "x" "0"; cases kr; have r3 "rg 0 0 j x 0 3 = 8200" { assumption }
    right; exists "4"; exists "3"; conjs
    { rewrite [e]; apply asks_regs; simp [loop_act_def] }
    { rewrite [e, bk, d1, r3] }
    { rewrite [e, d3, d4]; have g "gain (regs (rg 0 0 j x 0) 4140 zero) 4 j = regs (UPDATE (rg 0 0 j x 0) 4 j) (WADD 4140 4) zero" { apply regs_gain; assumption }; rewrite [g, w, rg_x] }
    { intro; have vw "v < WORD" { assumption }; have g "gain (regs (rg 0 0 j x 0) 4140 zero) 4 v = regs (UPDATE (rg 0 0 j x 0) 4 v) (WADD 4140 4) zero" { apply regs_gain; assumption }
      have n7 "~(v = j)" { have z "~(v = number (rounds n) j)" { assumption }; unfold_at z [d3]; assumption }
      note kv rg_at "0" "0" "j" "v" "0"; cases kv
      rewrite [e, g, w, rg_x]; unfold [heads_def]; exists "regs (rg 0 0 j (WSUB v j) 0) 4140 zero"; split
      { have r "reaches loop_code nothing nothing (regs (rg 0 0 j v 0) 4144 zero) (regs (UPDATE (rg 0 0 j v 0) 4 (WSUB v j)) (if v = j then 4152 else 4140) zero)"
        { apply run_loop "loop_code" "rg 0 0 j v 0" "4144" "4148" "4152" "4140" "v" "j" { simp [loop_code_def] } { assumption } { simp [loop_code_def] } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } }
        unfold_at r [rg_x]; have r2 "reaches loop_code nothing nothing (regs (rg 0 0 j v 0) 4144 zero) (regs (rg 0 0 j (WSUB v j) 0) (if v = j then 4152 else 4140) zero)" { assumption }; simp_at r2 [n7]; assumption }
      { unfold [loop_poll_def]; exists "WSUB v j"; simp } } }
  { unfold [alone_stop_def]; intro; have pu "loop_left u" { assumption }; unfold_at pu [loop_left_def]; have e "u = regs r 65536 zero" { assumption }
    left; note k regs_parts "r" "65536" "zero"; cases k; have cn "counter (regs r 65536 zero) = 65536" { assumption }; rewrite [e, cn]; simp [loop_act_def] }
qed

theorem loop_goes: !n j m a. j < WORD ==> m 8192 = a ==> a < 256 ==>
  reaches loop_code (part_reads (rounds n) j) (part_writes (rounds n) j) (placed_on (part_entry (rounds n) j) m) (regs (rg 0 0 j (WSUB j j) (WADD a 1)) 4164 (worked m))
proof
  intro; have jw "j < WORD" { assumption }; note h loop_hops; cases h; note d rounds_is "n" "j"; cases d
  have en "part_entry (rounds n) j = regs (rg 0 0 j j 0) 4144 zero" { assumption }
  note s1 rounds_sets "n" "j" "8192"; cases s1; note s2 rounds_sets "n" "j" "8193"; cases s2
  have rd "part_reads (rounds n) j 8192" { have e "part_reads (rounds n) j 8192 <=> 8192 = 8192" { assumption }; rewrite [e] }
  have wr "part_writes (rounds n) j 8193" { have e "part_writes (rounds n) j 8193 <=> 8193 = 8193" { assumption }; rewrite [e] }
  have ma "m 8192 = a" { assumption }; have w0 "WADD 8192 0 = 8192" { assumption }; have w1 "WADD 8192 1 = 8193" { assumption }
  have sm "MOD (WADD a 1) 256 = result a /\ MOD a 256 = a" { apply small_sum; assumption }; cases sm; have ms "MOD (WADD a 1) 256 = result a" { assumption }
  rewrite [en, regs_on]
  apply reaches_trans "loop_code" "part_reads (rounds n) j" "part_writes (rounds n) j" "regs (rg 0 0 j j 0) 4144 m" "regs (rg 0 0 j (WSUB j j) 0) 4152 m"
  { note k rg_at "0" "0" "j" "j" "0"; cases k
    have r "reaches loop_code (part_reads (rounds n) j) (part_writes (rounds n) j) (regs (rg 0 0 j j 0) 4144 m) (regs (UPDATE (rg 0 0 j j 0) 4 (WSUB j j)) (if j = j then 4152 else 4140) m)"
    { apply run_loop "loop_code" "rg 0 0 j j 0" "4144" "4148" "4152" "4140" "j" "j" { simp [loop_code_def] } { assumption } { simp [loop_code_def] } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } }
    unfold_at r [rg_x]; have r2 "reaches loop_code (part_reads (rounds n) j) (part_writes (rounds n) j) (regs (rg 0 0 j j 0) 4144 m) (regs (rg 0 0 j (WSUB j j) 0) (if j = j then 4152 else 4140) m)" { assumption }; simp_at r2 []; assumption }
  apply go_next "loop_code" "part_reads (rounds n) j" "part_writes (rounds n) j" "regs (rg 0 0 j (WSUB j j) 0) 4152 m" "regs (rg 0 0 j (WSUB j j) a) 4156 m"
  { note k rg_at "0" "0" "j" "WSUB j j" "0"; cases k; have r9 "rg 0 0 j (WSUB j j) 0 9 = 8192" { assumption }; have r5 "rg 0 0 j (WSUB j j) 0 5 = 0" { assumption }
    have s "step (regs (rg 0 0 j (WSUB j j) 0) 4152 m) loop_code (part_reads (rounds n) j) (part_writes (rounds n) j) = regs (UPDATE (rg 0 0 j (WSUB j j) 0) 0 (m 8192)) 4156 m" { apply run_ldrb "loop_code" "rg 0 0 j (WSUB j j) 0" "4152" "4156" "0" "9" "5" "8192" { simp [loop_code_def] } { assumption } { rewrite [r9, r5, w0] } { assumption } }
    rewrite [s, rg_y, ma] }
  apply go_next "loop_code" "part_reads (rounds n) j" "part_writes (rounds n) j" "regs (rg 0 0 j (WSUB j j) a) 4156 m" "regs (rg 0 0 j (WSUB j j) (WADD a 1)) 4160 m"
  { note k rg_at "0" "0" "j" "WSUB j j" "a"; cases k; have r0 "rg 0 0 j (WSUB j j) a 0 = a" { assumption }
    have s "step (regs (rg 0 0 j (WSUB j j) a) 4156 m) loop_code (part_reads (rounds n) j) (part_writes (rounds n) j) = regs (UPDATE (rg 0 0 j (WSUB j j) a) 0 (WADD (rg 0 0 j (WSUB j j) a 0) 1)) 4160 m" { apply run_addi { simp [loop_code_def] } { assumption } }
    rewrite [s, r0, rg_y] }
  apply go_next "loop_code" "part_reads (rounds n) j" "part_writes (rounds n) j" "regs (rg 0 0 j (WSUB j j) (WADD a 1)) 4160 m" "regs (rg 0 0 j (WSUB j j) (WADD a 1)) 4164 (worked m)"
  { note k rg_at "0" "0" "j" "WSUB j j" "WADD a 1"; cases k; have r9 "rg 0 0 j (WSUB j j) (WADD a 1) 9 = 8192" { assumption }; have r7 "rg 0 0 j (WSUB j j) (WADD a 1) 7 = 1" { assumption }; have r0 "rg 0 0 j (WSUB j j) (WADD a 1) 0 = WADD a 1" { assumption }
    have s "step (regs (rg 0 0 j (WSUB j j) (WADD a 1)) 4160 m) loop_code (part_reads (rounds n) j) (part_writes (rounds n) j) = regs (rg 0 0 j (WSUB j j) (WADD a 1)) 4164 (UPDATE m 8193 (MOD (rg 0 0 j (WSUB j j) (WADD a 1) 0) 256))"
    { apply run_strb "loop_code" "rg 0 0 j (WSUB j j) (WADD a 1)" "4160" "4164" "0" "9" "7" "8193" { simp [loop_code_def] } { assumption } { rewrite [r9, r7, w1] } { assumption } }
    rewrite [s, r0, ms]; unfold [worked_def]; rewrite [ma] }
  apply reaches_rule1
qed

theorem tells_with: !act r p m s b v. act p = Last 8 T 2 s ==> r s = b ==> r 2 = v ==> v < WORD ==> tells_word act (regs r p m) b v
proof
  intro; unfold [tells_word_def]; note k regs_parts "r" "p" "m"; cases k; have r2 "r 2 = v" { assumption }; exists "2"; exists "s"; rewrite [h5, h7]; conjs { assumption } { assumption }
  { unfold [aget_def, alim_def]; simp [r2]; apply word_same; assumption }
qed

theorem loop_tells: !n j x y m. j < WORD ==> tells_word loop_act (regs (rg 0 0 j x y) 4164 m) (done_at (rounds n) j) (number (rounds n) j)
proof
  intro; note d rounds_is "n" "j"; cases d; have d1 "done_at (rounds n) j = 8208" { assumption }; have d2 "number (rounds n) j = j" { assumption }; note k rg_at "0" "0" "j" "x" "y"; cases k
  rewrite [d1, d2]; apply tells_with "loop_act" "rg 0 0 j x y" "4164" "m" "6" { simp [loop_act_def] } { assumption } { assumption } { assumption }
qed

theorem loop_done: !n j m a. j < WORD ==> m 8192 = a ==> a < 256 ==> part_ends loop_code loop_act (rounds n) j loop_left m
proof
  intro; note h loop_hops; cases h; have w "WADD 4164 4 = 4168" { assumption }
  unfold [part_ends_def]; exists "regs (rg 0 0 j (WSUB j j) (WADD a 1)) 4164 (worked m)"; conjs { apply loop_goes >> assumption } { apply loop_tells; assumption }
  { rewrite [regs_shed, regs_pass, w]; unfold [heads_def]; exists "regs (rg 0 0 j (WSUB j j) (WADD a 1)) 65536 zero"; split
    { apply go_next "loop_code" "nothing" "nothing" "regs (rg 0 0 j (WSUB j j) (WADD a 1)) 4168 zero" "regs (rg 0 0 j (WSUB j j) (WADD a 1)) 65536 zero" { apply run_ret { simp [loop_code_def] } { note k rg_at "0" "0" "j" "WSUB j j" "WADD a 1"; cases k; assumption } } { apply reaches_rule1 } }
    { unfold [loop_left_def]; exists "rg 0 0 j (WSUB j j) (WADD a 1)"; simp } }
qed
