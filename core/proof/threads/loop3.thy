theorem loop_stops: !a n. a < 256 ==> n < WORD ==> stops_on loop_code loop_act (rounds n) (polls loop_code (\j. loop_left)) (loop_stop a n)
proof
  intro; note h loop_hops; cases h; have nw "n < WORD" { assumption }
  unfold [stops_on_def, stops_at_def]; intro
  have sp "loop_stop a n u out gave" { assumption }; unfold_at sp [loop_stop_def]
  have three "(?i x y m. u = regs (rg a n (i + 1) x y) 4104 m /\ i < n /\ m 8192 = grown a i /\ (!k. ~out k) /\ (!k. gave k ==> k <= i)) \/ (?i x y m. u = regs (rg a n (i + 1) x y) 4108 m /\ i < n /\ m 8192 = grown a i /\ (!k. out k <=> k = i + 1) /\ (!k. gave k ==> k <= i + 1)) \/ (?j x m. u = regs (rg a n j x (grown a n)) 65536 m /\ m 8192 = grown a n /\ (!k. ~out k))" { assumption }
  cases three
  { right; right; left; have ue "u = regs (rg a n (i + 1) x y) 4104 m" { assumption }; have lt "i < n" { assumption }; have ma "m 8192 = grown a i" { assumption }; have no "!k. ~out k" { assumption }; have gi "!k. gave k ==> k <= i" { assumption }
    have nn "WADD i 1 = i + 1 /\ i + 1 < WORD /\ i < WORD" { apply next_number "i" "n" >> assumption }; cases nn; have iw "i + 1 < WORD" { assumption }
    note d rounds_is "n" "i + 1"; cases d; have d1 "start_at (rounds n) (i + 1) = 8200" { assumption }; have d3 "number (rounds n) (i + 1) = i + 1" { assumption }
    note gn grown_next "a" "i"; cases gn; have gl "grown a i < 256" { assumption }
    note k regs_parts "rg a n (i + 1) x y" "4104" "m"; cases k; have mm "memory (regs (rg a n (i + 1) x y) 4104 m) = m" { assumption }; have w0 "WADD 4104 4 = 4108" { assumption }
    note kr rg_at "a" "n" "i + 1" "x" "y"; cases kr
    unfold [give_stop_def]; exists "i + 1"; rewrite [ue, d1, d3, mm]; conjs
    { rewrite [rounds_child]; split >> arith } { intro; have z "i + 1 <= i" { apply gi; assumption }; arith }
    { apply tells_with "loop_act" "rg a n (i + 1) x y" "4104" "m" "3" { simp [loop_act_def] } { assumption } { assumption } { assumption } }
    { unfold [covers_def]; intro; note s rounds_sets "n" "i + 1" "q"; cases s; have rq "part_reads (rounds n) (i + 1) q <=> q = 8192" { assumption }; have hq "part_reads (rounds n) (i + 1) q" { assumption }; unfold_at hq [rq]
      have fr "(may_see (rounds n) out q <=> q = 8192 \/ q = 8193) /\ (may_set (rounds n) out q <=> q = 8192 \/ q = 8193)" { apply rounds_free; assumption }; cases fr
      have e "may_see (rounds n) out q <=> q = 8192 \/ q = 8193" { assumption }; rewrite [e]; left; assumption }
    { unfold [covers_def]; intro; note s rounds_sets "n" "i + 1" "q"; cases s; have rq "part_writes (rounds n) (i + 1) q <=> q = 8193" { assumption }; have hq "part_writes (rounds n) (i + 1) q" { assumption }; unfold_at hq [rq]
      have fr "(may_see (rounds n) out q <=> q = 8192 \/ q = 8193) /\ (may_set (rounds n) out q <=> q = 8192 \/ q = 8193)" { apply rounds_free; assumption }; cases fr
      have e "may_set (rounds n) out q <=> q = 8192 \/ q = 8193" { assumption }; rewrite [e]; right; assumption }
    { unfold [polls_def]; apply part_enough { apply loop_decent } { apply loop_done "n" "i + 1" "m" "grown a i" >> assumption } }
    { rewrite [regs_pass, w0]; unfold [soon_def]; exists "regs (rg a n (i + 1) x y) 4108 m"; split { apply reaches_rule1 }
      { unfold [loop_stop_def]; right; left; exists "i"; exists "x"; exists "y"; exists "m"; conjs { simp } { assumption } { assumption }
        { intro; rewrite [set_j]; split { intro; have o "k = i + 1 \/ out k" { assumption }; cases o { assumption } { have f "~out k" { apply no }; absurd } } { intro; left; assumption } }
        { intro; have z "UPDATE gave (i + 1) T k" { assumption }; unfold_at z [set_j]; have o "k = i + 1 \/ gave k" { assumption }; cases o { arith } { have q "k <= i" { apply gi; assumption }; arith } } } } }
  { right; right; right; have ue "u = regs (rg a n (i + 1) x y) 4108 m" { assumption }; have lt "i < n" { assumption }; have ma "m 8192 = grown a i" { assumption }; have oo "!k. out k <=> k = i + 1" { assumption }; have gi "!k. gave k ==> k <= i + 1" { assumption }
    have nn "WADD i 1 = i + 1 /\ i + 1 < WORD /\ i < WORD" { apply next_number "i" "n" >> assumption }; cases nn; have iw "i + 1 < WORD" { assumption }
    note d rounds_is "n" "i + 1"; cases d; have d2 "done_at (rounds n) (i + 1) = 8208" { assumption }; have d3 "number (rounds n) (i + 1) = i + 1" { assumption }
    note gn grown_next "a" "i"; cases gn; have gl "grown a i < 256" { assumption }; have gr "result (grown a i) = grown a (i + 1)" { assumption }
    note k regs_parts "rg a n (i + 1) x y" "4108" "m"; cases k; have mm "memory (regs (rg a n (i + 1) x y) 4108 m) = m" { assumption }; have bk "bank (regs (rg a n (i + 1) x y) 4108 m) = rg a n (i + 1) x y" { assumption }; have w0 "WADD 4108 4 = 4112" { assumption }
    note kr rg_at "a" "n" "i + 1" "x" "y"; cases kr
    unfold [take_stop_def]; exists "i + 1"; exists "4"; exists "6"; rewrite [ue, d2, d3, mm, bk]; conjs
    { rewrite [rounds_child]; split >> arith } { rewrite [oo] } { apply asks_regs; simp [loop_act_def] } { assumption }
    { intro; have z "out i'" { assumption }; unfold_at z [oo]; assumption }
    { intro; have wv "w < WORD" { assumption }; have g "gain (regs (rg a n (i + 1) x y) 4108 m) 4 w = regs (UPDATE (rg a n (i + 1) x y) 4 w) (WADD 4108 4) m" { apply regs_gain; assumption }
      rewrite [g, w0, rg_x]; unfold [soon_def]; exists "regs (rg a n (i + 1) (WSUB w (i + 1)) y) 4108 m"; split
      { note kw rg_at "a" "n" "i + 1" "w" "y"; cases kw
        have r "reaches loop_code (may_see (rounds n) out) (may_set (rounds n) out) (regs (rg a n (i + 1) w y) 4112 m) (regs (UPDATE (rg a n (i + 1) w y) 4 (WSUB w (i + 1))) (if w = i + 1 then 4120 else 4108) m)"
        { apply run_loop "loop_code" "rg a n (i + 1) w y" "4112" "4116" "4120" "4108" "w" "i + 1" { simp [loop_code_def] } { assumption } { simp [loop_code_def] } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } }
        have n7 "~(w = i + 1)" { assumption }; unfold_at r [rg_x]; have r2 "reaches loop_code (may_see (rounds n) out) (may_set (rounds n) out) (regs (rg a n (i + 1) w y) 4112 m) (regs (rg a n (i + 1) (WSUB w (i + 1)) y) (if w = i + 1 then 4120 else 4108) m)" { assumption }; simp_at r2 [n7]; assumption }
      { unfold [loop_stop_def]; right; left; exists "i"; exists "WSUB w (i + 1)"; exists "y"; exists "m"; conjs >> { assumption | simp } } }
    { intro; have eq "e = regs (rg 0 0 (i + 1) (WSUB (i + 1) (i + 1)) (WADD (grown a i) 1)) 4164 (worked m)" { apply part_end "loop_code" "loop_act" "rounds n" "i + 1" "m" { apply loop_decent } { apply loop_goes >> assumption } { apply loop_tells; assumption } { assumption } }
      have w1 "worked m 8192 = grown a i /\ worked m 8193 = result (grown a i)" { apply worked_at; assumption }; cases w1
      have w2 "worked m 8193 = grown a (i + 1)" { have ww "worked m 8193 = result (grown a i)" { assumption }; rewrite [ww]; assumption }
      have tk "taken_back (rounds n) (i + 1) (regs (rg a n (i + 1) x y) 4108 m) (regs (rg 0 0 (i + 1) (WSUB (i + 1) (i + 1)) (WADD (grown a i) 1)) 4164 (worked m)) 4 = regs (rg a n (i + 1) (i + 1) y) 4112 (worked m)" { apply loop_taken; assumption }
      have fre "!k. ~UPDATE out (i + 1) F k" { intro; have z "UPDATE out (i + 1) F k" { assumption }; unfold_at z [unset_j, oo]; absurd }
      have f1 "(may_see (rounds n) (UPDATE out (i + 1) F) 8193 <=> 8193 = 8192 \/ 8193 = 8193) /\ (may_set (rounds n) (UPDATE out (i + 1) F) 8193 <=> 8193 = 8192 \/ 8193 = 8193)" { apply rounds_free; assumption }; cases f1
      have f2 "(may_see (rounds n) (UPDATE out (i + 1) F) 8192 <=> 8192 = 8192 \/ 8192 = 8193) /\ (may_set (rounds n) (UPDATE out (i + 1) F) 8192 <=> 8192 = 8192 \/ 8192 = 8193)" { apply rounds_free; assumption }; cases f2
      have see "may_see (rounds n) (UPDATE out (i + 1) F) 8193" { have e1 "may_see (rounds n) (UPDATE out (i + 1) F) 8193 <=> 8193 = 8192 \/ 8193 = 8193" { assumption }; rewrite [e1]; right; simp }
      have put "may_set (rounds n) (UPDATE out (i + 1) F) 8192" { have e1 "may_set (rounds n) (UPDATE out (i + 1) F) 8192 <=> 8192 = 8192 \/ 8192 = 8193" { assumption }; rewrite [e1]; left; simp }
      note ka rg_at "a" "n" "i + 1" "i + 1" "y"; cases ka
      have g1 "reaches loop_code (may_see (rounds n) (UPDATE out (i + 1) F)) (may_set (rounds n) (UPDATE out (i + 1) F)) (regs (rg a n (i + 1) (i + 1) y) 4112 (worked m)) (regs (rg a n (i + 1) (WSUB (i + 1) (i + 1)) y) 4120 (worked m))"
      { have r "reaches loop_code (may_see (rounds n) (UPDATE out (i + 1) F)) (may_set (rounds n) (UPDATE out (i + 1) F)) (regs (rg a n (i + 1) (i + 1) y) 4112 (worked m)) (regs (UPDATE (rg a n (i + 1) (i + 1) y) 4 (WSUB (i + 1) (i + 1))) (if i + 1 = i + 1 then 4120 else 4108) (worked m))"
        { apply run_loop "loop_code" "rg a n (i + 1) (i + 1) y" "4112" "4116" "4120" "4108" "i + 1" "i + 1" { simp [loop_code_def] } { assumption } { simp [loop_code_def] } { assumption } { assumption } { assumption } { assumption } { assumption } { assumption } }
        unfold_at r [rg_x]; have r2 "reaches loop_code (may_see (rounds n) (UPDATE out (i + 1) F)) (may_set (rounds n) (UPDATE out (i + 1) F)) (regs (rg a n (i + 1) (i + 1) y) 4112 (worked m)) (regs (rg a n (i + 1) (WSUB (i + 1) (i + 1)) y) (if i + 1 = i + 1 then 4120 else 4108) (worked m))" { assumption }; simp_at r2 []; assumption }
      have g2 "reaches loop_code (may_see (rounds n) (UPDATE out (i + 1) F)) (may_set (rounds n) (UPDATE out (i + 1) F)) (regs (rg a n (i + 1) (WSUB (i + 1) (i + 1)) y) 4120 (worked m)) (if n = i + 1 then regs (rg a n (i + 1) 0 (grown a (i + 1))) 65536 (UPDATE (worked m) 8192 (grown a (i + 1))) else regs (rg a n (i + 2) (WSUB n (i + 1)) (grown a (i + 1))) 4104 (UPDATE (worked m) 8192 (grown a (i + 1))))" { apply loop_tail >> assumption }
      rewrite [eq, tk]; unfold [soon_def]; exists "if n = i + 1 then regs (rg a n (i + 1) 0 (grown a (i + 1))) 65536 (UPDATE (worked m) 8192 (grown a (i + 1))) else regs (rg a n (i + 2) (WSUB n (i + 1)) (grown a (i + 1))) 4104 (UPDATE (worked m) 8192 (grown a (i + 1)))"; split
      { apply reaches_trans "loop_code" "may_see (rounds n) (UPDATE out (i + 1) F)" "may_set (rounds n) (UPDATE out (i + 1) F)" "regs (rg a n (i + 1) (i + 1) y) 4112 (worked m)" "regs (rg a n (i + 1) (WSUB (i + 1) (i + 1)) y) 4120 (worked m)" >> assumption }
      { unfold [loop_stop_def]; by_cases "n = i + 1"
        { have yes "n = i + 1" { assumption }; have yt "n = i + 1 <=> T" { split { intro; simp } { intro; assumption } }; right; right; exists "i + 1"; exists "0"; exists "UPDATE (worked m) 8192 (grown a (i + 1))"; have gg "grown a n = grown a (i + 1)" { rewrite [yes] }
          rewrite [yt, cond_true, gg]; conjs { simp } { rewrite [update_at] } { assumption } }
        { have no "~(n = i + 1)" { assumption }; left; exists "i + 1"; exists "WSUB n (i + 1)"; exists "grown a (i + 1)"; exists "UPDATE (worked m) 8192 (grown a (i + 1))"; have ij "i + 1 + 1 = i + 2" { arith }
          rewrite [ij]; conjs { simp [no] } { arith } { rewrite [update_at] } { assumption } { assumption } } } } }
  { left; have ue "u = regs (rg a n j x (grown a n)) 65536 m" { assumption }; unfold [rest_stop_def]; note k regs_parts "rg a n j x (grown a n)" "65536" "m"; cases k
    have cn "counter (regs (rg a n j x (grown a n)) 65536 m) = 65536" { assumption }; rewrite [ue, cn]; split { simp [loop_act_def] } { assumption } }
qed
