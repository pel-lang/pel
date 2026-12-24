theorem set_j: !(o1:num -> bool) j i. UPDATE o1 j T i <=> i = j \/ o1 i
proof intro; unfold [UPDATE_def]; by_cases "i = j" { simp [h1] } { simp [h1] } qed

theorem unset_j: !(o1:num -> bool) j i. UPDATE o1 j F i <=> ~(i = j) /\ o1 i
proof intro; unfold [UPDATE_def]; by_cases "i = j" { simp [h1] } { simp [h1] } qed

theorem trio_give: !a b x p q m j s out gave Stop. trio_act p = Last 8 T 2 s ==> UPDATE (lead_regs a b) 4 x s = start_word j ==> WADD p 4 = q ==> child trio j ==> ~gave j ==>
  (!i. out i ==> child trio i /\ ~(i = j)) ==> m (base j) < 256 ==> Stop (lead_at a b x q m) (UPDATE out j T) (UPDATE gave j T) ==>
  give_stop trio_code trio_act trio (polls trio_code (\j. kid_left)) Stop (lead_at a b x p m) out gave
proof
  intro; unfold [give_stop_def]; exists "j"; note d trio_is "j"; cases d; have d1 "start_at trio j = start_word j" { assumption }; have d3 "number trio j = 7" { assumption }
  note k lead_parts2 "a" "b" "x" "p" "m"; cases k; have mm "memory (lead_at a b x p m) = m" { assumption }; have pq "WADD p 4 = q" { assumption }
  note kb lead_bank "a" "b" "x"; cases kb
  have cv "covers (may_see trio out) (part_reads trio j) /\ covers (may_set trio out) (part_writes trio j)" { apply open_part >> assumption }; cases cv
  rewrite [d1, d3, mm]; conjs { assumption } { assumption } { unfold [lead_at_def]; apply tells_regs "trio_act" "UPDATE (lead_regs a b) 4 x" "p" "m" "s" >> assumption } { assumption } { assumption }
  { unfold [polls_def]; apply part_enough { apply trio_decent } { apply trio_done "j" "m" "m (base j)" { simp } { assumption } } }
  { rewrite [lead_pass, pq]; unfold [soon_def]; exists "lead_at a b x q m"; split { apply reaches_rule1 } { assumption } }
qed

theorem trio_take: !a b x p q d e m j s out gave Stop c. trio_act p = First 8 1 4 s ==> UPDATE (lead_regs a b) 4 x s = done_word j ==> WADD p 4 = q ==> child trio j ==> out j ==>
  trio_code q = Sub 4 4 2 ==> WADD q 4 = d ==> trio_code d = Ext (Cbr 1 1 4 18446744073709551608) ==> WADD d 4 = e ==> WADD d 18446744073709551608 = p ==>
  m (base j) = c ==> c < 256 ==>
  (!y. Stop (lead_at a b y p m) out gave) ==>
  soon trio_code trio Stop (lead_at a b (WSUB 7 7) e (finished j m)) (UPDATE out j F) gave ==>
  take_stop trio_code trio_act trio Stop (lead_at a b x p m) out gave
proof
  intro; unfold [take_stop_def]; exists "j"; exists "4"; exists "s"; note k0 trio_is "j"; cases k0; have d1 "done_at trio j = done_word j" { assumption }; have d3 "number trio j = 7" { assumption }
  note k lead_parts2 "a" "b" "x" "p" "m"; cases k; have mm "memory (lead_at a b x p m) = m" { assumption }; have bk "bank (lead_at a b x p m) = UPDATE (lead_regs a b) 4 x" { assumption }; have pq "WADD p 4 = q" { assumption }
  have cj "child trio j" { assumption }
  conjs { assumption } { assumption } { unfold [lead_at_def]; apply asks_regs; assumption } { rewrite [bk, d1]; assumption } { intro; apply trio_apart >> assumption }
  { intro; have g "gain (lead_at a b x p m) 4 w = lead_at a b w (WADD p 4) m" { apply lead_gain; assumption }
    have n7 "~(w = 7)" { have z "~(w = number trio j)" { assumption }; unfold_at z [d3]; assumption }
    rewrite [g, pq]; unfold [soon_def]; exists "lead_at a b (WSUB w 7) p m"; split
    { have r "reaches trio_code (may_see trio out) (may_set trio out) (lead_at a b w q m) (lead_at a b (WSUB w 7) (if w = 7 then e else p) m)" { apply lead_loop "a" "b" "q" "d" "e" "p" "w" >> assumption }; simp_at r [n7]; assumption }
    { have z "!y. Stop (lead_at a b y p m) out gave" { assumption }; apply z } }
  { intro; have pr "part_run trio_code trio_act trio j (memory (lead_at a b x p m)) e'" { assumption }; unfold_at pr [mm]
    have eq "e' = regs (last_regs j c) 4172 (finished j m)" { apply trio_result "j" "m" "c" "e'" >> assumption }
    rewrite [eq, trio_taken, pq]
    have so "soon trio_code trio Stop (lead_at a b (WSUB 7 7) e (finished j m)) (UPDATE out j F) gave" { assumption }; unfold_at so [soon_def]
    unfold [soon_def]; exists "u"; split
    { apply reaches_trans "trio_code" "may_see trio (UPDATE out j F)" "may_set trio (UPDATE out j F)" "lead_at a b 7 q (finished j m)" "lead_at a b (WSUB 7 7) e (finished j m)"
      { have r "reaches trio_code (may_see trio (UPDATE out j F)) (may_set trio (UPDATE out j F)) (lead_at a b 7 q (finished j m)) (lead_at a b (WSUB 7 7) (if 7 = 7 then e else p) (finished j m))" { apply lead_loop "a" "b" "q" "d" "e" "p" "7" >> { assumption | { unfold [WORD_def]; arith } } }; simp_at r []; assumption }
      { assumption } }
    { assumption } }
qed

theorem finished_at: !j m q. finished j m q = (if q = base j + 1 then result (m (base j)) else m q)
proof intro; unfold [finished_def, UPDATE_def]; simp qed

theorem trio_stops: !a b. a < 256 ==> b < 256 ==> stops_on trio_code trio_act trio (polls trio_code (\j. kid_left)) (trio_stop a b)
proof
  intro; note h hops; cases h; note pl places; cases pl
  have la "a < 256" { assumption }; have lb "b < 256" { assumption }
  have b1 "base 1 = 8192" { assumption }; have b2 "base 2 = 8194" { assumption }
  have c1 "child trio 1" { rewrite [trio_child]; left; simp }; have c2 "child trio 2" { rewrite [trio_child]; right; simp }
  unfold [stops_on_def, stops_at_def]; intro
  have sp "trio_stop a b u out gave" { assumption }; unfold_at sp [trio_stop_def]
  have five "(?x m. u = lead_at a b x 4104 m /\ m 8192 = a /\ m 8194 = b /\ (!j. ~out j) /\ (!j. ~gave j)) \/ (?x m. u = lead_at a b x 4108 m /\ m 8192 = a /\ m 8194 = b /\ (!j. out j <=> j = 1) /\ (!j. gave j <=> j = 1)) \/ (?x m. u = lead_at a b x 4112 m /\ m 8192 = a /\ m 8194 = b /\ (!j. out j <=> j = 1 \/ j = 2)) \/ (?x m. u = lead_at a b x 4124 m /\ m 8193 = result a /\ m 8194 = b /\ (!j. out j <=> j = 2)) \/ (?r m. u = regs r 4144 m /\ r 0 = result a /\ r 1 = result b /\ (!j. ~out j))" { assumption }
  cases five
  { right; right; left; have ue "u = lead_at a b x 4104 m" { assumption }; have ma "m 8192 = a" { assumption }; have no "!j. ~out j" { assumption }; have ng "!j. ~gave j" { assumption }
    note kb lead_bank "a" "b" "x"; cases kb; have s1 "start_word 1 = 8200" { assumption }
    rewrite [ue]; apply trio_give "a" "b" "x" "4104" "4108" "m" "1" "3" "out" "gave" { simp [trio_act_def] } { rewrite [s1]; assumption } { assumption } { assumption } { apply ng }
    { intro; have f "~out i" { apply no }; absurd } { rewrite [b1, ma]; assumption }
    { unfold [trio_stop_def]; right; left; exists "x"; exists "m"; conjs { simp } { assumption } { assumption } { intro; rewrite [set_j]; split { intro; have o "j = 1 \/ out j" { assumption }; cases o { assumption } { have f "~out j" { apply no }; absurd } } { intro; left; assumption } }
      { intro; rewrite [set_j]; split { intro; have o "j = 1 \/ gave j" { assumption }; cases o { assumption } { have f "~gave j" { apply ng }; absurd } } { intro; left; assumption } } } }
  { right; right; left; have ue "u = lead_at a b x 4108 m" { assumption }; have mb "m 8194 = b" { assumption }; have oo "!j. out j <=> j = 1" { assumption }; have og "!j. gave j <=> j = 1" { assumption }
    note kb lead_bank "a" "b" "x"; cases kb; have s1 "start_word 2 = 8216" { assumption }
    rewrite [ue]; apply trio_give "a" "b" "x" "4108" "4112" "m" "2" "11" "out" "gave" { simp [trio_act_def] } { rewrite [s1]; assumption } { assumption } { assumption } { rewrite [og]; simp }
    { intro; have o "out i" { assumption }; unfold_at o [oo]; have i1 "i = 1" { assumption }; rewrite [i1]; split { assumption } { simp } } { rewrite [b2, mb]; assumption }
    { unfold [trio_stop_def]; right; right; left; exists "x"; exists "m"; conjs { simp } { assumption } { assumption } { intro; rewrite [set_j, oo]; split { intro; have o "j = 2 \/ j = 1" { assumption }; cases o { right; assumption } { left; assumption } } { intro; have o "j = 1 \/ j = 2" { assumption }; cases o { right; assumption } { left; assumption } } } } }
  { right; right; right; have ue "u = lead_at a b x 4112 m" { assumption }; have ma "m 8192 = a" { assumption }; have mb "m 8194 = b" { assumption }; have oo "!j. out j <=> j = 1 \/ j = 2" { assumption }
    note kb lead_bank "a" "b" "x"; cases kb; have s1 "done_word 1 = 8208" { assumption }
    rewrite [ue]; apply trio_take "a" "b" "x" "4112" "4116" "4120" "4124" "m" "1" "6" "out" "gave" "trio_stop a b" "a" { simp [trio_act_def] } { rewrite [s1]; assumption } { assumption } { assumption } { rewrite [oo]; left; simp }
    { simp [trio_code_def] } { assumption } { simp [trio_code_def] } { assumption } { assumption } { rewrite [b1]; assumption } { assumption }
    { intro; unfold [trio_stop_def]; right; right; left; exists "y"; exists "m"; conjs >> { simp | assumption } }
    { unfold [soon_def]; exists "lead_at a b (WSUB 7 7) 4124 (finished 1 m)"; split { apply reaches_rule1 }
      { unfold [trio_stop_def]; right; right; right; left; exists "WSUB 7 7"; exists "finished 1 m"; conjs { simp } { rewrite [finished_at, b1, ma]; simp } { rewrite [finished_at, b1, ma, mb]; simp }
        { intro; rewrite [unset_j, oo]; split { intro; have n1 "~(j = 1)" { assumption }; have o "j = 1 \/ j = 2" { assumption }; cases o { absurd } { assumption } } { intro; split { arith } { right; assumption } } } } } }
  { right; right; right; have ue "u = lead_at a b x 4124 m" { assumption }; have ma "m 8193 = result a" { assumption }; have mb "m 8194 = b" { assumption }; have oo "!j. out j <=> j = 2" { assumption }
    note kb lead_bank "a" "b" "x"; cases kb; have s1 "done_word 2 = 8224" { assumption }
    have none "!j. ~UPDATE out 2 F j" { intro; have z "UPDATE out 2 F j" { assumption }; unfold_at z [unset_j, oo]; absurd }
    rewrite [ue]; apply trio_take "a" "b" "x" "4124" "4128" "4132" "4136" "m" "2" "12" "out" "gave" "trio_stop a b" "b" { simp [trio_act_def] } { rewrite [s1]; assumption } { assumption } { assumption } { rewrite [oo]; simp }
    { simp [trio_code_def] } { assumption } { simp [trio_code_def] } { assumption } { assumption } { rewrite [b2]; assumption } { assumption }
    { intro; unfold [trio_stop_def]; right; right; right; left; exists "y"; exists "m"; conjs >> { simp | assumption } }
    { have f1 "finished 2 m 8193 = result a" { rewrite [finished_at, b2, mb, ma]; simp }; have f2 "finished 2 m 8195 = result b" { rewrite [finished_at, b2, mb]; simp }
      note k9 lead_bank "a" "b" "WSUB 7 7"; cases k9
      have g7 "UPDATE (lead_regs a b) 4 (WSUB 7 7) 7 = 1" { assumption }; have g9 "UPDATE (lead_regs a b) 4 (WSUB 7 7) 9 = 8192" { assumption }; have g10 "UPDATE (lead_regs a b) 4 (WSUB 7 7) 10 = 8194" { assumption }
      have w1 "WADD 8192 1 = 8193" { assumption }; have w2 "WADD 8194 1 = 8195" { assumption }
      have see1 "may_see trio (UPDATE out 2 F) 8193 /\ may_set trio (UPDATE out 2 F) 8193" { apply open_sets { arith } { arith } { intro; have z "~UPDATE out 2 F j" { apply none }; absurd } }; cases see1
      have see2 "may_see trio (UPDATE out 2 F) 8195 /\ may_set trio (UPDATE out 2 F) 8195" { apply open_sets { arith } { arith } { intro; have z "~UPDATE out 2 F j" { apply none }; absurd } }; cases see2
      unfold [soon_def]; exists "regs (UPDATE (UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a)) 1 (result b)) 4144 (finished 2 m)"; split
      { unfold [lead_at_def]
        apply go_next "trio_code" "may_see trio (UPDATE out 2 F)" "may_set trio (UPDATE out 2 F)" "regs (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 4136 (finished 2 m)" "regs (UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a)) 4140 (finished 2 m)"
        { have s "step (regs (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 4136 (finished 2 m)) trio_code (may_see trio (UPDATE out 2 F)) (may_set trio (UPDATE out 2 F)) = regs (UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (finished 2 m 8193)) 4140 (finished 2 m)" { apply run_ldrb "trio_code" "UPDATE (lead_regs a b) 4 (WSUB 7 7)" "4136" "4140" "0" "9" "7" "8193" { simp [trio_code_def] } { assumption } { rewrite [g9, g7, w1] } { assumption } }; rewrite [s, f1] }
        apply go_next "trio_code" "may_see trio (UPDATE out 2 F)" "may_set trio (UPDATE out 2 F)" "regs (UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a)) 4140 (finished 2 m)" "regs (UPDATE (UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a)) 1 (result b)) 4144 (finished 2 m)"
        { have i10 "UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a) 10 = 8194" { have o "UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a) 10 = UPDATE (lead_regs a b) 4 (WSUB 7 7) 10" { apply update_off; arith }; rewrite [o, g10] }
          have i7 "UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a) 7 = 1" { have o "UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a) 7 = UPDATE (lead_regs a b) 4 (WSUB 7 7) 7" { apply update_off; arith }; rewrite [o, g7] }
          have s "step (regs (UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a)) 4140 (finished 2 m)) trio_code (may_see trio (UPDATE out 2 F)) (may_set trio (UPDATE out 2 F)) = regs (UPDATE (UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a)) 1 (finished 2 m 8195)) 4144 (finished 2 m)" { apply run_ldrb "trio_code" "UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a)" "4140" "4144" "1" "10" "7" "8195" { simp [trio_code_def] } { assumption } { rewrite [i10, i7, w2] } { assumption } }; rewrite [s, f2] }
        apply reaches_rule1 }
      { unfold [trio_stop_def]; right; right; right; right; exists "UPDATE (UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a)) 1 (result b)"; exists "finished 2 m"; conjs { simp } { have o "UPDATE (UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a)) 1 (result b) 0 = UPDATE (UPDATE (lead_regs a b) 4 (WSUB 7 7)) 0 (result a) 0" { apply update_off; arith }; rewrite [o, update_at] } { rewrite [update_at] } { assumption } } } }
  { left; have ue "u = regs r 4144 m" { assumption }; unfold [rest_stop_def]; note k regs_parts "r" "4144" "m"; cases k; have cn "counter (regs r 4144 m) = 4144" { assumption }; rewrite [ue, cn]; split { simp [trio_act_def] } { assumption } }
qed

define trio_start a b = \i:num. Self (if i = 0 then regs (lead_regs a b) 4096 zero else regs (UPDATE (kid_regs i) 4 0) 4148 zero) (\q. 0) 0 0 0 0 0 (\t. F);

theorem trio_free: !a b i. core (trio_start a b i) = (if i = 0 then regs (lead_regs a b) 4096 zero else regs (UPDATE (kid_regs i) 4 0) 4148 zero) /\ seen (trio_start a b i) = (\q. 0) /\ owed (trio_start a b i) = (\t. F) /\
  rfloor (trio_start a b i) = 0 /\ wfloor (trio_start a b i) = 0
proof intro; unfold [trio_start_def]; simp [core_def, seen_def, owed_def, rfloor_def, wfloor_def] qed

define words_clear h = !j. child trio j ==> ~(MOD (load 8 h (start_word j)) WORD = 7) /\ ~(MOD (load 8 h (done_word j)) WORD = 7);

theorem trio_opens: !a b h. words_clear h ==> opening trio_act trio (polls trio_code kid_poll) h no_notes 0 0 (trio_start a b) (regs (lead_regs a b) 4096 h)
proof
  intro; unfold_at h1 [words_clear_def]; note s0 trio_free "a" "b" "0"; cases s0
  have c0 "core (trio_start a b 0) = (if 0 = 0 then regs (lead_regs a b) 4096 zero else regs (UPDATE (kid_regs 0) 4 0) 4148 zero)" { assumption }
  have e0 "seen (trio_start a b 0) = (\q. 0)" { assumption }; have o0 "owed (trio_start a b 0) = (\t. F)" { assumption }
  have c1 "core (trio_start a b 0) = regs (lead_regs a b) 4096 zero" { rewrite [c0]; simp }
  note k regs_parts "lead_regs a b" "4096" "h"; cases k; have mm "memory (regs (lead_regs a b) 4096 h) = h" { assumption }
  have un "!x. ~(MOD (load 8 h x) WORD = 7) ==> unused no_notes 0 h x 7"
  { intro; unfold [unused_def]; split { assumption } { intro; have z "spans (no_notes t) q" { assumption }; unfold_at z [no_notes_def, spans_def]; absurd } }
  unfold [opening_def]; conjs
  { unfold [settled_at_def]; conjs { arith } { arith } { arith } { intro; rewrite [e0]; arith } { intro; have z "owed (trio_start a b 0) t" { assumption }; unfold_at z [o0]; absurd } { intro; arith } }
  { rewrite [c1, regs_shed, regs_shed] }
  { rewrite [mm]; ext; have l "last no_notes 0 x 0" { unfold [last_def]; split { left; simp } { intro; arith } }
    have n "newest no_notes h 0 x = (if 0 = 0 then h x else carries (no_notes 0) x)" { apply newest_is; assumption }; rewrite [n]; simp }
  { intro; note s trio_free "a" "b" "i"; cases s; have e1 "seen (trio_start a b i) = (\q. 0)" { assumption }; rewrite [e1]; arith }
  { intro; have cj "child trio j" { assumption }; have nz "~(j = 0)" { apply child_not "trio"; assumption }
    have cl "~(MOD (load 8 h (start_word j)) WORD = 7) /\ ~(MOD (load 8 h (done_word j)) WORD = 7)" { apply h1; assumption }; cases cl
    note s trio_free "a" "b" "j"; cases s; have o1 "owed (trio_start a b j) = (\t. F)" { assumption }; have c2 "core (trio_start a b j) = (if j = 0 then regs (lead_regs a b) 4096 zero else regs (UPDATE (kid_regs j) 4 0) 4148 zero)" { assumption }
    have c3 "core (trio_start a b j) = regs (UPDATE (kid_regs j) 4 0) 4148 zero" { rewrite [c2]; simp [nz] }
    note d trio_is "j"; cases d; have d1 "start_at trio j = start_word j" { assumption }; have d2 "done_at trio j = done_word j" { assumption }; have d3 "number trio j = 7" { assumption }
    rewrite [d1, d2, d3]; conjs
    { intro; have z2 "owed (trio_start a b j) t" { assumption }; unfold_at z2 [o1]; absurd }
    { unfold [polls_def, heads_def]; exists "regs (UPDATE (kid_regs j) 4 0) 4148 zero"; split { rewrite [c3, regs_shed]; apply reaches_rule1 } { unfold [kid_poll_def]; exists "0"; simp } }
    { apply un; assumption } { apply un; assumption } }
qed

theorem trio_runs: !a b h Y N k. a < 256 ==> b < 256 ==> words_clear h ==>
  late trio_code trio_act h 3 (trio_start a b) no_notes 0 Y N k ==> trio_act (counter (core (Y 0))) = Rest ==>
  bank (core (Y 0)) 0 = result a /\ bank (core (Y 0)) 1 = result b
proof
  intro; note h0 hops; cases h0; have la "a < 256" { assumption }; have lb "b < 256" { assumption }
  have ma "MOD a 256 = a" { arith }; have mb "MOD b 256 = b" { arith }
  have two "parts trio = 3" { unfold [trio_def]; rewrite [parts_def] }
  have lt "late trio_code trio_act h (parts trio) (trio_start a b) no_notes 0 Y N k" { rewrite [two]; assumption }
  have nb "!j. ~blank j" { apply blank_is }
  have r1 "lead_regs a b 1 = a /\ lead_regs a b 5 = 0 /\ lead_regs a b 8 = b /\ lead_regs a b 9 = 8192 /\ lead_regs a b 10 = 8194" { conjs >> simp [lead_regs_def] }; cases r1
  have g1 "lead_regs a b 1 = a" { assumption }; have g5 "lead_regs a b 5 = 0" { assumption }; have g8 "lead_regs a b 8 = b" { assumption }; have g9 "lead_regs a b 9 = 8192" { assumption }; have g10 "lead_regs a b 10 = 8194" { assumption }
  have w1 "WADD 8192 0 = 8192" { assumption }; have w2 "WADD 8194 0 = 8194" { assumption }
  have set1 "may_see trio blank 8192 /\ may_set trio blank 8192" { apply open_sets { arith } { arith } { intro; have z "~blank j" { apply nb }; absurd } }; cases set1
  have set2 "may_see trio blank 8194 /\ may_set trio blank 8194" { apply open_sets { arith } { arith } { intro; have z "~blank j" { apply nb }; absurd } }; cases set2
  have same "UPDATE (lead_regs a b) 4 0 = lead_regs a b" { ext; unfold [UPDATE_def]; by_cases "x = 4" { have x4 "x = 4" { assumption }; simp [x4, lead_regs_def] } { have x4 "~(x = 4)" { assumption }; simp [x4] } }
  have so "soon trio_code trio (trio_stop a b) (regs (lead_regs a b) 4096 h) blank blank"
  { unfold [soon_def]; exists "regs (lead_regs a b) 4104 (UPDATE (UPDATE h 8192 a) 8194 b)"; split
    { apply go_next "trio_code" "may_see trio blank" "may_set trio blank" "regs (lead_regs a b) 4096 h" "regs (lead_regs a b) 4100 (UPDATE h 8192 a)"
      { have s "step (regs (lead_regs a b) 4096 h) trio_code (may_see trio blank) (may_set trio blank) = regs (lead_regs a b) 4100 (UPDATE h 8192 (MOD (lead_regs a b 1) 256))" { apply run_strb "trio_code" "lead_regs a b" "4096" "4100" "1" "9" "5" "8192" { simp [trio_code_def] } { assumption } { rewrite [g9, g5, w1] } { assumption } }; rewrite [s]; rewrite [g1]; rewrite [ma] }
      apply go_next "trio_code" "may_see trio blank" "may_set trio blank" "regs (lead_regs a b) 4100 (UPDATE h 8192 a)" "regs (lead_regs a b) 4104 (UPDATE (UPDATE h 8192 a) 8194 b)"
      { have s "step (regs (lead_regs a b) 4100 (UPDATE h 8192 a)) trio_code (may_see trio blank) (may_set trio blank) = regs (lead_regs a b) 4104 (UPDATE (UPDATE h 8192 a) 8194 (MOD (lead_regs a b 8) 256))" { apply run_strb "trio_code" "lead_regs a b" "4100" "4104" "8" "10" "5" "8194" { simp [trio_code_def] } { assumption } { rewrite [g10, g5, w2] } { assumption } }; rewrite [s]; rewrite [g8]; rewrite [mb] }
      apply reaches_rule1 }
    { unfold [trio_stop_def]; left; exists "0"; exists "UPDATE (UPDATE h 8192 a) 8194 b"; conjs { unfold [lead_at_def]; rewrite [same] } { unfold [UPDATE_def]; simp } { unfold [UPDATE_def]; simp } { assumption } { assumption } } }
  obtain "?v out gave. trio_stop a b v out gave /\ (!j. ~out j) /\ shed v = shed (core (Y 0)) /\ !q. own (all_reads trio) (all_writes trio) q ==> newest N h k q = memory v q"
  { apply block_runs_on "trio_code" "trio_act" "h" "trio" "kid_poll" "\j. kid_left" "trio_stop a b" "trio_start a b" "no_notes" "0" "0" "Y" "N" "k" "regs (lead_regs a b) 4096 h"
    { apply trio_words } { rewrite [two]; arith } { apply trio_decent } { intro; apply trio_waits }
    { apply trio_stops >> assumption } { assumption } { apply trio_opens >> assumption }
    { unfold [honest_def]; exists "trio_start a b 0"; exists "no_notes"; exists "0"; split { apply alone_rule1 }
      { intro; note s trio_free "a" "b" "0"; cases s; have o "owed (trio_start a b 0) = (\t. F)" { assumption }; have z "owed (trio_start a b 0) t" { assumption }; unfold_at z [o]; absurd } }
    { assumption } { assumption } }
  have sv "shed v = shed (core (Y 0))" { assumption }
  have bk "bank v = bank (core (Y 0))" { have x "bank (shed v) = bank (shed (core (Y 0)))" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have pc "counter v = counter (core (Y 0))" { apply shed_counter; assumption }
  have qv "sort (trio_act (counter v)) = 0" { have z "trio_act (counter (core (Y 0))) = Rest" { assumption }; rewrite [pc, z, sort_def] }
  have sp "trio_stop a b v out gave" { assumption }; unfold_at sp [trio_stop_def]
  have five "(?x m. v = lead_at a b x 4104 m /\ m 8192 = a /\ m 8194 = b /\ (!j. ~out j) /\ (!j. ~gave j)) \/ (?x m. v = lead_at a b x 4108 m /\ m 8192 = a /\ m 8194 = b /\ (!j. out j <=> j = 1) /\ (!j. gave j <=> j = 1)) \/ (?x m. v = lead_at a b x 4112 m /\ m 8192 = a /\ m 8194 = b /\ (!j. out j <=> j = 1 \/ j = 2)) \/ (?x m. v = lead_at a b x 4124 m /\ m 8193 = result a /\ m 8194 = b /\ (!j. out j <=> j = 2)) \/ (?r m. v = regs r 4144 m /\ r 0 = result a /\ r 1 = result b /\ (!j. ~out j))" { assumption }
  cases five
  { have ve "v = lead_at a b x 4104 m" { assumption }; note k1 lead_parts2 "a" "b" "x" "4104" "m"; cases k1; have cv "counter (lead_at a b x 4104 m) = 4104" { assumption }; unfold_at qv [ve, cv]; have big "0 < sort (trio_act 4104)" { simp [trio_act_def, sort_def] }; arith }
  { have ve "v = lead_at a b x 4108 m" { assumption }; note k1 lead_parts2 "a" "b" "x" "4108" "m"; cases k1; have cv "counter (lead_at a b x 4108 m) = 4108" { assumption }; unfold_at qv [ve, cv]; have big "0 < sort (trio_act 4108)" { simp [trio_act_def, sort_def] }; arith }
  { have ve "v = lead_at a b x 4112 m" { assumption }; note k1 lead_parts2 "a" "b" "x" "4112" "m"; cases k1; have cv "counter (lead_at a b x 4112 m) = 4112" { assumption }; unfold_at qv [ve, cv]; have big "0 < sort (trio_act 4112)" { simp [trio_act_def, sort_def] }; arith }
  { have ve "v = lead_at a b x 4124 m" { assumption }; note k1 lead_parts2 "a" "b" "x" "4124" "m"; cases k1; have cv "counter (lead_at a b x 4124 m) = 4124" { assumption }; unfold_at qv [ve, cv]; have big "0 < sort (trio_act 4124)" { simp [trio_act_def, sort_def] }; arith }
  { have ve "v = regs r 4144 m" { assumption }; note k1 regs_parts "r" "4144" "m"; cases k1; have bv "bank (regs r 4144 m) = r" { assumption }; unfold_at bk [ve, bv]; have b2 "r = bank (core (Y 0))" { assumption }
    have x0 "r 0 = result a" { assumption }; have x1 "r 1 = result b" { assumption }; unfold_at x0 [b2]; unfold_at x1 [b2]; split >> assumption }
qed
