define result a = MOD (a + 1) 256;

define duo_stop a (u:mach) out gave =
  ((?x y m. u = at_place a x y 4100 m /\ m 8192 = a /\ out = blank /\ gave = blank) \/
   (?x y m. u = at_place a x y 4104 m /\ m 8192 = a /\ out = UPDATE blank 1 T /\ gave = UPDATE blank 1 T) \/
   (?x m. u = at_place a x (m 8193) 65536 m /\ m 8192 = a /\ m 8193 = result a /\ (!j. ~out j)));

define worked m = UPDATE m 8193 (result (m 8192));

theorem small_sum: !a. a < 256 ==> MOD (WADD a 1) 256 = result a /\ MOD a 256 = a
proof intro; unfold [result_def, WADD_def, WORD_def]; split { have e "MOD (a + 1) 18446744073709551616 = a + 1" { arith }; rewrite [e] } { arith } qed

theorem part_goes: !m a. m 8192 = a ==> a < 256 ==>
  reaches pair_code (part_reads duo 1) (part_writes duo 1) (placed_on (part_entry duo 1) m) (at_place 0 (WSUB 7 7) (WADD a 1) 4148 (worked m))
proof
  intro; note c code_at; note h hop; cases c; cases h; note d duo_is "1"; cases d
  have en "part_entry duo 1 = at_place 0 7 0 4128 zero" { assumption }
  note s1 duo_sets "1" "8192"; cases s1; note s2 duo_sets "1" "8193"; cases s2
  have rd "part_reads duo 1 8192" { have e "part_reads duo 1 8192 <=> 8192 = 8192" { assumption }; rewrite [e] }
  have wr "part_writes duo 1 8193" { have e "part_writes duo 1 8193 <=> 8193 = 8193" { assumption }; rewrite [e] }
  have ma "m 8192 = a" { assumption }
  have sm "MOD (WADD a 1) 256 = result a /\ MOD a 256 = a" { apply small_sum; assumption }; cases sm
  have ms "MOD (WADD a 1) 256 = result a" { assumption }
  rewrite [en, place_on]
  apply reaches_trans "pair_code" "part_reads duo 1" "part_writes duo 1" "at_place 0 7 0 4128 m" "at_place 0 (WSUB 7 7) 0 4136 m"
  { have r "reaches pair_code (part_reads duo 1) (part_writes duo 1) (at_place 0 7 0 4128 m) (at_place 0 (WSUB 7 7) 0 (if 7 = 7 then 4136 else 4124) m)" { apply poll_back "0" "0" "m" "4128" "4132" "4124" "4136" >> { assumption | { unfold [WORD_def]; arith } } }
    simp_at r []; assumption }
  apply go_next "pair_code" "part_reads duo 1" "part_writes duo 1" "at_place 0 (WSUB 7 7) 0 4136 m" "at_place 0 (WSUB 7 7) a 4140 m" { have s "step (at_place 0 (WSUB 7 7) 0 4136 m) pair_code (part_reads duo 1) (part_writes duo 1) = at_place 0 (WSUB 7 7) (m 8192) 4140 m" { apply at_4136; assumption }; rewrite [s, ma] }
  apply go_next "pair_code" "part_reads duo 1" "part_writes duo 1" "at_place 0 (WSUB 7 7) a 4140 m" "at_place 0 (WSUB 7 7) (WADD a 1) 4144 m" { apply at_4140 }
  apply go_next "pair_code" "part_reads duo 1" "part_writes duo 1" "at_place 0 (WSUB 7 7) (WADD a 1) 4144 m" "at_place 0 (WSUB 7 7) (WADD a 1) 4148 (worked m)" { have s "step (at_place 0 (WSUB 7 7) (WADD a 1) 4144 m) pair_code (part_reads duo 1) (part_writes duo 1) = at_place 0 (WSUB 7 7) (WADD a 1) 4148 (UPDATE m 8193 (MOD (WADD a 1) 256))" { apply at_4144; assumption }; rewrite [s, ms]; unfold [worked_def]; rewrite [ma] }
  apply reaches_rule1
qed

theorem part_tells: !y m x. tells_word pair_act (at_place 0 x y 4148 m) (done_at duo 1) (number duo 1)
proof
  intro; note a act_at; cases a; note d duo_is "1"; cases d; have d1 "done_at duo 1 = 8208" { assumption }; have d2 "number duo 1 = 7" { assumption }
  rewrite [d1, d2]; apply tells_at "0" "x" "y" "4148" "m" "6" "8208" { assumption } { simp [homes_def] }
qed

theorem part_done: !m a. m 8192 = a ==> a < 256 ==> part_ends pair_code pair_act duo 1 duo_left m
proof
  intro; note h hop; cases h; have w "WADD 4148 4 = 4152" { assumption }
  unfold [part_ends_def]; exists "at_place 0 (WSUB 7 7) (WADD a 1) 4148 (worked m)"; conjs { apply part_goes >> assumption } { apply part_tells }
  { rewrite [place_shed, place_pass, w]; unfold [heads_def]; exists "at_place 0 (WSUB 7 7) (WADD a 1) 65536 zero"; split { apply go_next "pair_code" "nothing" "nothing" "at_place 0 (WSUB 7 7) (WADD a 1) 4152 zero" "at_place 0 (WSUB 7 7) (WADD a 1) 65536 zero" { apply at_ret; simp [pair_code_def] } { apply reaches_rule1 } } { unfold [duo_left_def]; exists "WSUB 7 7"; exists "WADD a 1"; simp } }
qed

theorem set_once: !q. UPDATE blank 1 T q <=> q = 1
proof intro; unfold [UPDATE_def, blank_def]; by_cases "q = 1" { simp [h1] } { simp [h1] } qed

theorem set_back_is: !q. UPDATE (UPDATE blank 1 T) 1 F q <=> F
proof intro; unfold [UPDATE_def, blank_def]; by_cases "q = 1" { simp [h1] } { simp [h1] } qed

theorem set_back: !q. ~UPDATE (UPDATE blank 1 T) 1 F q
proof simp [set_back_is] qed

theorem free_set: !out q. (!j. ~out j) ==> (may_see duo out q <=> q = 8192 \/ q = 8193) /\ (may_set duo out q <=> q = 8192 \/ q = 8193)
proof
  intro; unfold [may_see_def, may_set_def]; note s duo_sets "1" "q"; cases s
  have r "all_reads duo q <=> q = 8192 \/ q = 8193" { assumption }; have w "all_writes duo q <=> q = 8192 \/ q = 8193" { assumption }
  rewrite [r, w]; split >> split >> { { intro; assumption } | { intro; split { assumption } { intro; have no "~out j" { apply h1 }; absurd } } }
qed

theorem taken_is: !a x y m p b c. taken_back duo 1 (at_place a x y p m) (at_place 0 b c 4148 (worked m)) 4 = at_place a 7 y (WADD p 4) (worked m)
proof
  intro; unfold [taken_back_def]; note d duo_is "1"; cases d; have d3 "number duo 1 = 7" { assumption }
  note k place_parts "a" "x" "y" "p" "m"; cases k; have mm "memory (at_place a x y p m) = m" { assumption }
  note k2 place_parts "0" "b" "c" "4148" "worked m"; cases k2; have mw "memory (at_place 0 b c 4148 (worked m)) = worked m" { assumption }
  have g "(\q. if part_writes duo 1 q then worked m q else m q) = worked m"
  { ext; note s duo_sets "1" "x'"; cases s; have wq "part_writes duo 1 x' <=> x' = 8193" { assumption }; rewrite [wq]; unfold [worked_def, UPDATE_def]; by_cases "x' = 8193" { simp [h15] } { simp [h15] } }
  rewrite [d3, mm, mw, g, place_on]; apply place_gain; unfold [WORD_def]; arith
qed

theorem worked_at: !m a. m 8192 = a ==> worked m 8192 = a /\ worked m 8193 = result a
proof intro; unfold [worked_def, UPDATE_def]; simp [h1] qed

theorem duo_stops: !a. a < 256 ==> stops_on pair_code pair_act duo (polls pair_code (\j. duo_left)) (duo_stop a)
proof
  intro; note c code_at; note ac act_at; note h hop; cases c; cases ac; cases h
  have nb "!j. ~blank j" { apply blank_is }
  note d duo_is "1"; cases d
  have d1 "start_at duo 1 = 8200" { assumption }; have d2 "done_at duo 1 = 8208" { assumption }; have d3 "number duo 1 = 7" { assumption }
  have one "child duo 1" { rewrite [duo_child] }
  have la "a < 256" { assumption }
  unfold [stops_on_def, stops_at_def]; intro
  have sp "duo_stop a u out gave" { assumption }; unfold_at sp [duo_stop_def]
  have three "(?x y m. u = at_place a x y 4100 m /\ m 8192 = a /\ out = blank /\ gave = blank) \/ (?x y m. u = at_place a x y 4104 m /\ m 8192 = a /\ out = UPDATE blank 1 T /\ gave = UPDATE blank 1 T) \/ (?x m. u = at_place a x (m 8193) 65536 m /\ m 8192 = a /\ m 8193 = result a /\ (!j. ~out j))" { assumption }
  cases three
  { right; right; left; have ue "u = at_place a x y 4100 m" { assumption }; have oe "out = blank" { assumption }; have ge "gave = blank" { assumption }; have ma "m 8192 = a" { assumption }
    note k place_parts "a" "x" "y" "4100" "m"; cases k; have mm "memory (at_place a x y 4100 m) = m" { assumption }; have w0 "WADD 4100 4 = 4104" { assumption }
    unfold [give_stop_def]; exists "1"; rewrite [ue, oe, ge, d1, d3, mm]; conjs
    { assumption } { apply nb } { apply tells_at "a" "x" "y" "4100" "m" "3" "8200" { assumption } { simp [homes_def] } }
    { unfold [covers_def]; intro; note s duo_sets "1" "q"; cases s; have rq "part_reads duo 1 q <=> q = 8192" { assumption }; have hq "part_reads duo 1 q" { assumption }; unfold_at hq [rq]
      have fr "(may_see duo blank q <=> q = 8192 \/ q = 8193) /\ (may_set duo blank q <=> q = 8192 \/ q = 8193)" { apply free_set; assumption }; cases fr
      have e "may_see duo blank q <=> q = 8192 \/ q = 8193" { assumption }; rewrite [e]; left; assumption }
    { unfold [covers_def]; intro; note s duo_sets "1" "q"; cases s; have rq "part_writes duo 1 q <=> q = 8193" { assumption }; have hq "part_writes duo 1 q" { assumption }; unfold_at hq [rq]
      have fr "(may_see duo blank q <=> q = 8192 \/ q = 8193) /\ (may_set duo blank q <=> q = 8192 \/ q = 8193)" { apply free_set; assumption }; cases fr
      have e "may_set duo blank q <=> q = 8192 \/ q = 8193" { assumption }; rewrite [e]; right; assumption }
    { unfold [polls_def]; apply part_enough { apply pair_decent } { apply part_done "m" "a" >> assumption } }
    { rewrite [place_pass, w0]; unfold [soon_def]; exists "at_place a x y 4104 m"; split { apply reaches_rule1 }
      { unfold [duo_stop_def]; right; left; exists "x"; exists "y"; exists "m"; conjs >> { assumption | simp } } } }
  { right; right; right; have ue "u = at_place a x y 4104 m" { assumption }; have oe "out = UPDATE blank 1 T" { assumption }; have ge "gave = UPDATE blank 1 T" { assumption }; have ma "m 8192 = a" { assumption }
    note k place_parts "a" "x" "y" "4104" "m"; cases k; have mm "memory (at_place a x y 4104 m) = m" { assumption }; have bk "bank (at_place a x y 4104 m) = homes a x y" { assumption }; have w0 "WADD 4104 4 = 4108" { assumption }
    unfold [take_stop_def]; exists "1"; exists "4"; exists "6"; rewrite [ue, oe, ge, d2, d3, mm, bk]; conjs
    { assumption } { rewrite [set_once] } { apply asks_at; assumption } { simp [homes_def] } { intro; note ci duo_child "i"; have z "child duo i" { assumption }; unfold_at z [ci]; assumption }
    { intro; have g "gain (at_place a x y 4104 m) 4 w = at_place a w y (WADD 4104 4) m" { apply place_gain; assumption }
      rewrite [g, w0]; unfold [soon_def]; exists "at_place a (WSUB w 7) y 4104 m"; split
      { have r "reaches pair_code (may_see duo (UPDATE blank 1 T)) (may_set duo (UPDATE blank 1 T)) (at_place a w y 4108 m) (at_place a (WSUB w 7) y (if w = 7 then 4116 else 4104) m)" { apply poll_back "a" "y" "m" "4108" "4112" "4104" "4116" >> assumption }
        have n7 "~(w = 7)" { assumption }; simp_at r [n7]; assumption }
      { unfold [duo_stop_def]; right; left; exists "WSUB w 7"; exists "y"; exists "m"; conjs >> { assumption | simp } } }
    { intro; have eq "e = at_place 0 (WSUB 7 7) (WADD a 1) 4148 (worked m)" { apply part_end "pair_code" "pair_act" "duo" "1" "m" { apply pair_decent } { apply part_goes >> assumption } { apply part_tells } { assumption } }
      have w1 "worked m 8192 = a /\ worked m 8193 = result a" { apply worked_at; assumption }; cases w1
      rewrite [eq, taken_is, w0]; unfold [soon_def]; exists "at_place a (WSUB 7 7) (worked m 8193) 65536 (worked m)"; split
      { apply reaches_trans "pair_code" "may_see duo (UPDATE (UPDATE blank 1 T) 1 F)" "may_set duo (UPDATE (UPDATE blank 1 T) 1 F)" "at_place a 7 y 4108 (worked m)" "at_place a (WSUB 7 7) y 4116 (worked m)"
        { have r "reaches pair_code (may_see duo (UPDATE (UPDATE blank 1 T) 1 F)) (may_set duo (UPDATE (UPDATE blank 1 T) 1 F)) (at_place a 7 y 4108 (worked m)) (at_place a (WSUB 7 7) y (if 7 = 7 then 4116 else 4104) (worked m))" { apply poll_back "a" "y" "worked m" "4108" "4112" "4104" "4116" >> { assumption | { unfold [WORD_def]; arith } } }
          simp_at r []; assumption }
        apply go_next "pair_code" "may_see duo (UPDATE (UPDATE blank 1 T) 1 F)" "may_set duo (UPDATE (UPDATE blank 1 T) 1 F)" "at_place a (WSUB 7 7) y 4116 (worked m)" "at_place a (WSUB 7 7) (worked m 8193) 4120 (worked m)"
        { apply at_4116; have fr "(may_see duo (UPDATE (UPDATE blank 1 T) 1 F) 8193 <=> 8193 = 8192 \/ 8193 = 8193) /\ (may_set duo (UPDATE (UPDATE blank 1 T) 1 F) 8193 <=> 8193 = 8192 \/ 8193 = 8193)" { apply free_set; apply set_back }; cases fr
          have e1 "may_see duo (UPDATE (UPDATE blank 1 T) 1 F) 8193 <=> 8193 = 8192 \/ 8193 = 8193" { assumption }; rewrite [e1]; right; simp }
        apply go_next "pair_code" "may_see duo (UPDATE (UPDATE blank 1 T) 1 F)" "may_set duo (UPDATE (UPDATE blank 1 T) 1 F)" "at_place a (WSUB 7 7) (worked m 8193) 4120 (worked m)" "at_place a (WSUB 7 7) (worked m 8193) 65536 (worked m)" { apply at_ret; simp [pair_code_def] }
        apply reaches_rule1 }
      { unfold [duo_stop_def]; right; right; exists "WSUB 7 7"; exists "worked m"; conjs { simp } { assumption } { assumption } { apply set_back } } } }
  { left; have ue "u = at_place a x (m 8193) 65536 m" { assumption }; unfold [rest_stop_def]; note k place_parts "a" "x" "m 8193" "65536" "m"; cases k
    have cn "counter (at_place a x (m 8193) 65536 m) = 65536" { assumption }; rewrite [ue, cn]; split >> assumption }
qed

define pair_start a = \i:num. Self (if i = 0 then at_place a 0 0 4096 zero else at_place 0 0 0 4124 zero) (\q. 0) 0 0 0 0 0 (\t. F);

define no_notes = \t:num. Note 0 (\q. F) (\q. 0);

theorem start_is_free: !a i. core (pair_start a i) = (if i = 0 then at_place a 0 0 4096 zero else at_place 0 0 0 4124 zero) /\ seen (pair_start a i) = (\q. 0) /\ owed (pair_start a i) = (\t. F) /\
  rfloor (pair_start a i) = 0 /\ wfloor (pair_start a i) = 0
proof intro; unfold [pair_start_def]; simp [core_def, seen_def, owed_def, rfloor_def, wfloor_def] qed

theorem duo_opens: !a h. ~(MOD (load 8 h 8200) WORD = 7) ==> ~(MOD (load 8 h 8208) WORD = 7) ==>
  opening pair_act duo (polls pair_code (\j. duo_poll)) h no_notes 0 0 (pair_start a) (at_place a 0 0 4096 h)
proof
  intro; note s0 start_is_free "a" "0"; cases s0
  have c0 "core (pair_start a 0) = (if 0 = 0 then at_place a 0 0 4096 zero else at_place 0 0 0 4124 zero)" { assumption }
  have e0 "seen (pair_start a 0) = (\q. 0)" { assumption }; have o0 "owed (pair_start a 0) = (\t. F)" { assumption }
  have c1 "core (pair_start a 0) = at_place a 0 0 4096 zero" { rewrite [c0]; simp }
  note k place_parts "a" "0" "0" "4096" "h"; cases k; have mm "memory (at_place a 0 0 4096 h) = h" { assumption }
  have un "!x. ~(MOD (load 8 h x) WORD = 7) ==> unused no_notes 0 h x 7"
  { intro; unfold [unused_def]; split { assumption } { intro; have z "spans (no_notes t) q" { assumption }; unfold_at z [no_notes_def, spans_def]; absurd } }
  unfold [opening_def]; conjs
  { unfold [settled_at_def]; conjs { arith } { arith } { arith } { intro; rewrite [e0] ; arith } { intro; have z "owed (pair_start a 0) t" { assumption }; unfold_at z [o0]; absurd } { intro; arith } }
  { rewrite [c1, place_shed, place_shed] }
  { rewrite [mm]; ext; have l "last no_notes 0 x 0" { unfold [last_def]; split { left; simp } { intro; arith } }
    have n "newest no_notes h 0 x = (if 0 = 0 then h x else carries (no_notes 0) x)" { apply newest_is; assumption }; rewrite [n]; simp }
  { intro; note s start_is_free "a" "i"; cases s; have e1 "seen (pair_start a i) = (\q. 0)" { assumption }; rewrite [e1]; arith }
  { intro; note ci duo_child "j"; have z "child duo j" { assumption }; unfold_at z [ci]; have j1 "j = 1" { assumption }
    note s start_is_free "a" "j"; cases s; have o1 "owed (pair_start a j) = (\t. F)" { assumption }; have c2 "core (pair_start a j) = (if j = 0 then at_place a 0 0 4096 zero else at_place 0 0 0 4124 zero)" { assumption }
    note d duo_is "j"; cases d; have d1 "start_at duo j = 8200" { assumption }; have d2 "done_at duo j = 8208" { assumption }; have d3 "number duo j = 7" { assumption }
    rewrite [d1, d2, d3]; conjs
    { intro; have z2 "owed (pair_start a j) t" { assumption }; unfold_at z2 [o1]; absurd }
    { unfold [polls_def, heads_def]; exists "at_place 0 0 0 4124 zero"; split
      { note s3 start_is_free "a" "1"; cases s3; have c3 "core (pair_start a 1) = (if 1 = 0 then at_place a 0 0 4096 zero else at_place 0 0 0 4124 zero)" { assumption }
        have c4 "core (pair_start a 1) = at_place 0 0 0 4124 zero" { rewrite [c3]; simp }
        rewrite [j1, c4, place_shed]; apply reaches_rule1 } { unfold [duo_poll_def]; exists "0"; simp } }
    { apply un; assumption } { apply un; assumption } }
qed

theorem pair_runs: !a h Y N k. a < 256 ==> ~(MOD (load 8 h 8200) WORD = 7) ==> ~(MOD (load 8 h 8208) WORD = 7) ==>
  late pair_code pair_act h 2 (pair_start a) no_notes 0 Y N k ==> pair_act (counter (core (Y 0))) = Rest ==>
  bank (core (Y 0)) 0 = result a /\ newest N h k 8192 = a /\ newest N h k 8193 = result a
proof
  intro; note h0 hop; cases h0; have w0 "WADD 4096 4 = 4100" { assumption }
  have la "a < 256" { assumption }
  have sm "MOD (WADD a 1) 256 = result a /\ MOD a 256 = a" { apply small_sum; assumption }; cases sm; have ma "MOD a 256 = a" { assumption }
  have two "parts duo = 2" { unfold [duo_def]; rewrite [parts_def] }
  have lt "late pair_code pair_act h (parts duo) (pair_start a) no_notes 0 Y N k" { rewrite [two]; assumption }
  have nb "!j. ~blank j" { apply blank_is }
  have so "soon pair_code duo (duo_stop a) (at_place a 0 0 4096 h) blank blank"
  { unfold [soon_def]; exists "at_place a 0 0 4100 (UPDATE h 8192 a)"; split
    { apply go_next "pair_code" "may_see duo blank" "may_set duo blank" "at_place a 0 0 4096 h" "at_place a 0 0 4100 (UPDATE h 8192 a)"
      { have s "step (at_place a 0 0 4096 h) pair_code (may_see duo blank) (may_set duo blank) = at_place a 0 0 4100 (UPDATE h 8192 (MOD a 256))"
        { apply at_4096; have fr "(may_see duo blank 8192 <=> 8192 = 8192 \/ 8192 = 8193) /\ (may_set duo blank 8192 <=> 8192 = 8192 \/ 8192 = 8193)" { apply free_set; assumption }; cases fr
          have e1 "may_set duo blank 8192 <=> 8192 = 8192 \/ 8192 = 8193" { assumption }; rewrite [e1]; left; simp }
        rewrite [s, ma] }
      apply reaches_rule1 }
    { unfold [duo_stop_def]; left; exists "0"; exists "0"; exists "UPDATE h 8192 a"; conjs { simp } { unfold [UPDATE_def]; simp } { simp } { simp } } }
  obtain "?v out gave. duo_stop a v out gave /\ (!j. ~out j) /\ shed v = shed (core (Y 0)) /\ !q. own (all_reads duo) (all_writes duo) q ==> newest N h k q = memory v q"
  { apply block_runs_on "pair_code" "pair_act" "h" "duo" "\j. duo_poll" "\j. duo_left" "duo_stop a" "pair_start a" "no_notes" "0" "0" "Y" "N" "k" "at_place a 0 0 4096 h"
    { apply duo_words } { rewrite [two]; arith } { apply pair_decent }
    { intro; note ci duo_child "j"; have z "child duo j" { assumption }; unfold_at z [ci]; have j1 "j = 1" { assumption }; rewrite [j1]; apply duo_waits }
    { apply duo_stops; assumption } { assumption } { apply duo_opens >> assumption }
    { unfold [honest_def]; exists "pair_start a 0"; exists "no_notes"; exists "0"; split { apply alone_rule1 }
      { intro; note s start_is_free "a" "0"; cases s; have o "owed (pair_start a 0) = (\t. F)" { assumption }; have z "owed (pair_start a 0) t" { assumption }; unfold_at z [o]; absurd } }
    { assumption } { assumption } }
  have none "!j. ~out j" { assumption }
  have sv "shed v = shed (core (Y 0))" { assumption }
  have bk "bank v = bank (core (Y 0))" { have x "bank (shed v) = bank (shed (core (Y 0)))" { rewrite [sv] }; unfold_at x [shed_bank]; assumption }
  have me "!q. own (all_reads duo) (all_writes duo) q ==> newest N h k q = memory v q" { assumption }
  have inside "!q. q = 8192 \/ q = 8193 ==> newest N h k q = memory v q" { intro; apply me; unfold [own_def]; note s duo_sets "1" "q"; cases s; left; have r "all_reads duo q <=> q = 8192 \/ q = 8193" { assumption }; rewrite [r]; assumption }
  have n1 "newest N h k 8192 = memory v 8192" { apply inside; left; simp }
  have n2 "newest N h k 8193 = memory v 8193" { apply inside; right; simp }
  have sp "duo_stop a v out gave" { assumption }; unfold_at sp [duo_stop_def]
  have three "(?x y m. v = at_place a x y 4100 m /\ m 8192 = a /\ out = blank /\ gave = blank) \/ (?x y m. v = at_place a x y 4104 m /\ m 8192 = a /\ out = UPDATE blank 1 T /\ gave = UPDATE blank 1 T) \/ (?x m. v = at_place a x (m 8193) 65536 m /\ m 8192 = a /\ m 8193 = result a /\ (!j. ~out j))" { assumption }
  have rs "pair_act (counter v) = Rest" { have pc "counter v = counter (core (Y 0))" { apply shed_counter; assumption }; rewrite [pc]; assumption }
  note ac act_at; cases ac
  cases three
  { have ve "v = at_place a x y 4100 m" { assumption }; note k1 place_parts "a" "x" "y" "4100" "m"; cases k1; have cn "counter (at_place a x y 4100 m) = 4100" { assumption }
    unfold_at rs [ve, cn]; have q "sort (pair_act 4100) = 0" { have z "pair_act 4100 = Rest" { assumption }; rewrite [z, sort_def] }
    have q2 "sort (pair_act 4100) = 4" { have z "pair_act 4100 = Last 8 T 2 3" { assumption }; rewrite [z, sort_def] }; arith }
  { have oe "out = UPDATE blank 1 T" { assumption }; have no "~out 1" { apply none }; have yes "out 1" { rewrite [oe, set_once] }; absurd }
  { have ve "v = at_place a x (m 8193) 65536 m" { assumption }; note k1 place_parts "a" "x" "m 8193" "65536" "m"; cases k1
    have mv "memory (at_place a x (m 8193) 65536 m) = m" { assumption }; have bv "bank (at_place a x (m 8193) 65536 m) = homes a x (m 8193)" { assumption }
    have r1 "m 8192 = a" { assumption }; have r2 "m 8193 = result a" { assumption }
    rewrite [n1, n2]; unfold_at bk [ve, bv]; have bk2 "homes a x (m 8193) = bank (core (Y 0))" { assumption }
    have b0 "bank (core (Y 0)) 0 = m 8193" { have z "homes a x (m 8193) 0 = bank (core (Y 0)) 0" { rewrite [bk2] }; have z2 "homes a x (m 8193) 0 = m 8193" { simp [homes_def] }; unfold_at z [z2]; have z3 "m 8193 = bank (core (Y 0)) 0" { assumption }; rewrite [z3] }
    rewrite [b0, ve, mv]; conjs >> assumption }
qed
