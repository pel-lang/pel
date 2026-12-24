define heads f R W (Goal:mach -> bool) s = ?u. reaches f R W s u /\ Goal u;

define alone_stop f act (Stop:mach -> bool) =
  !u. Stop u ==> act (counter u) = Rest \/
    (?keeps back. act (counter u) = Call keeps back 0 /\ !v. called keeps back 0 u v ==> heads f nothing nothing Stop v);

define poll_stop f act B j (Poll:mach -> bool) =
  !u. Poll u ==>
    (?keeps back. act (counter u) = Call keeps back 0 /\ !v. called keeps back 0 u v ==> heads f nothing nothing Poll v) \/
    (?t x. asks_word act u x t /\ bank u x = start_at B j /\ gain u t (number B j) = part_entry B j /\
      !v. v < WORD ==> ~(v = number B j) ==> heads f nothing nothing Poll (gain u t v));

theorem heads_go: !f act R W Goal s. decent f act ==> heads f R W Goal s ==> (!u. Goal u ==> f (counter u) = Undefined) ==>
  Goal s \/ act (counter s) = Quiet /\ ~(step s f R W = s) /\ heads f R W Goal (step s f R W)
proof
  intro; unfold_at h2 [heads_def]
  have st "f (counter u) = Undefined" { apply h3; assumption }
  have r0 "reaches f R W s s" { apply reaches_rule1 }
  have c "s = u \/ act (counter s) = Quiet /\ ~(step s f R W = s) /\ reaches f R W (step s f R W) u" { apply run_all "f" "act" "R" "W" "s" "u" "s" >> assumption }
  cases c { left; have e "s = u" { assumption }; rewrite [e]; assumption }
  { right; conjs { assumption } { assumption } { unfold [heads_def]; exists "u"; split >> assumption } }
qed

theorem heads_stuck: !f R W Goal s. heads f R W Goal s ==> f (counter s) = Undefined ==> Goal s
proof
  intro; unfold_at h1 [heads_def]; have e "u = s" { apply reaches_stuck "f" "R" "W" { assumption } { apply stays; assumption } }
  have g "Goal u" { assumption }; unfold_at g [e]; assumption
qed

theorem leaves_by: !f act Stop. decent f act ==> alone_stop f act Stop ==> leaves_alone f act (heads f nothing nothing Stop)
proof
  intro; unfold_at h2 [alone_stop_def]; unfold [leaves_alone_def]; intro
  have st "!u. Stop u ==> f (counter u) = Undefined"
  { intro; have c "act (counter u) = Rest \/ (?keeps back. act (counter u) = Call keeps back 0 /\ !v. called keeps back 0 u v ==> heads f nothing nothing Stop v)" { apply h2; assumption }
    cases c { apply rest_stuck "f" "act" >> assumption } { apply call_stuck "f" "act" "counter u" "keeps" "back" "0" >> assumption } }
  have c "Stop s \/ act (counter s) = Quiet /\ ~(step s f nothing nothing = s) /\ heads f nothing nothing Stop (step s f nothing nothing)" { apply heads_go "f" "act" "nothing" "nothing" >> assumption }
  cases c
  { have d "act (counter s) = Rest \/ (?keeps back. act (counter s) = Call keeps back 0 /\ !v. called keeps back 0 s v ==> heads f nothing nothing Stop v)" { apply h2; assumption }
    cases d { left; assumption } { right; right; exists "keeps"; exists "back"; split >> assumption } }
  { right; left; conjs >> assumption }
qed

theorem waits_by: !f act B j Poll. decent f act ==> poll_stop f act B j Poll ==> waits f act B j (heads f nothing nothing Poll)
proof
  intro; unfold_at h2 [poll_stop_def]; unfold [waits_def]; intro
  have st "!u. Poll u ==> f (counter u) = Undefined"
  { intro; have c "(?keeps back. act (counter u) = Call keeps back 0 /\ !v. called keeps back 0 u v ==> heads f nothing nothing Poll v) \/ (?t x. asks_word act u x t /\ bank u x = start_at B j /\ gain u t (number B j) = part_entry B j /\ !v. v < WORD ==> ~(v = number B j) ==> heads f nothing nothing Poll (gain u t v))" { apply h2; assumption }
    cases c { apply call_stuck "f" "act" "counter u" "keeps" "back" "0" >> assumption } { apply asks_stuck "f" "act" "u" "x" "t" >> assumption } }
  have c "Poll s \/ act (counter s) = Quiet /\ ~(step s f nothing nothing = s) /\ heads f nothing nothing Poll (step s f nothing nothing)" { apply heads_go "f" "act" "nothing" "nothing" >> assumption }
  cases c
  { have d "(?keeps back. act (counter s) = Call keeps back 0 /\ !v. called keeps back 0 s v ==> heads f nothing nothing Poll v) \/ (?t x. asks_word act s x t /\ bank s x = start_at B j /\ gain s t (number B j) = part_entry B j /\ !v. v < WORD ==> ~(v = number B j) ==> heads f nothing nothing Poll (gain s t v))" { apply h2; assumption }
    cases d { right; left; exists "keeps"; exists "back"; split >> assumption } { right; right; exists "t"; exists "x"; conjs >> assumption } }
  { left; conjs >> assumption }
qed

define soon f B (Stop:mach -> (num -> bool) -> (num -> bool) -> bool) v out gave =
  ?u. reaches f (may_see B out) (may_set B out) v u /\ Stop u out gave;

define taken_back B j (u:mach) (e:mach) t =
  gain (placed_on u (\q. if part_writes B j q then memory e q else memory u q)) t (number B j);

define rest_stop act (u:mach) (out:num -> bool) = (act (counter u) = Rest /\ !j. ~out j);

define call_stop f act B Stop u out gave =
  ?keeps back w. act (counter u) = Call keeps back w /\ (!q. below w (bank u 31) q ==> may_set B out q) /\
    !v. called keeps back w u v ==> soon f B Stop v out gave;

define give_stop f act B (Q:num -> mach -> bool) Stop u out (gave:num -> bool) =
  ?j. child B j /\ ~gave j /\ tells_word act u (start_at B j) (number B j) /\
    covers (may_see B out) (part_reads B j) /\ covers (may_set B out) (part_writes B j) /\
    part_sound f act B j (Q j) (memory u) /\ soon f B Stop (pass u) (UPDATE out j T) (UPDATE gave j T);

define take_stop f act B Stop u out gave =
  ?j t x. child B j /\ out j /\ asks_word act u x t /\ bank u x = done_at B j /\
    (!i. child B i ==> out i ==> done_at B i = done_at B j ==> i = j) /\
    (!w. w < WORD ==> ~(w = number B j) ==> soon f B Stop (gain u t w) out gave) /\
    (!e. part_run f act B j (memory u) e ==> soon f B Stop (taken_back B j u e t) (UPDATE out j F) gave);

define stops_at f act B Q Stop u out gave =
  (rest_stop act u out \/ call_stop f act B Stop u out gave \/ give_stop f act B Q Stop u out gave \/ take_stop f act B Stop u out gave);

define kin (g:num -> bool) B C =
  (parts C = parts B /\ start_at C = start_at B /\ done_at C = done_at B /\ number C = number B /\ part_entry C = part_entry B /\
   all_reads C = all_reads B /\ all_writes C = all_writes B /\
   !j. g j ==> part_reads C j = part_reads B j /\ part_writes C j = part_writes B j);

define stops f act Q (Stop:pool -> mach -> (num -> bool) -> (num -> bool) -> bool) =
  !B u out gave. Stop B u out gave ==> ?C. kin gave B C /\ stops_at f act C Q (Stop C) u out gave;

define now f act B Q (Stop:pool -> mach -> (num -> bool) -> (num -> bool) -> bool) v out gave =
  (stops_at f act B Q (Stop B) v out gave \/
   act (counter v) = Quiet /\ ~(step v f (may_see B out) (may_set B out) = v) /\ soon f B (Stop B) (step v f (may_see B out) (may_set B out)) out gave);

define turn f act B s out gave v o2 g2 =
  (act (counter s) = Quiet /\ v = step s f (may_see B out) (may_set B out) /\ o2 = out /\ g2 = gave \/
   (?keeps back w. act (counter s) = Call keeps back w /\ called keeps back w s v /\ o2 = out /\ g2 = gave) \/
   (?j. child B j /\ tells_word act s (start_at B j) (number B j) /\ v = pass s /\ o2 = UPDATE out j T /\ g2 = UPDATE gave j T) \/
   (?j t x w. child B j /\ out j /\ asks_word act s x t /\ bank s x = done_at B j /\ w < WORD /\ ~(w = number B j) /\
     v = gain s t w /\ o2 = out /\ g2 = gave) \/
   (?j t x u. child B j /\ out j /\ asks_word act s x t /\ bank s x = done_at B j /\ part_run f act B j (memory s) u /\
     v = gain (placed_on s (\q. if part_writes B j q then memory u q else memory s q)) t (number B j) /\ o2 = UPDATE out j F /\ g2 = gave));

theorem stop_stuck: !f act B Q Stop u out gave. decent f act ==> stops_at f act B Q Stop u out gave ==> f (counter u) = Undefined
proof
  intro; unfold_at h2 [stops_at_def]; cases h2
  { have z "rest_stop act u out" { assumption }; unfold_at z [rest_stop_def]; apply rest_stuck "f" "act" >> assumption }
  { have z "call_stop f act B Stop u out gave" { assumption }; unfold_at z [call_stop_def]; apply call_stuck "f" "act" "counter u" "keeps" "back" "w" >> assumption }
  { have z "give_stop f act B Q Stop u out gave" { assumption }; unfold_at z [give_stop_def]; apply tells_stuck "f" "act" "u" "start_at B j" "number B j" >> assumption }
  { have z "take_stop f act B Stop u out gave" { assumption }; unfold_at z [take_stop_def]; apply asks_stuck "f" "act" "u" "x" "t" >> assumption }
qed

theorem kin_same: !g B. kin g B B
proof intro; unfold [kin_def]; conjs { simp } { simp } { simp } { simp } { simp } { simp } { simp } { intro; split >> simp } qed

theorem soon_now: !f act B Q Stop v out gave. decent f act ==> stops f act Q Stop ==> soon f B (Stop B) v out gave ==>
  ?C. kin gave B C /\ now f act C Q Stop v out gave
proof
  intro; unfold_at h3 [soon_def]
  obtain "?C. kin gave B C /\ stops_at f act C Q (Stop C) u out gave" { unfold_at h2 [stops_def]; apply h2; assumption }
  have st "f (counter u) = Undefined" { apply stop_stuck "f" "act" "C" "Q" "Stop C" "u" "out" "gave" >> assumption }
  have r0 "reaches f (may_see B out) (may_set B out) v v" { apply reaches_rule1 }
  have c "v = u \/ act (counter v) = Quiet /\ ~(step v f (may_see B out) (may_set B out) = v) /\ reaches f (may_see B out) (may_set B out) (step v f (may_see B out) (may_set B out)) u" { apply run_all "f" "act" "may_see B out" "may_set B out" "v" "u" "v" >> assumption }
  cases c
  { have e "v = u" { assumption }; exists "C"; split { assumption } { unfold [now_def]; left; rewrite [e]; assumption } }
  { exists "B"; split { apply kin_same } { unfold [now_def]; right; conjs { assumption } { assumption } { unfold [soon_def]; exists "u"; split >> assumption } } }
qed

theorem soon_stuck: !f B Stop v out gave. soon f B Stop v out gave ==> f (counter v) = Undefined ==> Stop v out gave
proof
  intro; unfold_at h1 [soon_def]; have e "u = v" { apply reaches_stuck "f" "may_see B out" "may_set B out" { assumption } { apply stays; assumption } }
  have g "Stop u out gave" { assumption }; unfold_at g [e]; assumption
qed

primrec sort:
  (sort Rest = 0) /\
  (sort Quiet = 1) /\
  (!keeps back w. sort (Call keeps back w) = 2) /\
  (!w d t x. sort (First w d t x) = 3) /\
  (!w l t x. sort (Last w l t x) = 4) /\
  (!d. sort (Fence d) = 5) /\
  (!w d g l s t x. sort (Swap w d g l s t x) = 6);

theorem sort_tells: !act s a v. tells_word act s a v ==> sort (act (counter s)) = 4
proof intro; unfold_at h1 [tells_word_def]; rewrite [h1, sort_def] qed

theorem sort_asks: !act s x t. asks_word act s x t ==> sort (act (counter s)) = 3
proof intro; unfold_at h1 [asks_word_def]; rewrite [h1, sort_def] qed

theorem sort_now: !f act B Q Stop u out gave. now f act B Q Stop u out gave ==>
  sort (act (counter u)) = 0 /\ rest_stop act u out \/ sort (act (counter u)) = 2 /\ call_stop f act B (Stop B) u out gave \/
  sort (act (counter u)) = 4 /\ give_stop f act B Q (Stop B) u out gave \/ sort (act (counter u)) = 3 /\ take_stop f act B (Stop B) u out gave \/
  sort (act (counter u)) = 1 /\ soon f B (Stop B) (step u f (may_see B out) (may_set B out)) out gave
proof
  intro; unfold_at h1 [now_def, stops_at_def]
  have c "rest_stop act u out \/ call_stop f act B (Stop B) u out gave \/ give_stop f act B Q (Stop B) u out gave \/ take_stop f act B (Stop B) u out gave \/ act (counter u) = Quiet /\ soon f B (Stop B) (step u f (may_see B out) (may_set B out)) out gave"
  { cases h1 { left; assumption } { right; left; assumption } { right; right; left; assumption } { right; right; right; left; assumption } { right; right; right; right; split >> assumption } }
  cases c
  { left; split { have z "rest_stop act u out" { assumption }; unfold_at z [rest_stop_def]; have e "act (counter u) = Rest" { assumption }; rewrite [e, sort_def] } { assumption } }
  { right; left; split { have z "call_stop f act B (Stop B) u out gave" { assumption }; unfold_at z [call_stop_def]; have e "act (counter u) = Call keeps back w" { assumption }; rewrite [e, sort_def] } { assumption } }
  { right; right; left; split { have z "give_stop f act B Q (Stop B) u out gave" { assumption }; unfold_at z [give_stop_def]; apply sort_tells "act" "u" "start_at B j" "number B j"; assumption } { assumption } }
  { right; right; right; left; split { have z "take_stop f act B (Stop B) u out gave" { assumption }; unfold_at z [take_stop_def]; apply sort_asks "act" "u" "x" "t"; assumption } { assumption } }
  { right; right; right; right; split { have e "act (counter u) = Quiet" { assumption }; rewrite [e, sort_def] } { assumption } }
qed

theorem now_quiet: !f act B Q Stop v out gave. now f act B Q Stop v out gave ==> sort (act (counter v)) = 1 ==>
  act (counter v) = Quiet
proof
  intro; have q "sort (act (counter v)) = 1" { assumption }; unfold_at h1 [now_def, stops_at_def]
  cases h1
  { have z "rest_stop act v out" { assumption }; unfold_at z [rest_stop_def]; have e "act (counter v) = Rest" { assumption }; unfold_at q [e, sort_def]; arith }
  { have z "call_stop f act B (Stop B) v out gave" { assumption }; unfold_at z [call_stop_def]; have e "act (counter v) = Call keeps back w" { assumption }; unfold_at q [e, sort_def]; arith }
  { have z "give_stop f act B Q (Stop B) v out gave" { assumption }; unfold_at z [give_stop_def]; have s "sort (act (counter v)) = 4" { apply sort_tells "act" "v" "start_at B j" "number B j"; assumption }; arith }
  { have z "take_stop f act B (Stop B) v out gave" { assumption }; unfold_at z [take_stop_def]; have s "sort (act (counter v)) = 3" { apply sort_asks "act" "v" "x" "t"; assumption }; arith }
  { assumption }
qed

theorem now_goes: !f act B Q Stop v out gave. now f act B Q Stop v out gave ==> act (counter v) = Quiet ==>
  ~(step v f (may_see B out) (may_set B out) = v)
proof
  intro; have q "sort (act (counter v)) = 1" { rewrite [h2, sort_def] }; unfold_at h1 [now_def, stops_at_def]
  cases h1
  { have z "rest_stop act v out" { assumption }; unfold_at z [rest_stop_def]; have e "act (counter v) = Rest" { assumption }; unfold_at q [e, sort_def]; arith }
  { have z "call_stop f act B (Stop B) v out gave" { assumption }; unfold_at z [call_stop_def]; have e "act (counter v) = Call keeps back w" { assumption }; unfold_at q [e, sort_def]; arith }
  { have z "give_stop f act B Q (Stop B) v out gave" { assumption }; unfold_at z [give_stop_def]; have s "sort (act (counter v)) = 4" { apply sort_tells "act" "v" "start_at B j" "number B j"; assumption }; arith }
  { have z "take_stop f act B (Stop B) v out gave" { assumption }; unfold_at z [take_stop_def]; have s "sort (act (counter v)) = 3" { apply sort_asks "act" "v" "x" "t"; assumption }; arith }
  { absurd }
qed

theorem same_asks: !act s x t y u. asks_word act s x t ==> asks_word act s y u ==> x = y /\ t = u
proof
  intro; unfold_at h1 [asks_word_def]; unfold_at h2 [asks_word_def]
  have e "First 8 d t x = First 8 d' u y" { have a1 "act (counter s) = First 8 d t x" { assumption }; have a2 "act (counter s) = First 8 d' u y" { assumption }; unfold_at a1 [a2]; have a3 "First 8 d' u y = First 8 d t x" { assumption }; rewrite [a3] }
  unfold_at e [act_First_inj]; conjs >> assumption
qed

theorem same_tells: !act s a v b w. tells_word act s a v ==> tells_word act s b w ==> a = b /\ v = w
proof
  intro; unfold_at h1 [tells_word_def]; unfold_at h2 [tells_word_def]
  have e "Last 8 T t x = Last 8 T t' x'" { have a1 "act (counter s) = Last 8 T t x" { assumption }; have a2 "act (counter s) = Last 8 T t' x'" { assumption }; unfold_at a1 [a2]; have a3 "Last 8 T t' x' = Last 8 T t x" { assumption }; rewrite [a3] }
  unfold_at e [act_Last_inj]
  have ex "x = x'" { assumption }; have et "t = t'" { assumption }
  have b1 "bank s x = a" { assumption }; have b2 "bank s x' = b" { assumption }; have v1 "aget 1 (bank s) t = v" { assumption }; have v2 "aget 1 (bank s) t' = w" { assumption }
  unfold_at b1 [ex, b2]; unfold_at v1 [et, v2]; have b3 "b = a" { assumption }; have v3 "w = v" { assumption }; split { rewrite [b3] } { rewrite [v3] }
qed

theorem turn_soon: !f act B Q Stop s out gave v o2 g2. word_ok B ==> now f act B Q Stop s out gave ==> turn f act B s out gave v o2 g2 ==> soon f B (Stop B) v o2 g2
proof
  intro
  have k "sort (act (counter s)) = 0 /\ rest_stop act s out \/ sort (act (counter s)) = 2 /\ call_stop f act B (Stop B) s out gave \/ sort (act (counter s)) = 4 /\ give_stop f act B Q (Stop B) s out gave \/ sort (act (counter s)) = 3 /\ take_stop f act B (Stop B) s out gave \/ sort (act (counter s)) = 1 /\ soon f B (Stop B) (step s f (may_see B out) (may_set B out)) out gave" { apply sort_now >> assumption }
  unfold_at h3 [turn_def]; cases h3
  { have e "act (counter s) = Quiet" { assumption }; have q "sort (act (counter s)) = 1" { rewrite [e, sort_def] }
    have ev "v = step s f (may_see B out) (may_set B out)" { assumption }; have eo "o2 = out" { assumption }; have eg "g2 = gave" { assumption }
    cases k { arith } { arith } { arith } { arith } { rewrite [ev, eo, eg]; assumption } }
  { have ac "act (counter s) = Call keeps back w" { assumption }; have q "sort (act (counter s)) = 2" { rewrite [ac, sort_def] }
    have eo "o2 = out" { assumption }; have eg "g2 = gave" { assumption }
    cases k { arith }
    { have z "call_stop f act B (Stop B) s out gave" { assumption }; unfold_at z [call_stop_def]
      have e "act (counter s) = Call keeps' back' w'" { assumption }; unfold_at e [ac, act_Call_inj]
      have e1 "keeps = keeps'" { assumption }; have e2 "back <=> back'" { assumption }; have e3 "w = w'" { assumption }
      have cd "called keeps back w s v" { assumption }; unfold_at cd [e1, e2, e3]
      have g "!v. called keeps' back' w' s v ==> soon f B (Stop B) v out gave" { assumption }; rewrite [eo, eg]; apply g; assumption }
    { arith } { arith } { arith } }
  { have q "sort (act (counter s)) = 4" { apply sort_tells "act" "s" "start_at B j" "number B j"; assumption }
    have ev "v = pass s" { assumption }; have eo "o2 = UPDATE out j T" { assumption }; have eg "g2 = UPDATE gave j T" { assumption }
    cases k { arith } { arith }
    { have z "give_stop f act B Q (Stop B) s out gave" { assumption }; unfold_at z [give_stop_def]
      have r "start_at B j = start_at B j' /\ number B j = number B j'" { apply same_tells "act" "s" >> assumption }; cases r
      have w "word_ok B" { assumption }; unfold_at w [word_ok_def]
      have u3 "!i j. child B i ==> child B j ==> number B i = number B j ==> (start_at B i = start_at B j ==> i = j) /\ (done_at B i = done_at B j ==> i = j) /\ ~(start_at B i = done_at B j)" { assumption }
      have u4 "(start_at B j = start_at B j' ==> j = j') /\ (done_at B j = done_at B j' ==> j = j') /\ ~(start_at B j = done_at B j')" { apply u3 >> assumption }; cases u4
      have g "start_at B j = start_at B j' ==> j = j'" { assumption }; have jj "j = j'" { apply g; assumption }
      rewrite [ev, eo, eg, jj]; assumption }
    { arith } { arith } }
  { have q "sort (act (counter s)) = 3" { apply sort_asks "act" "s" "x" "t"; assumption }
    have ev "v = gain s t w" { assumption }; have eo "o2 = out" { assumption }; have eg "g2 = gave" { assumption }
    cases k { arith } { arith } { arith }
    { have z "take_stop f act B (Stop B) s out gave" { assumption }; unfold_at z [take_stop_def]
      have r "x = x' /\ t = t'" { apply same_asks "act" "s" >> assumption }; cases r
      have ex "x = x'" { assumption }; have et "t = t'" { assumption }
      have d1 "bank s x = done_at B j" { assumption }; have d2 "bank s x' = done_at B j'" { assumption }; unfold_at d1 [ex, d2]
      have g "!i. child B i ==> out i ==> done_at B i = done_at B j' ==> i = j'" { assumption }
      have jj "j = j'" { apply g { assumption } { assumption } { have d3 "done_at B j' = done_at B j" { assumption }; rewrite [d3] } }
      have nw "~(w = number B j)" { assumption }; unfold_at nw [jj]; have g2 "!w. w < WORD ==> ~(w = number B j') ==> soon f B (Stop B) (gain s t' w) out gave" { assumption }; rewrite [ev, eo, eg, et]; apply g2; assumption }
    { arith } }
  { have q "sort (act (counter s)) = 3" { apply sort_asks "act" "s" "x" "t"; assumption }
    have ev "v = gain (placed_on s (\q. if part_writes B j q then memory u q else memory s q)) t (number B j)" { assumption }; have eo "o2 = UPDATE out j F" { assumption }; have eg "g2 = gave" { assumption }
    cases k { arith } { arith } { arith }
    { have z "take_stop f act B (Stop B) s out gave" { assumption }; unfold_at z [take_stop_def]
      have r "x = x' /\ t = t'" { apply same_asks "act" "s" >> assumption }; cases r
      have ex "x = x'" { assumption }; have et "t = t'" { assumption }
      have d1 "bank s x = done_at B j" { assumption }; have d2 "bank s x' = done_at B j'" { assumption }; unfold_at d1 [ex, d2]
      have g "!i. child B i ==> out i ==> done_at B i = done_at B j' ==> i = j'" { assumption }
      have jj "j = j'" { apply g { assumption } { assumption } { have d3 "done_at B j' = done_at B j" { assumption }; rewrite [d3] } }
      have pr "part_run f act B j (memory s) u" { assumption }; unfold_at pr [jj]; have g2 "!e. part_run f act B j' (memory s) e ==> soon f B (Stop B) (taken_back B j' s e t') (UPDATE out j' F) gave" { assumption }; have g3 "soon f B (Stop B) (taken_back B j' s u t') (UPDATE out j' F) gave" { apply g2; assumption }; unfold_at g3 [taken_back_def]; rewrite [ev, eo, eg, jj, et]; assumption }
    { arith } }
qed
