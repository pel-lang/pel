define inside (out:num -> bool) (gave:num -> bool) = !j. out j ==> gave j;

define moves_on f act Q Stop B u out gave =
  (call_stop f act B (Stop B) u out gave \/ take_stop f act B (Stop B) u out gave \/ ?C. kin gave B C /\ give_stop f act C Q (Stop C) u out gave);

define fair f act Q P (Stop:pool -> mach -> (num -> bool) -> (num -> bool) -> bool) =
  !B u out gave. Stop B u out gave ==> P B u out gave \/ moves_on f act Q Stop B u out gave;

define heading f act Q P B u out gave = ?Stop. fair f act Q P Stop /\ Stop B u out gave;

define drives f act Q P B s out gave = soon f B (heading f act Q P B) s out gave;

theorem soon_bind: !f B S Z v out gave. soon f B S v out gave ==> (!u. S u out gave ==> soon f B Z u out gave) ==> soon f B Z v out gave
proof
  intro; unfold_at h1 [soon_def]; have r "soon f B Z u out gave" { apply h2; assumption }; unfold_at r [soon_def]
  unfold [soon_def]; exists "u'"; split { have g "!x. reaches f (may_see B out) (may_set B out) u x ==> reaches f (may_see B out) (may_set B out) v x" { apply reaches_trans; assumption }; apply g; assumption } { assumption }
qed

theorem soon_here: !f B S v out gave. S v out gave ==> soon f B S v out gave
proof intro; unfold [soon_def]; exists "v"; split { apply reaches_rule1 } { assumption } qed

theorem call_more: !f act B S Z u out gave. (!v o g. S v o g ==> soon f B Z v o g) ==> call_stop f act B S u out gave ==> call_stop f act B Z u out gave
proof
  intro; unfold_at h2 [call_stop_def]; unfold [call_stop_def]; exists "keeps"; exists "back"; exists "w"; conjs { assumption } { assumption }
  { intro; have g "!v. called keeps back w u v ==> soon f B S v out gave" { assumption }; apply soon_bind "f" "B" "S" { apply g; assumption } { intro; apply h1; assumption } }
qed

theorem take_more: !f act B S Z u out gave. (!v o g. S v o g ==> soon f B Z v o g) ==> take_stop f act B S u out gave ==> take_stop f act B Z u out gave
proof
  intro; unfold_at h2 [take_stop_def]; unfold [take_stop_def]; exists "j"; exists "t"; exists "x"; conjs { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; have g "!w. w < WORD ==> ~(w = number B j) ==> soon f B S (gain u t w) out gave" { assumption }; apply soon_bind "f" "B" "S" { apply g >> assumption } { intro; apply h1; assumption } }
  { intro; have g "!e. part_run f act B j (memory u) e ==> soon f B S (taken_back B j u e t) (UPDATE out j F) gave" { assumption }; apply soon_bind "f" "B" "S" { apply g; assumption } { intro; apply h1; assumption } }
qed

theorem give_more: !f act B Q S Z u out gave. (!v o g. S v o g ==> soon f B Z v o g) ==> give_stop f act B Q S u out gave ==> give_stop f act B Q Z u out gave
proof
  intro; unfold_at h2 [give_stop_def]; unfold [give_stop_def]; exists "j"; conjs { assumption } { assumption } { assumption } { assumption } { assumption } { assumption }
  { apply soon_bind "f" "B" "S" { assumption } { intro; apply h1; assumption } }
qed

theorem moves_more: !f act Q S Z B u out gave. (!B v o g. S B v o g ==> soon f B (Z B) v o g) ==> moves_on f act Q S B u out gave ==> moves_on f act Q Z B u out gave
proof
  intro; unfold_at h2 [moves_on_def]; unfold [moves_on_def]; cases h2
  { left; apply call_more "f" "act" "B" "S B" { apply h1 } { assumption } }
  { right; left; apply take_more "f" "act" "B" "S B" { apply h1 } { assumption } }
  { right; right; exists "C"; split { assumption } { apply give_more "f" "act" "C" "Q" "S C" { apply h1 } { assumption } } }
qed

theorem fair_all: !f act Q P. fair f act Q P (heading f act Q P)
proof
  intro; unfold [fair_def]; intro; unfold_at h1 [heading_def]
  have g "fair f act Q P Stop" { assumption }; unfold_at g [fair_def]
  have k "!B u out gave. Stop B u out gave ==> P B u out gave \/ moves_on f act Q Stop B u out gave" { assumption }
  have c "P B u out gave \/ moves_on f act Q Stop B u out gave" { apply k; assumption }
  cases c { left; assumption }
  { right; apply moves_more "f" "act" "Q" "Stop" { intro; apply soon_here; unfold [heading_def]; exists "Stop"; split { unfold [fair_def]; assumption } { assumption } } { assumption } }
qed

theorem heading_by: !f act Q P Stop B u out gave. fair f act Q P Stop ==> Stop B u out gave ==> heading f act Q P B u out gave
proof intro; unfold [heading_def]; exists "Stop"; split >> assumption qed

theorem heading_now: !f act Q (P:pool -> mach -> (num -> bool) -> (num -> bool) -> bool) B u out gave. P B u out gave ==> heading f act Q P B u out gave
proof
  intro; apply heading_by "f" "act" "Q" "P" "P" { unfold [fair_def]; intro; left; assumption } { assumption }
qed

theorem drives_now: !f act Q (P:pool -> mach -> (num -> bool) -> (num -> bool) -> bool) B s out gave. P B s out gave ==> drives f act Q P B s out gave
proof intro; unfold [drives_def]; apply soon_here; apply heading_now; assumption qed

define wider f act Q P B u out gave = (heading f act Q P B u out gave \/ moves_on f act Q (drives f act Q P) B u out gave);

theorem wider_fair: !f act Q P. fair f act Q P (wider f act Q P)
proof
  intro; unfold [fair_def]; intro
  have L "!B v o g. heading f act Q P B v o g ==> soon f B (wider f act Q P B) v o g" { intro; apply soon_here; unfold [wider_def]; left; assumption }
  unfold_at h1 [wider_def]; cases h1
  { note k fair_all "f" "act" "Q" "P"; unfold_at k [fair_def]
    have k2 "!B u out gave. heading f act Q P B u out gave ==> P B u out gave \/ moves_on f act Q (heading f act Q P) B u out gave" { assumption }
    have r "P B u out gave \/ moves_on f act Q (heading f act Q P) B u out gave" { apply k2; assumption }
    cases r { left; assumption } { right; apply moves_more "f" "act" "Q" "heading f act Q P" { assumption } { assumption } } }
  { right; apply moves_more "f" "act" "Q" "drives f act Q P" { intro; have d "drives f act Q P B' v o g" { assumption }; unfold_at d [drives_def]; apply soon_bind "f" "B'" "heading f act Q P B'" { assumption } { intro; apply L; assumption } } { assumption } }
qed

theorem heading_more: !f act Q P B u out gave. moves_on f act Q (drives f act Q P) B u out gave ==> heading f act Q P B u out gave
proof
  intro; apply heading_by "f" "act" "Q" "P" "wider f act Q P" { apply wider_fair } { unfold [wider_def]; right; assumption }
qed

theorem drives_more: !f act Q P B u out gave. moves_on f act Q (drives f act Q P) B u out gave ==> drives f act Q P B u out gave
proof intro; unfold [drives_def]; apply soon_here; apply heading_more; assumption qed

theorem drives_code: !f act Q P B s out gave. returns f (may_see B out) (may_set B out) s (\u. drives f act Q P B u out gave) ==> drives f act Q P B s out gave
proof
  intro; unfold_at h1 [returns_def]; have d "drives f act Q P B t out gave" { assumption }; unfold_at d [drives_def]
  unfold [drives_def]; apply soon_bind "f" "B" "\u o g. u = t" { unfold [soon_def]; exists "t"; split { assumption } { simp } } { intro; have e "u = t" { assumption }; rewrite [e]; assumption }
qed

define follow f act Q P1 P2 B u out gave =
  (heading f act Q P2 B u out gave \/ moves_on f act Q (heading f act Q P1) B u out gave);

theorem drives_bind: !f act Q P1 P2 B s out gave. drives f act Q P1 B s out gave ==>
  (!B u out gave. P1 B u out gave ==> drives f act Q P2 B u out gave) ==> drives f act Q P2 B s out gave
proof
  intro
  have L "!B v o g. heading f act Q P2 B v o g ==> soon f B (follow f act Q P1 P2 B) v o g" { intro; apply soon_here; unfold [follow_def]; left; assumption }
  have K "!B v o g. heading f act Q P1 B v o g ==> soon f B (follow f act Q P1 P2 B) v o g"
  { intro; note k fair_all "f" "act" "Q" "P1"; unfold_at k [fair_def]
    have k2 "!B u out gave. heading f act Q P1 B u out gave ==> P1 B u out gave \/ moves_on f act Q (heading f act Q P1) B u out gave" { assumption }
    have r "P1 B' v o g \/ moves_on f act Q (heading f act Q P1) B' v o g" { apply k2; assumption }
    cases r
    { have d "drives f act Q P2 B' v o g" { apply h2; assumption }; unfold_at d [drives_def]; apply soon_bind "f" "B'" "heading f act Q P2 B'" { assumption } { intro; apply L; assumption } }
    { apply soon_here; unfold [follow_def]; right; assumption } }
  have g "fair f act Q P2 (follow f act Q P1 P2)"
  { unfold [fair_def]; intro; have c "follow f act Q P1 P2 B' u out' gave'" { assumption }; unfold_at c [follow_def]
    have c2 "heading f act Q P2 B' u out' gave' \/ moves_on f act Q (heading f act Q P1) B' u out' gave'" { assumption }
    cases c2
    { note k fair_all "f" "act" "Q" "P2"; unfold_at k [fair_def]
      have k2 "!B u out gave. heading f act Q P2 B u out gave ==> P2 B u out gave \/ moves_on f act Q (heading f act Q P2) B u out gave" { assumption }
      have r "P2 B' u out' gave' \/ moves_on f act Q (heading f act Q P2) B' u out' gave'" { apply k2; assumption }
      cases r { left; assumption } { right; apply moves_more "f" "act" "Q" "heading f act Q P2" { assumption } { assumption } } }
    { right; apply moves_more "f" "act" "Q" "heading f act Q P1" { assumption } { assumption } } }
  unfold_at h1 [drives_def]; unfold [drives_def]
  apply soon_bind "f" "B" "heading f act Q P1 B" { assumption }
  { intro; apply soon_bind "f" "B" "follow f act Q P1 P2 B" { apply K; assumption } { intro; apply soon_here; apply heading_by "f" "act" "Q" "P2" "follow f act Q P1 P2" >> assumption } }
qed

theorem drives_call: !f act Q P B u out gave keeps back w. act (counter u) = Call keeps back w ==> (!q. below w (bank u 31) q ==> may_set B out q) ==>
  (!v. called keeps back w u v ==> drives f act Q P B v out gave) ==> drives f act Q P B u out gave
proof
  intro; apply drives_more; unfold [moves_on_def]; left; unfold [call_stop_def]; exists "keeps"; exists "back"; exists "w"; conjs { assumption } { assumption }
  { intro; apply soon_here; apply h3; assumption }
qed

theorem drives_give: !f act Leave P B C u out gave j. decent f act ==> kin gave B C ==> child C j ==> ~gave j ==> tells_word act u (start_at C j) (number C j) ==>
  covers (may_see C out) (part_reads C j) ==> covers (may_set C out) (part_writes C j) ==> part_ends f act C j (Leave j) (memory u) ==>
  drives f act (polls f Leave) P C (pass u) (UPDATE out j T) (UPDATE gave j T) ==> drives f act (polls f Leave) P B u out gave
proof
  intro; apply drives_more; unfold [moves_on_def]; right; right; exists "C"; split { assumption }
  { unfold [give_stop_def]; exists "j"; conjs { assumption } { assumption } { assumption } { assumption } { assumption } { unfold [polls_def]; apply part_enough >> assumption } { apply soon_here; assumption } }
qed

define looping f act Q P B (W:mach -> bool) (out:num -> bool) (gave:num -> bool) C u o g =
  (heading f act Q P C u o g \/ (C:pool) = B /\ W u /\ (o:num -> bool) = out /\ (g:num -> bool) = gave);

theorem drives_wait: !f act Q P B W s out gave j. child B j ==> out j ==> (!i. child B i ==> out i ==> done_at B i = done_at B j ==> i = j) ==>
  (!u. W u ==> ?t x. asks_word act u x t /\ bank u x = done_at B j /\
    (!w. w < WORD ==> ~(w = number B j) ==> returns f (may_see B out) (may_set B out) (gain u t w) W) /\
    (!e. part_run f act B j (memory u) e ==> drives f act Q P B (taken_back B j u e t) (UPDATE out j F) gave)) ==>
  W s ==> drives f act Q P B s out gave
proof
  intro
  have L "!C v o g. heading f act Q P C v o g ==> soon f C (looping f act Q P B W out gave C) v o g" { intro; apply soon_here; unfold [looping_def]; left; assumption }
  have G "fair f act Q P (looping f act Q P B W out gave)"
  { unfold [fair_def]; intro; have c "looping f act Q P B W out gave B' u out' gave'" { assumption }; unfold_at c [looping_def]
    have c2 "heading f act Q P B' u out' gave' \/ B' = B /\ W u /\ out' = out /\ gave' = gave" { assumption }
    cases c2
    { note k fair_all "f" "act" "Q" "P"; unfold_at k [fair_def]
      have k2 "!B u out gave. heading f act Q P B u out gave ==> P B u out gave \/ moves_on f act Q (heading f act Q P) B u out gave" { assumption }
      have r "P B' u out' gave' \/ moves_on f act Q (heading f act Q P) B' u out' gave'" { apply k2; assumption }
      cases r { left; assumption } { right; apply moves_more "f" "act" "Q" "heading f act Q P" { assumption } { assumption } } }
    { have e1 "B' = B" { assumption }; have e2 "out' = out" { assumption }; have e3 "gave' = gave" { assumption }
      have r "?t x. asks_word act u x t /\ bank u x = done_at B j /\ (!w. w < WORD ==> ~(w = number B j) ==> returns f (may_see B out) (may_set B out) (gain u t w) W) /\ (!e. part_run f act B j (memory u) e ==> drives f act Q P B (taken_back B j u e t) (UPDATE out j F) gave)" { apply h4; assumption }
      cases r; rewrite [e1, e2, e3]; right; unfold [moves_on_def]; right; left; unfold [take_stop_def]; exists "j"; exists "t"; exists "x"; conjs { assumption } { assumption } { assumption } { assumption } { assumption }
      { intro; have g "!w. w < WORD ==> ~(w = number B j) ==> returns f (may_see B out) (may_set B out) (gain u t w) W" { assumption }; have z "returns f (may_see B out) (may_set B out) (gain u t w) W" { apply g >> assumption }
        unfold_at z [returns_def]; unfold [soon_def]; exists "t'"; split { assumption } { unfold [looping_def]; right; conjs { simp } { assumption } { simp } { simp } } }
      { intro; have g "!e. part_run f act B j (memory u) e ==> drives f act Q P B (taken_back B j u e t) (UPDATE out j F) gave" { assumption }; have z "drives f act Q P B (taken_back B j u e t) (UPDATE out j F) gave" { apply g; assumption }
        unfold_at z [drives_def]; apply soon_bind "f" "B" "heading f act Q P B" { assumption } { intro; apply L; assumption } } } }
  unfold [drives_def]; apply soon_here; apply heading_by "f" "act" "Q" "P" "looping f act Q P B W out gave" { assumption } { unfold [looping_def]; right; conjs { simp } { assumption } { simp } { simp } }
qed

define resting_with act (A:pool -> mach -> bool) (B:pool) u (out:num -> bool) (gave:num -> bool) = (rest_stop act u out /\ A B u);

theorem drives_stops: !f act Q A. stops f act Q (heading f act Q (resting_with act A))
proof
  intro
  unfold [stops_def]; intro; note k fair_all "f" "act" "Q" "resting_with act A"; unfold_at k [fair_def]
    have k2 "!B u out gave. heading f act Q (resting_with act A) B u out gave ==> resting_with act A B u out gave \/ moves_on f act Q (heading f act Q (resting_with act A)) B u out gave" { assumption }
    have r "resting_with act A B u out gave \/ moves_on f act Q (heading f act Q (resting_with act A)) B u out gave" { apply k2; assumption }
    cases r
    { have y "resting_with act A B u out gave" { assumption }; unfold_at y [resting_with_def]; exists "B"; split { apply kin_same } { unfold [stops_at_def]; left; assumption } }
    { have y "moves_on f act Q (heading f act Q (resting_with act A)) B u out gave" { assumption }; unfold_at y [moves_on_def]
      have c "call_stop f act B (heading f act Q (resting_with act A) B) u out gave \/ take_stop f act B (heading f act Q (resting_with act A) B) u out gave \/ ?C. kin gave B C /\ give_stop f act C Q (heading f act Q (resting_with act A) C) u out gave" { assumption }
      cases c { exists "B"; split { apply kin_same } { unfold [stops_at_def]; right; left; assumption } } { exists "B"; split { apply kin_same } { unfold [stops_at_def]; right; right; right; assumption } } { exists "C"; split { assumption } { unfold [stops_at_def]; right; right; left; assumption } } }
qed

theorem drives_fenced: !f act h B Poll Leave A X M n z Y N k s i.
  word_ok B ==> 0 < parts B ==> decent f act ==>
  (!j. child B j ==> child_code f act B j (Poll j) (Leave j)) ==>
  drives f act (polls f Leave) (resting_with act A) B s blank blank ==>
  opening act B (polls f Poll) h M n z X s ==> honest f act h 0 (X 0) M n ==>
  late f act h (parts B) X M n Y N k ==> i < parts B ==>
  fenced f act (all_reads B) (all_writes B) (word_byte B) (core (Y i))
proof
  intro; have st "stops f act (polls f Leave) (heading f act (polls f Leave) (resting_with act A))" { apply drives_stops }
  have kid "!j. child B j ==> waits f act B j (polls f Poll j) /\ leaves_alone f act (polls f Leave j)" { apply children >> assumption }
  unfold_at h5 [drives_def]
  apply all_fenced "f" "act" "h" "B" "polls f Poll" "polls f Leave" "heading f act (polls f Leave) (resting_with act A)" "X" "M" "n" "z" "Y" "N" "k" "s" >> assumption
qed

theorem drives_end: !f act h B Poll Leave A X M n z Y N k s.
  word_ok B ==> 0 < parts B ==> decent f act ==>
  (!j. child B j ==> child_code f act B j (Poll j) (Leave j)) ==>
  drives f act (polls f Leave) (resting_with act A) B s blank blank ==>
  opening act B (polls f Poll) h M n z X s ==> honest f act h 0 (X 0) M n ==>
  late f act h (parts B) X M n Y N k ==> act (counter (core (Y 0))) = Rest ==>
  ?C v. kin blank B C /\ A C v /\ shed v = shed (core (Y 0)) /\
    !q. own (all_reads B) (all_writes B) q ==> newest N h k q = memory v q
proof
  intro
  have st "stops f act (polls f Leave) (heading f act (polls f Leave) (resting_with act A))" { apply drives_stops }
  unfold_at h5 [drives_def]
  obtain "?C v out gave. kin blank B C /\ heading f act (polls f Leave) (resting_with act A) C v out gave /\ (!j. ~out j) /\ shed v = shed (core (Y 0)) /\ !q. own (all_reads B) (all_writes B) q ==> newest N h k q = memory v q"
  { apply block_runs "f" "act" "h" "B" "Poll" "Leave" "heading f act (polls f Leave) (resting_with act A)" "X" "M" "n" "z" "Y" "N" "k" "s" >> assumption }
  have pc "counter v = counter (core (Y 0))" { apply shed_counter; assumption }
  have ry "act (counter (core (Y 0))) = Rest" { assumption }
  have rv "act (counter v) = Rest" { rewrite [pc]; assumption }
  have q "sort (act (counter v)) = 0" { rewrite [rv, sort_def] }
  note k fair_all "f" "act" "polls f Leave" "resting_with act A"; unfold_at k [fair_def]
  have k2 "!B u out gave. heading f act (polls f Leave) (resting_with act A) B u out gave ==> resting_with act A B u out gave \/ moves_on f act (polls f Leave) (heading f act (polls f Leave) (resting_with act A)) B u out gave" { assumption }
  have r "resting_with act A C v out gave \/ moves_on f act (polls f Leave) (heading f act (polls f Leave) (resting_with act A)) C v out gave" { apply k2; assumption }
  have a "A C v"
  { cases r { have y "resting_with act A C v out gave" { assumption }; unfold_at y [resting_with_def]; assumption }
    { have y "moves_on f act (polls f Leave) (heading f act (polls f Leave) (resting_with act A)) C v out gave" { assumption }; unfold_at y [moves_on_def]
      have c "call_stop f act C (heading f act (polls f Leave) (resting_with act A) C) v out gave \/ take_stop f act C (heading f act (polls f Leave) (resting_with act A) C) v out gave \/ ?D. kin gave C D /\ give_stop f act D (polls f Leave) (heading f act (polls f Leave) (resting_with act A) D) v out gave" { assumption }
      cases c
      { have z "call_stop f act C (heading f act (polls f Leave) (resting_with act A) C) v out gave" { assumption }; unfold_at z [call_stop_def]; have e "act (counter v) = Call keeps back w" { assumption }; unfold_at q [e, sort_def]; arith }
      { have z "take_stop f act C (heading f act (polls f Leave) (resting_with act A) C) v out gave" { assumption }; unfold_at z [take_stop_def]; have s3 "sort (act (counter v)) = 3" { apply sort_asks "act" "v" "x" "t"; assumption }; arith }
      { have z "give_stop f act C' (polls f Leave) (heading f act (polls f Leave) (resting_with act A) C') v out gave" { assumption }; unfold_at z [give_stop_def]; have s4 "sort (act (counter v)) = 4" { apply sort_tells "act" "v" "start_at C' j" "number C' j"; assumption }; arith } } }
  exists "C"; exists "v"; conjs >> assumption
qed
