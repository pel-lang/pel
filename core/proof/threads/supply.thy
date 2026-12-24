theorem part_from: !f act B j Leave Good m. decent f act ==>
  returns f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m)
    (\t. tells_word act t (done_at B j) (number B j) /\ heads f nothing nothing Leave (pass (shed t)) /\ Good t) ==>
  part_ends f act B j Leave m /\ !e. part_run f act B j m e ==> Good e
proof
  intro; unfold_at h2 [returns_def]
  have re "reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) t" { assumption }
  have te "tells_word act t (done_at B j) (number B j)" { assumption }
  split
  { unfold [part_ends_def]; exists "t"; conjs >> assumption }
  { intro; have q "e = t" { apply part_end "f" "act" "B" "j" "m" >> assumption }; rewrite [q]; assumption }
qed

theorem give_by: !f act B Leave Stop u out gave j. decent f act ==> child B j ==> ~gave j ==>
  tells_word act u (start_at B j) (number B j) ==>
  covers (may_see B out) (part_reads B j) ==> covers (may_set B out) (part_writes B j) ==>
  part_ends f act B j (Leave j) (memory u) ==>
  returns f (may_see B (UPDATE out j T)) (may_set B (UPDATE out j T)) (pass u) (\v. Stop v (UPDATE out j T) (UPDATE gave j T)) ==>
  give_stop f act B (polls f Leave) Stop u out gave
proof
  intro; unfold_at h8 [returns_def]; unfold [give_stop_def]; exists "j"; conjs { assumption } { assumption } { assumption } { assumption } { assumption }
  { unfold [polls_def]; apply part_enough >> assumption }
  { unfold [soon_def]; exists "t"; split >> assumption }
qed

theorem take_by: !f act B Stop u out gave j t x. child B j ==> out j ==> asks_word act u x t ==> bank u x = done_at B j ==>
  (!i. child B i ==> out i ==> done_at B i = done_at B j ==> i = j) ==>
  (!w. w < WORD ==> ~(w = number B j) ==> returns f (may_see B out) (may_set B out) (gain u t w) (\v. Stop v out gave)) ==>
  (!e. part_run f act B j (memory u) e ==>
    returns f (may_see B (UPDATE out j F)) (may_set B (UPDATE out j F)) (taken_back B j u e t) (\v. Stop v (UPDATE out j F) gave)) ==>
  take_stop f act B Stop u out gave
proof
  intro; unfold [take_stop_def]; exists "j"; exists "t"; exists "x"; conjs { assumption } { assumption } { assumption } { assumption } { assumption }
  { intro; have r "returns f (may_see B out) (may_set B out) (gain u t w) (\v. Stop v out gave)" { apply h6 >> assumption }; unfold_at r [returns_def]; unfold [soon_def]; exists "t'"; split >> assumption }
  { intro; have r "returns f (may_see B (UPDATE out j F)) (may_set B (UPDATE out j F)) (taken_back B j u e t) (\v. Stop v (UPDATE out j F) gave)" { apply h7; assumption }; unfold_at r [returns_def]; unfold [soon_def]; exists "t'"; split >> assumption }
qed

theorem kept_out: !f B out u v j q. reaches f (may_see B out) (may_set B out) u v ==> out j ==> part_owns B j q ==> memory v q = memory u q
proof
  intro; apply reaches_outside "f" "may_see B out" "may_set B out" { assumption } { intro; have no "~part_owns B j q" { apply set_not_part "B" "out" >> assumption }; absurd }
qed

theorem wait_by: !f act B j Poll Leave. (!u. Poll u ==> ?t x. asks_word act u x t /\ bank u x = start_at B j /\ gain u t (number B j) = part_entry B j /\
    !v. v < WORD ==> ~(v = number B j) ==> returns f nothing nothing (gain u t v) Poll) ==>
  (!u. Leave u ==> act (counter u) = Rest) ==> child_code f act B j Poll Leave
proof
  intro; unfold [child_code_def]; split
  { unfold [poll_stop_def]; intro; have r "?t x. asks_word act u x t /\ bank u x = start_at B j /\ gain u t (number B j) = part_entry B j /\ !v. v < WORD ==> ~(v = number B j) ==> returns f nothing nothing (gain u t v) Poll" { apply h1; assumption }
    cases r; right; exists "t"; exists "x"; conjs { assumption } { assumption } { assumption }
    { intro; have g "!v. v < WORD ==> ~(v = number B j) ==> returns f nothing nothing (gain u t v) Poll" { assumption }; have z "returns f nothing nothing (gain u t v) Poll" { apply g >> assumption }; unfold_at z [returns_def]; unfold [heads_def]; exists "t'"; split >> assumption } }
  { unfold [alone_stop_def]; intro; left; apply h2; assumption }
qed
