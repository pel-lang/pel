define part_ends f act B j (Leave:mach -> bool) m =
  ?t. reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) t /\
    tells_word act t (done_at B j) (number B j) /\ heads f nothing nothing Leave (pass (shed t));

theorem part_enough: !f act B j Leave m. decent f act ==> part_ends f act B j Leave m ==> part_sound f act B j (heads f nothing nothing Leave) m
proof intro; unfold_at h2 [part_ends_def]; apply part_by "f" "act" "B" "j" "heads f nothing nothing Leave" "m" "t" >> assumption qed

define child_code f act B j Poll Leave = (poll_stop f act B j Poll /\ alone_stop f act Leave);

define polls f (Poll:num -> mach -> bool) = \j. heads f nothing nothing (Poll j);

theorem children: !f act B Poll Leave. decent f act ==> (!j. child B j ==> child_code f act B j (Poll j) (Leave j)) ==>
  !j. child B j ==> waits f act B j (polls f Poll j) /\ leaves_alone f act (polls f Leave j)
proof
  intro; have c "child_code f act B j (Poll j) (Leave j)" { apply h2; assumption }; unfold_at c [child_code_def]; unfold [polls_def]; split { apply waits_by >> assumption } { apply leaves_by >> assumption }
qed

theorem block_runs: !f act h B Poll Leave Stop X M n z Y N k s.
  word_ok B ==> 0 < parts B ==> decent f act ==>
  (!j. child B j ==> child_code f act B j (Poll j) (Leave j)) ==>
  stops f act (polls f Leave) Stop ==> soon f B (Stop B) s blank blank ==>
  opening act B (polls f Poll) h M n z X s ==> honest f act h 0 (X 0) M n ==>
  late f act h (parts B) X M n Y N k ==> act (counter (core (Y 0))) = Rest ==>
  ?C v out gave. kin blank B C /\ Stop C v out gave /\ (!j. ~out j) /\ shed v = shed (core (Y 0)) /\
    !q. own (all_reads B) (all_writes B) q ==> newest N h k q = memory v q
proof
  intro; note t0 together_runs; unfold_at t0 [together_claim_def]
  have kid "!j. child B j ==> waits f act B j (polls f Poll j) /\ leaves_alone f act (polls f Leave j)" { apply children >> assumption }
  obtain "?C v out gave. kin blank B C /\ soon f C (Stop C) v out gave /\ shed v = shed (core (Y 0)) /\ (act (counter v) = Rest ==> Stop C v out gave /\ (!j. ~out j) /\ !q. own (all_reads B) (all_writes B) q ==> newest N h k q = memory v q)" { apply h11 "f" "act" "h" "B" "polls f Poll" "polls f Leave" "Stop" "X" "M" "n" "z" "Y" "N" "k" "s" >> assumption }
  have pc "counter v = counter (core (Y 0))" { apply shed_counter; assumption }
  have ry "act (counter (core (Y 0))) = Rest" { assumption }
  have rv "act (counter v) = Rest" { rewrite [pc]; assumption }
  have fin "act (counter v) = Rest ==> Stop C v out gave /\ (!j. ~out j) /\ !q. own (all_reads B) (all_writes B) q ==> newest N h k q = memory v q" { assumption }
  have two "Stop C v out gave /\ (!j. ~out j) /\ !q. own (all_reads B) (all_writes B) q ==> newest N h k q = memory v q" { apply fin; assumption }
  cases two; exists "C"; exists "v"; exists "out"; exists "gave"; conjs >> assumption
qed

define only B (Stop:mach -> (num -> bool) -> (num -> bool) -> bool) C u out gave = ((C:pool) = B /\ Stop u out gave);

define stops_on f act B Q Stop = !u out gave. Stop u out gave ==> stops_at f act B Q Stop u out gave;

theorem block_runs_on: !f act h B Poll Leave Stop X M n z Y N k s.
  word_ok B ==> 0 < parts B ==> decent f act ==>
  (!j. child B j ==> child_code f act B j (Poll j) (Leave j)) ==>
  stops_on f act B (polls f Leave) Stop ==> soon f B Stop s blank blank ==>
  opening act B (polls f Poll) h M n z X s ==> honest f act h 0 (X 0) M n ==>
  late f act h (parts B) X M n Y N k ==> act (counter (core (Y 0))) = Rest ==>
  ?v out gave. Stop v out gave /\ (!j. ~out j) /\ shed v = shed (core (Y 0)) /\
    !q. own (all_reads B) (all_writes B) q ==> newest N h k q = memory v q
proof
  intro
  have e "(only B Stop) B = Stop" { ext; ext; ext; rewrite [only_def]; simp }
  have st "stops f act (polls f Leave) (only B Stop)"
  { unfold [stops_def]; intro; have z "(only B Stop) B' u out gave" { assumption }; unfold_at z [only_def]; have cb "B' = B" { assumption }; exists "B"; split { rewrite [cb]; apply kin_same }
    { rewrite [e]; have so "stops_on f act B (polls f Leave) Stop" { assumption }; unfold_at so [stops_on_def]; have g "!u out gave. Stop u out gave ==> stops_at f act B (polls f Leave) Stop u out gave" { assumption }; apply g; assumption } }
  obtain "?C v out gave. kin blank B C /\ (only B Stop) C v out gave /\ (!j. ~out j) /\ shed v = shed (core (Y 0)) /\ !q. own (all_reads B) (all_writes B) q ==> newest N h k q = memory v q"
  { apply block_runs "f" "act" "h" "B" "Poll" "Leave" "only B Stop" "X" "M" "n" "z" "Y" "N" "k" "s" { assumption } { assumption } { assumption } { assumption } { assumption } { rewrite [e]; assumption } { assumption } { assumption } { assumption } { assumption } }
  have two "C = B /\ Stop v out gave" { have z "(only B Stop) C v out gave" { assumption }; unfold_at z [only_def]; split >> assumption }
  cases two; exists "v"; exists "out"; exists "gave"; conjs >> assumption
qed
