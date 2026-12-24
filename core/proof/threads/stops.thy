define decent (f:num -> instr) act = !p. act p = Quiet \/ f p = Undefined;

theorem stays: !f R W s. f (counter s) = Undefined ==> step s f R W = s
proof
  intro; have g "!s. f (counter s) = Undefined ==> step s f R W = s"
  { apply mach_induct; intro; unfold_at h2 [counter_def]; rewrite [step_def, h2, go_def] }
  apply g; assumption
qed

theorem reaches_head: !f R W s t. reaches f R W s t ==> t = s \/ reaches f R W (step s f R W) t
proof
  apply reaches_induct { intro; left; simp } { intro; right; cases h1 { have e "t = step s f R W" { assumption }; rewrite [e]; apply reaches_rule1 } { apply reaches_rule2; assumption } }
qed

theorem reaches_stuck: !f R W s t. reaches f R W s t ==> step s f R W = s ==> t = s
proof
  apply reaches_induct { intro; simp }
  { intro; have e "step s f R W = s" { assumption }
    have g "step (step s f R W) f R W = step s f R W ==> t = step s f R W" { assumption }
    have t1 "t = step s f R W" { apply g; rewrite [e, e] }
    rewrite [t1]; assumption }
qed

theorem reaches_both: !f R W s t. reaches f R W s t ==> reaches f R W s t /\ !u. reaches f R W s u ==> reaches f R W u t \/ reaches f R W t u
proof
  apply reaches_induct { intro; split { apply reaches_rule1 } { intro; right; assumption } }
  { intro; cases h1; split { apply reaches_rule2; assumption }
    { intro; have c "u = s \/ reaches f R W (step s f R W) u" { apply reaches_head; assumption }
      cases c { left; have e "u = s" { assumption }; rewrite [e]; apply reaches_rule2; assumption }
      { have g "!u. reaches f R W (step s f R W) u ==> reaches f R W u t \/ reaches f R W t u" { assumption }; apply g; assumption } } }
qed

theorem reaches_line: !f R W s t u. reaches f R W s t ==> reaches f R W s u ==> reaches f R W u t \/ reaches f R W t u
proof
  intro; have b "reaches f R W s t /\ !u. reaches f R W s u ==> reaches f R W u t \/ reaches f R W t u" { apply reaches_both; assumption }
  cases b; apply h3; assumption
qed

theorem run_all: !f act R W s t u. decent f act ==> reaches f R W s t ==> f (counter t) = Undefined ==> reaches f R W s u ==>
  u = t \/ act (counter u) = Quiet /\ ~(step u f R W = u) /\ reaches f R W (step u f R W) t
proof
  intro; have st "step t f R W = t" { apply stays; assumption }
  have c "reaches f R W u t \/ reaches f R W t u" { apply reaches_line "f" "R" "W" "s" >> assumption }
  cases c
  { by_cases "step u f R W = u"
    { left; have e "t = u" { apply reaches_stuck "f" "R" "W" >> assumption }; rewrite [e] }
    { have k "t = u \/ reaches f R W (step u f R W) t" { apply reaches_head; assumption }
      cases k { left; have e "t = u" { assumption }; rewrite [e] }
      { right; unfold_at h1 [decent_def]; note d h1 "counter u"; conjs
        { cases d { assumption } { have e "step u f R W = u" { apply stays; assumption }; absurd } }
        { assumption } { assumption } } } }
  { left; apply reaches_stuck "f" "R" "W" >> assumption }
qed

theorem busy_stuck: !f act p a. decent f act ==> act p = a ==> ~(a = Quiet) ==> f p = Undefined
proof
  intro; unfold_at h1 [decent_def]; note d h1 "p"; cases d { have q "act p = Quiet" { assumption }; unfold_at q [h2]; absurd } { assumption }
qed

primrec quietly:
  (quietly Rest <=> F) /\
  (quietly Quiet <=> T) /\
  (!keeps back w. quietly (Call keeps back w) <=> F) /\
  (!w d t x. quietly (First w d t x) <=> F) /\
  (!w l t x. quietly (Last w l t x) <=> F) /\
  (!d. quietly (Fence d) <=> F) /\
  (!w d g l s t x. quietly (Swap w d g l s t x) <=> F);

theorem loud_stuck: !f act p a. decent f act ==> act p = a ==> ~quietly a ==> f p = Undefined
proof
  intro; apply busy_stuck "f" "act" "p" "a" { assumption } { assumption }
  { intro; have q "a = Quiet" { assumption }; have t "quietly a" { rewrite [q, quietly_def] }; absurd }
qed

theorem rest_stuck: !f act p. decent f act ==> act p = Rest ==> f p = Undefined
proof intro; apply loud_stuck "f" "act" "p" "Rest" { assumption } { assumption } { simp [quietly_def] } qed

theorem call_stuck: !f act p keeps back w. decent f act ==> act p = Call keeps back w ==> f p = Undefined
proof intro; apply loud_stuck "f" "act" "p" "Call keeps back w" { assumption } { assumption } { simp [quietly_def] } qed

theorem asks_stuck: !f act s x t. decent f act ==> asks_word act s x t ==> f (counter s) = Undefined
proof intro; unfold_at h2 [asks_word_def]; apply loud_stuck "f" "act" "counter s" "First 8 d t x" { assumption } { assumption } { simp [quietly_def] } qed

theorem tells_stuck: !f act s a v. decent f act ==> tells_word act s a v ==> f (counter s) = Undefined
proof intro; unfold_at h2 [tells_word_def]; apply loud_stuck "f" "act" "counter s" "Last 8 T t x" { assumption } { assumption } { simp [quietly_def] } qed

theorem part_by: !f act B j Q m t. decent f act ==>
  reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) t ==>
  tells_word act t (done_at B j) (number B j) ==> Q (pass (shed t)) ==> part_sound f act B j Q m
proof
  intro; unfold [part_sound_def]; intro
  have st "f (counter t) = Undefined" { apply tells_stuck "f" "act" "t" "done_at B j" "number B j" >> assumption }
  have c "u = t \/ act (counter u) = Quiet /\ ~(step u f (part_reads B j) (part_writes B j) = u) /\ reaches f (part_reads B j) (part_writes B j) (step u f (part_reads B j) (part_writes B j)) t" { apply run_all "f" "act" "part_reads B j" "part_writes B j" "placed_on (part_entry B j) m" >> assumption }
  cases c { right; have e "u = t" { assumption }; rewrite [e]; split >> assumption } { left; split >> assumption }
qed

theorem quiet_tells: !act s a v. act (counter s) = Quiet ==> ~tells_word act s a v
proof
  intro; unfold_at h2 [tells_word_def]; have k "quietly (act (counter s))" { rewrite [h1, quietly_def] }
  have l "act (counter s) = Last 8 T t x" { assumption }; unfold_at k [l, quietly_def]; absurd
qed

theorem part_end: !f act B j m e t. decent f act ==>
  reaches f (part_reads B j) (part_writes B j) (placed_on (part_entry B j) m) t ==>
  tells_word act t (done_at B j) (number B j) ==> part_run f act B j m e ==> e = t
proof
  intro; unfold_at h4 [part_run_def]
  have st "f (counter t) = Undefined" { apply tells_stuck "f" "act" "t" "done_at B j" "number B j" >> assumption }
  have c "e = t \/ act (counter e) = Quiet /\ ~(step e f (part_reads B j) (part_writes B j) = e) /\ reaches f (part_reads B j) (part_writes B j) (step e f (part_reads B j) (part_writes B j)) t" { apply run_all "f" "act" "part_reads B j" "part_writes B j" "placed_on (part_entry B j) m" >> assumption }
  cases c { assumption } { have no "~tells_word act e (done_at B j) (number B j)" { apply quiet_tells; assumption }; absurd }
qed
