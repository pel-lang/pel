primrec lse_respects:
  (!(I:num -> bool). lse_respects Quiet I <=> T) /\
  (!y w rest I. lse_respects (Race y w rest) I <=> I y /\ I w /\ lse_respects rest I);

define lse_closed (E:num -> num -> num -> num -> bool) I =
  (!x a b v. I x /\ x < WORD /\ v < WORD /\ E x a b v ==> I v);

theorem lse_snapshot: !R W a s f x v y t.
  lse_try R W a s f x v y t ==> x = load 8 (memory s) a
proof
  intro; unfold_at h1 [lse_try_def]; use mach_cases "s"
  unfold_at h2 [h6, lse_observe_def]; rewrite [h6, memory_def]; assumption
qed

theorem lse_injected: !w a t. w < WORD ==> load 8 (memory (lse_write a w t)) a = w
proof
  intro; use mach_cases "t"
  unfold [h2, lse_write_def, lse_store_def, memory_def]; apply storeq_hit; assumption
qed

theorem lse_lift: !schedule R W a s P Q I.
  lse_runs schedule R W a s P /\ lse_schedule schedule /\ lse_respects schedule I /\ I (load 8 (memory s) a) /\
  (!x v t. I x /\ P x v t ==> Q x v t) ==>
  lse_runs schedule R W a s Q
proof
  apply interference_induct
  { intro; unfold_at h1 [lse_runs_def, lse_success_def]
    unfold [lse_runs_def, lse_success_def]; exists "x" "v" "t"; split { assumption }
    { apply h5 { use lse_snapshot "R" "W" "a" "s" "\i. i" "x" "v" "x" "t"; rewrite [h7]; assumption } { assumption } } }
  { intro; unfold_at h2 [lse_runs_def]; unfold_at h3 [lse_schedule_def]; unfold_at h4 [lse_respects_def]
    rewrite [lse_runs_def]; cases h2
    { left; unfold_at h2 [lse_success_def]; unfold [lse_success_def]; exists "x" "v" "t"; split { assumption }
      { apply h6 { use lse_snapshot "R" "W" "a" "s" "lse_write a x0" "x" "v" "x" "t"; rewrite [h12]; assumption } { assumption } } }
    { right; exists "x" "v" "t"; split { assumption }; split { assumption }
      apply h1 "R" "W" "a" "lse_write a x1 t" "P" "Q" "I" >> {
        assumption | { use lse_injected "x1" "a" "t"; simp } } } }
qed

define lse_api code len E n =
  (!R W h p r z c nf vf schedule.
    loaded code h p /\ aligned p /\ p + len < WORD /\
    (!q. p <= q /\ q < p + len ==> R q /\ ~W q) /\ fine r h /\ stack R W r n /\
    lse_owner R W (r 0) (r 31) n /\ lse_schedule schedule ==>
    lse_runs schedule R W (r 0) (Mach r z c p h nf vf) (lse_post n E r h));

define lse_preserves code len E n I =
  (!R W h p r z c nf vf schedule.
    loaded code h p /\ aligned p /\ p + len < WORD /\
    (!q. p <= q /\ q < p + len ==> R q /\ ~W q) /\ fine r h /\ stack R W r n /\
    lse_owner R W (r 0) (r 31) n /\ lse_schedule schedule /\
    I (load 8 h (r 0)) /\ lse_respects schedule I ==>
    lse_runs schedule R W (r 0) (Mach r z c p h nf vf)
      (\x v t. lse_post n E r h x v t /\ I x /\ I (load 8 (memory t) (r 0))));

theorem lse_invariant: !code len E n I.
  lse_api code len E n /\ lse_closed E I ==> lse_preserves code len E n I
proof
  intro; unfold_at h1 [lse_api_def]; unfold_at h2 [lse_closed_def]
  unfold [lse_preserves_def]; intro
  use h1 "R" "W" "h" "p" "r" "z" "c" "nf" "vf" "schedule"
  apply lse_lift "schedule" "R" "W" "r 0" "Mach r z c p h nf vf" "lse_post n E r h" "\x v t. lse_post n E r h x v t /\ I x /\ I (load 8 (memory t) (r 0))" "I" >>
    { assumption | { rewrite [memory_def]; assumption } |
      { intro; split { assumption }; split { assumption }
        use mach_cases "t"
        unfold_at h15 [lse_post_def, h16, at_def]
        rewrite [h16, memory_def, h21]; apply h2 "x" "r 1" "r 2" "v" >> assumption } }
qed

inductive lse_history:
  (!(E:num -> num -> num -> num -> bool) (x:num). lse_history E x x) /\
  (!E start prev action arg next. lse_history E start prev ==>
    prev < WORD ==> next < WORD ==> E prev action arg next ==> lse_history E start next);

theorem lse_chain_closed: !E start next. lse_history E start next ==>
  !I. lse_closed E I /\ I start ==> I next
proof
  apply lse_history_induct
  { intro; assumption }
  { intro; have before "I prev" { apply h1 >> assumption }
    unfold_at h5 [lse_closed_def]; apply h5 "prev" "action" "arg" "next" >> assumption }
qed
