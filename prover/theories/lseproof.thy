theorem lse_trans: !b k r. abi b k /\ abi k r ==> abi b r
proof
  intro; unfold [abi_def]; intro
  have a "b y = k y" { apply lse_preserved >> assumption }
  have d "k y = r y" { apply lse_preserved >> assumption }
  rewrite [a, d]
qed

theorem lse_after: !need E r h k g x v t.
  lse_retry need r h k g /\ lse_post (48 + need) E k g x v t ==>
  lse_post (48 + need) E r h x v t
proof
  intro; unfold_at h1 [lse_retry_def]
  have pc "k 30 = r 30" { apply lse_preserved { assumption } { left; simp } }
  have sp "k 31 = r 31" { apply lse_preserved { assumption } { left; simp } }
  use mach_cases "t"
  unfold_at h2 [lse_post_def, h7, at_def, pc, sp, h3, h4, h5]
  unfold [lse_post_def, h7, at_def]
  conjs >> { assumption | { apply lse_trans "x0" "k" >> assumption } |
    { unfold [lse_frame_def]; intro
      unfold_at h6 [lse_frame_def]; unfold_at h14 [lse_frame_def]; use h6 "q"; use h14 "q"; simp } }
qed

theorem lse_quiet: !image len need E R W p r h z c nf vf (P:num -> num -> mach -> bool).
  lse_callback image len need E /\ lse_ready image len need R W p r h /\
  (!x v t. lse_post (48 + need) E r h x v t ==> P x v t) ==>
  lse_runs Quiet R W (r 0) (Mach r z c p h nf vf) P
proof
  intro; use lse_probe "image" "len" "need" "E" "R" "W" "p" "r" "h" "z" "c" "nf" "vf"
  use lse_win "image" "len" "need" "E" "R" "W" "p" "r" "h" "x" "v" "k" "g" "z1" "c1" "nf1" "vf1"
  unfold [lse_runs_def, lse_success_def]; exists "x" "v" "t"
  split
  { unfold [lse_try_def]; split
    { unfold_at h2 [lse_ready_def]; unfold_at h14 [lse_owner_def]; assumption }
    { exists "u" "Mach k z1 c1 (p + 72) g nf1 vf1" "j"; conjs >> assumption } }
  { apply h3; assumption }
qed

define lse_progress image len need E schedule =
  (!R W p r h z c nf vf (P:num -> num -> mach -> bool).
   lse_ready image len need R W p r h /\
   (!x v t. lse_post (48 + need) E r h x v t ==> P x v t) ==>
   lse_runs schedule R W (r 0) (Mach r z c p h nf vf) P);

theorem lse_race: !image len need E y w rest.
  lse_callback image len need E /\ y < WORD /\ w < WORD /\
  lse_progress image len need E rest ==>
  lse_progress image len need E (Race y w rest)
proof
  intro; unfold [lse_progress_def]; intro
  have cell "lse_cell R W (r 0)" { unfold_at h5 [lse_ready_def]; unfold_at h10 [lse_owner_def]; assumption }
  use lse_probe "image" "len" "need" "E" "R" "W" "p" "r" "h" "z" "c" "nf" "vf"
  use lse_compete "image" "len" "need" "E" "R" "W" "p" "r" "h" "x" "v" "k" "g" "y"
  have load "y = load 8 (store 8 g (r 0) y) (r 0)"
    { have got "load 8 (store 8 g (r 0) y) (r 0) = y" { apply storeq_hit; assumption }; rewrite [got] }
  rewrite [lse_runs_def]
  cases "y = x"
  { left
    have same "x = load 8 (store 8 g (r 0) y) (r 0)" { have got "load 8 (store 8 g (r 0) y) (r 0) = y" { apply storeq_hit; assumption }; rewrite [got]; rewrite [h12] }
    use lse_win "image" "len" "need" "E" "R" "W" "p" "r" "h" "x" "v" "k" "store 8 g (r 0) y" "z1" "c1" "nf1" "vf1"
    unfold [lse_success_def]; exists "x" "v" "t"
    split
    { unfold [lse_try_def]; split { assumption }
      { exists "u" "Mach k z1 c1 (p + 72) g nf1 vf1" "j"
        unfold [lse_write_def, lse_store_def]; conjs >> assumption } }
    { apply h6; assumption } }
  { right
    use lse_lose "image" "len" "need" "E" "R" "W" "p" "r" "h" "x" "v" "k" "store 8 g (r 0) y" "z1" "c1" "nf1" "vf1" "y" "w"
    exists "x" "v" "Mach (UPDATE k 10 y) z1' c1' p (store 8 g (r 0) y) nf1' vf1'"
    split { assumption }
    split
    { unfold [lse_try_def]; split { assumption }
      { exists "u" "Mach k z1 c1 (p + 72) g nf1 vf1" "j"
        unfold [lse_write_def, lse_store_def]; conjs >> assumption } }
    { unfold_at h4 [lse_progress_def]
      have later "!x1 v1 t1. lse_post (48 + need) E (UPDATE k 10 y) (store 8 (store 8 g (r 0) y) (r 0) w) x1 v1 t1 ==> P x1 v1 t1"
        { intro; apply h6; apply_some lse_after >> assumption }
      use h4 "R" "W" "p" "UPDATE k 10 y" "store 8 (store 8 g (r 0) y) (r 0) w" "z1'" "c1'" "nf1'" "vf1'" "P"
      have eq "UPDATE k 10 y 0 = r 0" { unfold_at h16 [lse_retry_def]; assumption }
      unfold_at h17 [eq]
      unfold [lse_write_def, lse_store_def]; assumption } }
qed

theorem lse_finite: !schedule image len need E.
  lse_schedule schedule /\ lse_callback image len need E ==> lse_progress image len need E schedule
proof
  apply interference_induct
  { intro; unfold [lse_progress_def]; intro; apply lse_quiet "image" "len" "need" "E" >> assumption }
  { intro; unfold_at h2 [lse_schedule_def]; apply lse_race >> { assumption | { apply h1 >> assumption } } }
qed

theorem lse_linked: !image len need P E.
  lse_total P /\ lse_function image len need P E /\ blen image = len ==>
  !R W h p r z c nf vf schedule.
    loaded (lse_image image) h p /\ aligned p /\ p + (92 + len) < WORD /\
    untouched W p (p + 92 + len) /\ fine r h /\ stack R W r (48 + need) /\
    lse_owner R W (r 0) (r 31) (48 + need) /\ lse_schedule schedule ==>
    lse_runs schedule R W (r 0) (Mach r z c p h nf vf) (lse_post (48 + need) E r h)
proof
  intro; use lse_invoke "image" "len" "need" "P" "E"
  use lse_finite "schedule" "image" "len" "need" "E"
  unfold_at h13 [lse_progress_def]
  apply h13 { unfold [lse_ready_def]; conjs >> { assumption | { apply lse_installed >> assumption } } }
  { intro; assumption }
qed
