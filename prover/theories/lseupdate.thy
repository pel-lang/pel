define lse_ready image len need R W p r h =
  (lse_text image len h p /\ untouched W p (p + 92 + len) /\ fine r h /\
   stack R W r (48 + need) /\ lse_owner R W (r 0) (r 31) (48 + need));

define lse_pending image len need E R W p r h x v k g =
  (lse_ready image len need R W p r h /\ lse_text image len g p /\ fine k g /\
   lse_prepared (UPDATE r 8 x) v k /\ x < WORD /\ v < WORD /\
   E x (r 1) (r 2) v /\ lse_frame (r 31) (48 + need) (r 0) h g);

theorem lse_guard: !R W r x n.
  stack R W r n /\ lse_owner R W (r 0) (r 31) n ==>
  stack (lse_local R (r 0)) (lse_local W (r 0)) (UPDATE r 8 x) n
proof
  intro; unfold_at h1 [stack_def]; unfold_at h2 [lse_owner_def]
  simp [stack_def, lse_local_def, UPDATE_def]
  intro
  have rw "R q /\ W q" { apply h4 >> assumption }
  have out "~(r 0 <= q /\ q < r 0 + 8)" { intro; apply h5 "q" >> assumption }
  cases rw; simp
qed

theorem lse_no_write: !W p e a. untouched W p e ==> untouched (lse_local W a) p e
proof
  intro; unfold_at h1 [untouched_def]; unfold [untouched_def, lse_local_def]
  intro; apply h1 "q" >> assumption
qed

theorem lse_probe: !image len need E R W p r h z c nf vf.
  lse_callback image len need E /\ lse_ready image len need R W p r h ==>
  ?u x v k z1 c1 g nf1 vf1.
    lse_observe (Mach r z c p h nf vf) (r 0) x u /\
    runs (lse_local R (r 0)) (lse_local W (r 0)) u (Mach k z1 c1 (p + 72) g nf1 vf1) /\
    x = load 8 g (r 0) /\ lse_pending image len need E R W p r h x v k g
proof
  intro
  have initial "lse_ready image len need R W p r h" { assumption }
  unfold_at h2 [lse_ready_def]
  have rw "stack (lse_local R (r 0)) (lse_local W (r 0)) (UPDATE r 8 (load 8 h (r 0))) (48 + need)"
    { apply lse_guard >> assumption }
  use lse_no_write "W" "p" "p + 92 + len" "r 0"
  have small "load 8 h (r 0) < WORD" { apply loadq_word "r" >> assumption }
  have fr "fine (UPDATE r 8 (load 8 h (r 0))) h" { apply fine_update >> assumption }
  have sp "UPDATE r 8 (load 8 h (r 0)) 31 = DIFF (r 31) 48 + 48"
    { unfold_at h5 [stack_def]
      have le "48 <= r 31" { arith }
      use diff_spec "r 31" "48"; simp [UPDATE_def]; arith }
  use lse_compute "image" "len" "need" "E" "lse_local R (r 0)" "lse_local W (r 0)" "h" "p" "UPDATE r 8 (load 8 h (r 0))" "z" "c" "nf" "vf" "DIFF (r 31) 48"
  exists "Mach (UPDATE r 8 (load 8 h (r 0))) z c (p + 4) h nf vf" "load 8 h (r 0)" "v" "b" "z2" "c2" "g" "nf2" "vf2"
  split
  { unfold_at h2 [lse_text_def]; use lse_ldar_decode "h" "p"
    have pc "WADD p 4 = p + 4" { apply wadd_plus; arith }
    simp [lse_observe_def] }
  split { assumption }
  have fg "fine b g" { apply_some lse_push_fine >> assumption }
  have frame "!q. ~(r 31 <= q + (48 + need) /\ q < r 31) ==> g q = h q"
    { intro; apply h11; simp [UPDATE_def] }
  simp_at h10 [UPDATE_def]
  split
  { apply load_same; intro
    have e "g j = h j"
      { apply frame; unfold_at h6 [lse_owner_def]; apply h14 >> assumption }
    simp }
  unfold [lse_pending_def]; conjs
  { assumption }
  { apply lse_text_same "image" "len" "h" { assumption } { apply lse_frame_same "R" "W" "h" "g" "r" "48 + need" >> assumption } }
  { assumption }
  { assumption }
  { assumption }
  { unfold_at h9 [lse_prepared_def]; unfold_at fg [fine_def]; have below "b 9 < WORD" { apply h18 }; simp_at below []; assumption }
  { assumption }
  { unfold [lse_frame_def]; intro; apply frame; assumption }
qed

theorem lse_done: !R W h p k z c nf vf.
  loaded lse_leave h (p + 76) /\ aligned (p + 76) /\ untouched W p (p + 92) /\
  p + 92 < WORD /\ k 10 = k 8 ==>
  ?z1 c1 nf1 vf1. runs R W (Mach k z c (p + 76) h nf vf) (Mach (UPDATE k 0 (k 10)) z1 c1 (k 30) h nf1 vf1)
proof
  intro
  have step "?b z1 c1 nf1 vf1. runs R W (Mach k z c (p + 76) h nf vf) (Mach b z1 c1 (k 30) h nf1 vf1) /\ b = UPDATE k 0 (k 10)"
    { apply lse_via "R" "W" "Mach k z c (p + 76) h nf vf" "k 30" "h" "\b. b = UPDATE k 0 (k 10)" "p" "p + 92"
      { assumption }
      { rewrite [memory_def]; apply lse_finish
        { apply installed_within { apply lse_leave_decode >> assumption } { arith } { simp [lse_sizes]; arith } }
        { assumption } { assumption } } }
  cases step; exists "z1" "c1" "nf1" "vf1"; unfold_at h6 [h7]; assumption
qed

theorem lse_again: !R W h p k z c nf vf.
  loaded lse_leave h (p + 76) /\ aligned (p + 76) /\ untouched W p (p + 92) /\
  p + 92 < WORD /\ ~(k 10 = k 8) ==>
  ?z1 c1 nf1 vf1. runs R W (Mach k z c (p + 76) h nf vf) (Mach k z1 c1 p h nf1 vf1)
proof
  intro
  have step "?b z1 c1 nf1 vf1. runs R W (Mach k z c (p + 76) h nf vf) (Mach b z1 c1 p h nf1 vf1) /\ b = k"
    { apply lse_via "R" "W" "Mach k z c (p + 76) h nf vf" "p" "h" "\b. b = k" "p" "p + 92"
      { assumption }
      { rewrite [memory_def]; apply lse_restart
        { apply installed_within { apply lse_leave_decode >> assumption } { arith } { simp [lse_sizes]; arith } }
        { assumption } { assumption } } }
  cases step; exists "z1" "c1" "nf1" "vf1"; unfold_at h6 [h7]; assumption
qed

theorem lse_store_same: !image len h p R W a v.
  lse_text image len h p /\ untouched W p (p + 92 + len) /\ lse_cell R W a ==>
  lse_text image len (store 8 h a v) p
proof
  intro; apply lse_text_same "image" "len" "h" { assumption }
  { intro; unfold_at h2 [untouched_def]; unfold_at h3 [lse_cell_def]
    apply store_outside; apply lse_gap; intro
    have rw "R q /\ W q" { apply h7 >> assumption }
    cases rw; apply h2 "q" >> assumption }
qed

theorem lse_store_frame: !sp n a h g v.
  lse_frame sp n a h g ==> lse_frame sp n a h (store 8 g a v)
proof
  intro; unfold_at h1 [lse_frame_def]; unfold [lse_frame_def]; intro
  apply lse_outside { assumption } { apply h1 >> assumption }
qed

theorem lse_compete: !image len need E R W p r h x v k g y.
  lse_pending image len need E R W p r h x v k g ==>
  lse_pending image len need E R W p r h x v k (store 8 g (r 0) y)
proof
  intro; unfold_at h1 [lse_pending_def]; unfold [lse_pending_def]
  have cell "lse_cell R W (r 0)" { unfold_at h1 [lse_ready_def]; unfold_at h12 [lse_owner_def]; assumption }
  have ro "untouched W p (p + 92 + len)" { unfold_at h1 [lse_ready_def]; assumption }
  conjs >> { assumption | { apply lse_store_same "image" "len" "g" "p" "R" "W" >> assumption } |
    { apply fine_store; assumption } | { apply lse_store_frame; assumption } }
qed

theorem lse_abi: !r x v k y. lse_prepared (UPDATE r 8 x) v k ==>
  k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\ k 8 = x /\ k 9 = v /\ k 10 = x /\
  abi (UPDATE k 10 y) r /\ k 30 = r 30 /\ k 31 = r 31
proof
  intro; unfold_at h1 [lse_prepared_def]
  have a "abi k r"
    { unfold [abi_def]; intro
      have eq "k y = UPDATE r 8 x y" { apply lse_preserved >> assumption }
      have ne "~(y = 8)" { intro; cases h8 >> arith }
      simp_at eq [UPDATE_def]; assumption }
  simp_at h1 [UPDATE_def]; simp_at h2 [UPDATE_def]; simp_at h3 [UPDATE_def]
  simp_at h4 [UPDATE_def]; simp_at h6 [UPDATE_def]
  conjs >> { assumption | { apply abi_low { simp } { assumption } } | { apply lse_preserved { assumption } { left; simp } } }
qed

theorem lse_swap: !g p k z c nf vf r x v y.
  lse_prepared (UPDATE r 8 x) v k /\ aligned (p + 72) /\ loaded lse_casal g (p + 72) /\
  p + 92 < WORD /\ y = load 8 g (r 0) ==>
  lse_commit (Mach k z c (p + 72) g nf vf) (r 0) x v y
    (Mach (UPDATE k 10 y) z c (p + 76) (if y = x then store 8 g (r 0) v else g) nf vf)
proof
  intro; use lse_abi "r" "x" "v" "k" "y"; use lse_casal_decode "g" "p + 72"
  have pc "WADD (p + 72) 4 = p + 76" { apply wadd_fwd >> { simp | arith } }
  unfold [lse_commit_def]; simp
qed

theorem lse_win: !image len need E R W p r h x v k g z c nf vf.
  lse_pending image len need E R W p r h x v k g /\ x = load 8 g (r 0) ==>
  ?j t. lse_commit (Mach k z c (p + 72) g nf vf) (r 0) x v x j /\
    runs (lse_local R (r 0)) (lse_local W (r 0)) j t /\ lse_post (48 + need) E r h x v t
proof
  intro; unfold_at h1 [lse_pending_def]
  have cell "lse_cell R W (r 0)" { unfold_at h1 [lse_ready_def]; unfold_at h13 [lse_owner_def]; assumption }
  have ro "untouched W p (p + 92 + len)" { unfold_at h1 [lse_ready_def]; assumption }
  have next "lse_text image len (store 8 g (r 0) v) p"
    { apply lse_store_same "image" "len" "g" "p" "R" "W" >> assumption }
  have end "loaded lse_leave (store 8 g (r 0) v) (p + 76)" { unfold_at next [lse_text_def]; assumption }
  have al "aligned p" { unfold_at h3 [lse_text_def]; assumption }
  have lim "p + 92 < WORD" { unfold_at h3 [lse_text_def]; arith }
  have insn "loaded lse_casal g (p + 72)" { unfold_at h3 [lse_text_def]; assumption }
  use lse_aligned "p"; use lse_ro "W" "p" "len"; use lse_no_write "W" "p" "p + 92" "r 0"
  use lse_abi "r" "x" "v" "k" "x"
  have match "UPDATE k 10 x 10 = UPDATE k 10 x 8" { simp [UPDATE_def] }
  use lse_done "lse_local R (r 0)" "lse_local W (r 0)" "store 8 g (r 0) v" "p" "UPDATE k 10 x" "z" "c" "nf" "vf"
  exists "Mach (UPDATE k 10 x) z c (p + 76) (store 8 g (r 0) v) nf vf" "Mach (UPDATE (UPDATE k 10 x) 0 (UPDATE k 10 x 10)) z1 c1 (UPDATE k 10 x 30) (store 8 g (r 0) v) nf1 vf1"
  split
  { use lse_swap "g" "p" "k" "z" "c" "nf" "vf" "r" "x" "v" "x"
    have val "(if x = x then store 8 g (r 0) v else g) = store 8 g (r 0) v" { simp }
    unfold_at h27 [val]; assumption }
  split { assumption }
  unfold [lse_post_def, at_def]
  conjs >> { assumption | { apply abi_low { simp } { assumption } } |
    { apply storeq_hit; assumption } | { apply lse_store_frame; assumption } | { simp [UPDATE_def] } }
qed

define lse_retry need (r:num -> num) h (k:num -> num) g =
  (abi k r /\ k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\
   lse_frame (r 31) (48 + need) (r 0) h g);

theorem lse_lose: !image len need E R W p r h x v k g z c nf vf y w.
  lse_pending image len need E R W p r h x v k g /\ y = load 8 g (r 0) /\ ~(y = x) /\ y < WORD ==>
  ?j z1 c1 nf1 vf1.
    lse_commit (Mach k z c (p + 72) g nf vf) (r 0) x v y j /\
    runs (lse_local R (r 0)) (lse_local W (r 0)) j (Mach (UPDATE k 10 y) z1 c1 p g nf1 vf1) /\
    lse_ready image len need R W p (UPDATE k 10 y) (store 8 g (r 0) w) /\
    lse_retry need r h (UPDATE k 10 y) (store 8 g (r 0) w)
proof
  intro; unfold_at h1 [lse_pending_def]
  have cell "lse_cell R W (r 0)" { unfold_at h1 [lse_ready_def]; unfold_at h15 [lse_owner_def]; assumption }
  have ro "untouched W p (p + 92 + len)" { unfold_at h1 [lse_ready_def]; assumption }
  have next "lse_text image len (store 8 g (r 0) w) p"
    { apply lse_store_same "image" "len" "g" "p" "R" "W" >> assumption }
  have end "loaded lse_leave g (p + 76)" { unfold_at h5 [lse_text_def]; assumption }
  have al "aligned p" { unfold_at h5 [lse_text_def]; assumption }
  have lim "p + 92 < WORD" { unfold_at h5 [lse_text_def]; arith }
  have insn "loaded lse_casal g (p + 72)" { unfold_at h5 [lse_text_def]; assumption }
  use lse_aligned "p"; use lse_ro "W" "p" "len"; use lse_no_write "W" "p" "p + 92" "r 0"
  use lse_abi "r" "x" "v" "k" "y"
  have diff "~(UPDATE k 10 y 10 = UPDATE k 10 y 8)"
    { have ne "~(load 8 g (r 0) = x)" { unfold_at h3 [h2]; assumption }
      simp [UPDATE_def] }
  use lse_again "lse_local R (r 0)" "lse_local W (r 0)" "g" "p" "UPDATE k 10 y" "z" "c" "nf" "vf"
  exists "Mach (UPDATE k 10 y) z c (p + 76) g nf vf" "z1" "c1" "nf1" "vf1"
  split
  { use lse_swap "g" "p" "k" "z" "c" "nf" "vf" "r" "x" "v" "y"
    have val "(if y = x then store 8 g (r 0) v else g) = g" { rewrite [h3, cond_false] }
    unfold_at h29 [val]; assumption }
  split { assumption }
  unfold_at h1 [lse_ready_def]
  unfold [lse_ready_def, lse_retry_def]; conjs >> {
    assumption | { apply fine_store; apply fine_update >> assumption } |
    { unfold_at h30 [stack_def]; simp [stack_def, UPDATE_def] } |
    { apply lse_store_frame; assumption } | { simp [UPDATE_def] } }
qed
