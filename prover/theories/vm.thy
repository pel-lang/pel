datatype vmhistory = VmStart | VmCall num num num num vmhistory;

datatype vmem = Mapping num num vmhistory;

define vm_size n = (n < WORD /\ ?k. n = 65536 * k);

define vm_range a n q = (a <= q /\ q < a + n);

define vm_access (U:num -> bool) a n q = (U q \/ vm_range a n q);

define vm_live (R:num -> bool) (W:num -> bool) a n =
  (vm_size n /\ a + n < WORD /\ (n = 0 ==> a = 0) /\ (?j. a = 4096 * j) /\
   (!q. vm_range a n q ==> ~R q /\ ~W q));

define vm_error v = (WORD <= v + 4095 /\ v < WORD);

define vm_fill a n b m (h:num -> num) q =
  if vm_range b m q then (if q < b + n then h (a + DIFF q b) else 0) else h q;

define vm_want (r:num -> num) = if r 8 = 215 then 0 else if r 8 = 222 then r 1 else r 2;

define vm_request (r:num -> num) a n m =
  (r 0 = a /\ vm_want r = m /\
   ((r 8 = 222 /\ n = 0 /\ 0 < m /\ r 1 = m /\ r 2 = 3 /\ r 3 = 34 /\ r 4 = 18446744073709551615 /\ r 5 = 0) \/
    (r 8 = 216 /\ 0 < n /\ n < m /\ r 1 = n /\ r 2 = m /\ r 3 = 1) \/
    (r 8 = 215 /\ 0 < n /\ m = 0 /\ r 1 = n)));

define vm_reply R W a n m b =
  (vm_live R W b m /\ b + 4095 < WORD /\ (b = a \/ b + m <= a \/ a + n <= b));

define vm_kernel R W a n t m (h:num -> num) v (g:num -> num) d =
  ((vm_error v /\ g = h /\ d = Mapping a n (VmCall a n m v t)) \/
   (vm_reply R W a n m v /\ g = vm_fill a n v m h /\ d = Mapping v m (VmCall a n m v t)));

primrec vm_step:
  (!a n t R W s u d. vm_step (Mapping a n t) R W s u d <=>
    (~svc (memory s) (mpc s) /\ u = dstep s (vm_access R a n) (vm_access W a n) /\ d = Mapping a n t) \/
    (svc (memory s) (mpc s) /\ vm_live R W a n /\ vm_size (vm_want (regs s)) /\ vm_request (regs s) a n (vm_want (regs s)) /\
     (?v g z c nf vf. vm_kernel R W a n t (vm_want (regs s)) (memory s) v g d /\
      u = Mach (UPDATE (regs s) 0 v) z c (mpc s + 4) g nf vf)));

define vm_next R W s d u e = vm_step d R W s u e;

define vm_ends R W s d (P:mach -> vmem -> bool) =
  !(X:mach -> vmem -> bool). (!v t. P v t ==> X v t) /\
   (!v t. canstep (vm_next R W) v t /\ (!u e. vm_next R W v t u e ==> X u e) ==> X v t) ==> X s d;

theorem vm_zero: vm_size 0
proof
  unfold [vm_size_def]; split { arith [WORD_def] } { exists "0"; simp }
qed

theorem vm_empty: !R W. vm_live R W 0 0
proof
  intro; unfold [vm_live_def]
  conjs >> { apply vm_zero | arith [WORD_def] | { exists "0"; simp } | { unfold [vm_range_def]; intro; arith } }
qed

theorem vm_done: !R W s d (P:mach -> vmem -> bool). P s d ==> vm_ends R W s d P
proof intro; unfold [vm_ends_def]; intro; apply h2; assumption qed

theorem vm_prefix: !a n b m h i. i < n /\ i < m ==> vm_fill a n b m h (b + i) = h (a + i)
proof
  intro
  have yes "vm_range b m (b + i)" { unfold [vm_range_def]; arith }
  have old "b + i < b + n" { arith }
  simp [vm_fill_def, yes, old, diff_cancel]
qed

theorem vm_tail: !a n b m h i. n <= i /\ i < m ==> vm_fill a n b m h (b + i) = 0
proof
  intro
  have yes "vm_range b m (b + i)" { unfold [vm_range_def]; arith }
  have new "~(b + i < b + n)" { arith }
  simp [vm_fill_def, yes, new]
qed

theorem vm_frame: !a n b m h q. ~vm_range b m q ==> vm_fill a n b m h q = h q
proof intro; simp [vm_fill_def, h1] qed

theorem vm_fill_bytes: !a n b m h. (!q. h q < 256) ==> !q. vm_fill a n b m h q < 256
proof
  intro; unfold [vm_fill_def]; cases "vm_range b m q"
  { simp [h2]; cases "q < b + n" { simp [h3]; apply h1 } { simp [h3] } }
  { simp [h2]; apply h1 }
qed

theorem vm_ambient: !R W a n b m h. vm_live R W b m ==> !q. R q \/ W q ==> vm_fill a n b m h q = h q
proof
  intro; apply vm_frame
  have live "vm_live R W b m" { assumption }; unfold_at live [vm_live_def]
  have no "!q. vm_range b m q ==> ~R q /\ ~W q" { assumption }
  intro; have lose "~R q /\ ~W q" { apply no; assumption }; auto
qed

theorem vm_lose: !R W a n b m q. vm_live R W a n /\ vm_reply R W a n m b /\
  vm_range a n q /\ (~(a = b) \/ m = 0) ==> ~vm_access R b m q /\ ~vm_access W b m q
proof
  intro
  have live "vm_live R W a n" { assumption }; unfold_at live [vm_live_def]
  have no "!q. vm_range a n q ==> ~R q /\ ~W q" { assumption }
  have lost "~R q /\ ~W q" { apply no; assumption }
  have out "~vm_range b m q"
    { have yes "vm_reply R W a n m b" { assumption }
      unfold_at yes [vm_reply_def]
      have old "vm_range a n q" { assumption }; unfold_at old [vm_range_def]
      have sep "b = a \/ b + m <= a \/ a + n <= b" { assumption }
      unfold [vm_range_def]; cases h4 >> { arith | { cases sep >> arith } } }
  unfold [vm_access_def]; auto
qed

theorem vm_go: !R W s d P. canstep (vm_next R W) s d /\
  (!u e. vm_next R W s d u e ==> vm_ends R W u e P) ==> vm_ends R W s d P
proof
  intro; unfold [vm_ends_def]; intro
  apply h4
  { assumption }
  { intro
    have rest "vm_ends R W u e P" { apply h2; assumption }
    unfold_at rest [vm_ends_def]; apply h6 "X" >> assumption }
qed

theorem vm_then: !R W s d P Q. vm_ends R W s d P ==>
  (!u e. P u e ==> vm_ends R W u e Q) ==> vm_ends R W s d Q
proof
  intro; unfold_at h1 [vm_ends_def]; unfold [vm_ends_def]; intro
  apply h1 "X"
  { intro
    have rest "vm_ends R W v t Q" { apply h2; assumption }
    unfold_at rest [vm_ends_def]; apply h6 "X" >> assumption }
  { assumption }
qed

theorem vm_instruction: !R W a n t P s.
  vm_ends R W (dstep s (vm_access R a n) (vm_access W a n)) (Mapping a n t) P ==>
  vm_ends R W s (Mapping a n t) P
proof
  intro; cases "svc (memory s) (mpc s)"
  { use mach_cases "s"
    have v "svc (memory s) (mpc s)" { assumption }; unfold_at v [h3, memory_def, mpc_def]
    have eq "dstep s (vm_access R a n) (vm_access W a n) = s"
      { rewrite [h3]; apply svc_stuck; assumption }
    unfold_at h1 [eq]; assumption }
  { apply vm_go
    { unfold [canstep_def, vm_next_def, vm_step_def]
      exists "dstep s (vm_access R a n) (vm_access W a n)" "Mapping a n t"; left; simp [h2] }
    { intro; simp_at h3 [vm_next_def, vm_step_def, h2]; rewrite [h3, h4]; assumption } }
qed

theorem vm_continue: !R W a n t P u v. runs (vm_access R a n) (vm_access W a n) u v ==>
  vm_ends R W v (Mapping a n t) P ==> vm_ends R W u (Mapping a n t) P
proof
  intro
  have all "!R1 W1 u v. runs R1 W1 u v ==> R1 = vm_access R a n /\ W1 = vm_access W a n ==> vm_ends R W v (Mapping a n t) P ==> vm_ends R W u (Mapping a n t) P"
    { apply runs_induct
      { intro; assumption }
      { intro; apply vm_instruction
        have a1 "R' = vm_access R a n" { assumption }
        have a2 "W' = vm_access W a n" { assumption }
        unfold_at h3 [a1, a2]; apply h3 >> { assumption | simp } } }
  apply all "vm_access R a n" "vm_access W a n" "u" "v" >> { assumption | simp }
qed

theorem vm_trap: !R W a n t m r z c p h nf vf P. svc h p /\ vm_live R W a n /\ vm_size m /\ vm_request r a n m /\
  (!v g d z1 c1 nf1 vf1. vm_kernel R W a n t m h v g d ==>
   vm_ends R W (Mach (UPDATE r 0 v) z1 c1 (p + 4) g nf1 vf1) d P) ==>
  vm_ends R W (Mach r z c p h nf vf) (Mapping a n t) P
proof
  intro
  have req "vm_request r a n m" { assumption }; unfold_at req [vm_request_def]
  have want "vm_want r = m" { assumption }
  apply vm_go
  { unfold [canstep_def]
    exists "Mach (UPDATE r 0 18446744073709551615) z c (p + 4) h nf vf" "Mapping a n (VmCall a n m 18446744073709551615 t)"
    unfold [vm_next_def, vm_step_def, memory_def, mpc_def, regs_def, want]; right
    conjs >> { assumption | { exists "18446744073709551615" "h" "z" "c" "nf" "vf"
      split { unfold [vm_kernel_def]; left; simp [vm_error_def, WORD_def] } { simp } } } }
  { intro
    have nx "vm_next R W (Mach r z c p h nf vf) (Mapping a n t) u e" { assumption }
    simp_at nx [vm_next_def, vm_step_def, memory_def, mpc_def, regs_def, want, h1]
    rewrite [h11]; apply h5; assumption }
qed
