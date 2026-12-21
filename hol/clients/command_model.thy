theorem review_open_footprint: !r h R W v d j b m.
  sysop 56 r h R W v d (j + 3) b m ==>
  r 1 + j < WORD /\ (!i. i <= j ==> R (r 1 + i)) /\ h (r 1 + j) = 0
proof
  intro
  obtain "?l. j + 3 = l + 3 /\ r 1 + l < WORD /\ (!i. i <= l ==> R (r 1 + i)) /\ h (r 1 + l) = 0"
    { apply sysop_open_access "r" "h" "R" "W" "v" "d" "j + 3" "b" "m"; assumption }
  have a "!i. i <= l ==> R (r 1 + i)" { assumption }
  have z "h (r 1 + l) = 0" { assumption }
  have eq "l = j" { arith }
  unfold_at z [eq]
  conjs { arith } { intro; apply a; arith } { assumption }
qed

theorem review_open_deny: !r h R W v d j b m i.
  i <= j /\ ~R (r 1 + i) ==> ~sysop 56 r h R W v d (j + 3) b m
proof
  intro
  have access "r 1 + j < WORD /\ (!k. k <= j ==> R (r 1 + k)) /\ h (r 1 + j) = 0"
    { apply review_open_footprint "r" "h" "R" "W" "v" "d" "j" "b" "m"; assumption }
  cases access
  have a "!k. k <= j ==> R (r 1 + k)" { assumption }
  have yes "R (r 1 + i)" { apply a; assumption }
  absurd
qed

theorem review_open_empty_nul: !r h R W v d b m.
  ~R (r 1 + 0) ==> ~sysop 56 r h R W v d (0 + 3) b m
proof
  intro
  have no "~sysop 56 r h R W v d (0 + 3) b m"
    { apply review_open_deny "r" "h" "R" "W" "v" "d" "0" "b" "m" "0" >> { assumption | arith } }
  absurd
qed

theorem review_open_nonempty_nul: !r h R W v d b m.
  R (r 1 + 0) /\ ~R (r 1 + 1) ==> ~sysop 56 r h R W v d (1 + 3) b m
proof
  intro
  have no "~sysop 56 r h R W v d (1 + 3) b m"
    { apply review_open_deny "r" "h" "R" "W" "v" "d" "1" "b" "m" "1" >> { assumption | arith } }
  absurd
qed

theorem review_open_missing_byte: !r h R W v d b m.
  ~R (r 1 + 0) /\ R (r 1 + 1) ==> ~sysop 56 r h R W v d (1 + 3) b m
proof
  intro
  have no "~sysop 56 r h R W v d (1 + 3) b m"
    { apply review_open_deny "r" "h" "R" "W" "v" "d" "1" "b" "m" "0" >> { assumption | arith } }
  absurd
qed

theorem review_open_word_nul: !r h R W v d b m.
  r 1 + 1 = WORD ==> ~sysop 56 r h R W v d (1 + 3) b m
proof
  intro
  have access "r 1 + 1 < WORD /\ (!k. k <= 1 ==> R (r 1 + k)) /\ h (r 1 + 1) = 0"
    { apply review_open_footprint "r" "h" "R" "W" "v" "d" "1" "b" "m"; assumption }
  cases access
  arith
qed

define review_open_regs (p:num) (i:num) =
  (if i = 1 then p else if i = 8 then 56 else if i = 0 then 18446744073709551516 else 0);

define review_open_path (p:num) (q:num) = (if q = p then 97 else 0);

theorem review_open_valid: !p. p + 1 < WORD ==>
  ?b. sysop 56 (review_open_regs p) (review_open_path p) (\q. p <= q /\ q <= p + 1) (\q. F)
    3 (16 * 3 + 2) (1 + 3) b (review_open_path p)
proof
  intro
  exists "\i. if i < 1 then review_open_path p (review_open_regs p 1 + i) else if i = 1 then review_open_regs p 2 else if i = 1 + 1 then review_open_regs p 3 else review_open_regs p 0"
  apply sysop_open_i "review_open_regs p" "review_open_path p" "\q. p <= q /\ q <= p + 1" "\q:num. F" "3" "1"
  { arith [WORD_def] }
  { simp [review_open_regs_def]; assumption }
  { intro; split >> { simp [review_open_regs_def]; arith } }
  { have ne "~(p + 1 = p)" { intro; arith }; simp [review_open_path_def, review_open_regs_def, ne] }
  { intro; have z "i = 0" { arith }; have byte "review_open_path p (review_open_regs p 1 + i) = 97" { simp [review_open_path_def, review_open_regs_def, z] }; arith }
qed

theorem review_open_last_byte:
  ?b. sysop 56 (review_open_regs 18446744073709551614) (review_open_path 18446744073709551614)
    (\q. 18446744073709551614 <= q /\ q <= 18446744073709551614 + 1) (\q. F)
    3 (16 * 3 + 2) (1 + 3) b (review_open_path 18446744073709551614)
proof apply review_open_valid; arith [WORD_def] qed

theorem review_empty_command: !R W r n h argc ptr len.
  stack R W r n /\ entry_args R W h (r 31) argc ptr len /\ WORD <= n + 16 ==> F
proof
  intro
  have st "stack R W r n" { assumption }
  have ea "entry_args R W h (r 31) argc ptr len" { assumption }
  unfold_at st [stack_def]
  unfold_at ea [entry_args_def]
  arith
qed

theorem review_empty_stream: !R W r n h a.
  stack R W r n /\ fine r h /\ WORD <= n + 16 /\ a + 1048576 < WORD /\
  (!i. i < 1048576 ==> R (a + i) /\ W (a + i) /\ ~(r 31 <= a + i + n /\ a + i < r 31)) ==> F
proof
  intro
  have st "stack R W r n" { assumption }
  have fs "fine r h" { assumption }
  unfold_at st [stack_def]
  unfold_at fs [fine_def]
  have sm "!y. (r:num -> num) y < WORD" { assumption }
  have sp "r 31 < WORD" { apply sm }
  have access "!i. i < 1048576 ==> R (a + i) /\ W (a + i) /\ ~(r 31 <= a + i + n /\ a + i < r 31)" { assumption }
  have outside "R (a + 16) /\ W (a + 16) /\ ~(r 31 <= a + 16 + n /\ a + 16 < r 31)"
    { apply access; arith }
  cases outside
  have inside "r 31 <= a + 16 + n /\ a + 16 < r 31" { split >> arith }
  absurd
qed

define review_allow (x:elog) = (x = Enil);

define review_return (n:num) (bytes:num -> num) x k y =
  (review_allow x /\ k = n /\ y = bytes);

theorem review_status: !n bytes t.
  stream_told review_allow (review_return n bytes) t ==> command_status (review_return n bytes) t
proof
  intro
  apply command_told_status "review_allow" "review_return n bytes" "t"
  { assumption }
  { intro; have eq "x = Enil" { have e "review_allow x" { assumption }; unfold_at e [review_allow_def]; assumption }; rewrite [eq]; apply sys_nil }
  { intro; have e "review_return n bytes x k y" { assumption }; unfold_at e [review_return_def]; assumption }
qed

theorem review_first_put: !n x t.
  puts t Quiet 0 x ==> puts (Put n x t) Quiet n x
proof
  intro
  have p "puts (Put n x t) Quiet (0 + n) x"
    { apply puts_put { assumption } { intro; simp } }
  have eq "0 + n = n" { arith }
  unfold_at p [eq]
  assumption
qed

theorem review_zero_branch: !p B r k pc.
  stream_after_write p B r k pc /\ r 23 < r 22 /\ r 0 = 0 ==>
  pc = p + 108 /\ k 8 = 93 /\ k 0 = 2
proof
  intro
  have branch "stream_after_write p B r k pc" { assumption }
  unfold_at branch [stream_after_write_def]; cases h4
  { contradiction; arith }
  { contradiction; arith }
  { conjs >> assumption }
qed

theorem review_origin: !n x t k y.
  review_return n x (elog_of t) k y ==> t = Quiet /\ k = n
proof
  intro; unfold_at h1 [review_return_def, review_allow_def]
  have eq "elog_of t = Enil" { assumption }
  split
  { have a "trace_of (elog_of t) = t" { apply trace_of_elog }
    unfold_at a [eq, trace_of_def]; simp }
  { assumption }
qed

theorem review_zero_success_denied: !(x:num -> num).
  ~command_status (review_return 1 x) (Exit 0 (Put 1 x (Put 0 x Quiet)))
proof
  intro; unfold_at h1 [command_status_def]
  have self "Exit 0 (Put 1 x (Put 0 x Quiet)) = Exit 0 (Put 1 x (Put 0 x Quiet))" { simp }
  use h1 "0" "Put 1 x (Put 0 x Quiet)"
  cases h2
  { arith }
  { have orig "t1 = Quiet /\ k = 1" { apply review_origin "1" "x" "t1" "k" "y"; assumption }
    cases orig
    have eq "t1 = Quiet" { assumption }
    have ok "positive_puts (Put 1 x (Put 0 x Quiet)) t1" { assumption }
    unfold_at ok [eq]
    have ne "~positive_puts (Put 1 x (Put 0 x Quiet)) Quiet" { simp [positive_puts_def] }
    absurd }
  { have ret "review_return 1 x (elog_of (Put 1 x (Put 0 x Quiet))) k y" { assumption }
    unfold_at ret [review_return_def]; arith }
qed

theorem review_encoded_short_denied: !t x.
  ~stream_short (review_return 1048577 x) t
proof
  intro; unfold_at h1 [stream_short_def]
  have ret "review_return 1048577 x (elog_of t1) k y" { assumption }
  unfold_at ret [review_return_def]; arith
qed

theorem review_not_quiet: !n x t. ~(Put n x t = Quiet)
proof intro1; intro1; intro1; simp qed

theorem review_encoded_exit_denied: !(x:num -> num).
  ~command_status (review_return 1048577 x) (Exit 2 (Put 1 x Quiet))
proof
  intro; unfold_at h1 [command_status_def]
  have self "Exit 2 (Put 1 x Quiet) = Exit 2 (Put 1 x Quiet)" { simp }
  use h1 "2" "Put 1 x Quiet"
  cases h2
  { have d "Put 1 x Quiet = Quiet \/ stream_short (review_return 1048577 x) (Put 1 x Quiet)" { assumption }
    cases d
    { have no "~(Put 1 x Quiet = Quiet)" { apply review_not_quiet }; absurd }
    { have no "~stream_short (review_return 1048577 x) (Put 1 x Quiet)" { apply review_encoded_short_denied }; absurd } }
  { arith }
  { have ret "review_return 1048577 x (elog_of (Put 1 x Quiet)) k y" { assumption }
    have orig "Put 1 x Quiet = Quiet /\ k = 1048577" { apply review_origin "1048577" "x" "Put 1 x Quiet" "k" "y"; assumption }
    cases orig
    have no "~(Put 1 x Quiet = Quiet)" { apply review_not_quiet }; absurd }
qed

theorem review_progress: !(x:num -> num).
  stream_told review_allow (review_return 1 x) (Exit 0 (Put 1 x Quiet)) /\
  stream_told review_allow (review_return 1 x) (Exit 2 (Put 0 x Quiet)) /\
  stream_told review_allow (review_return 2 x) (Exit 2 (Put 1 x Quiet))
proof
  intro
  have ret "review_return 1 x (elog_of Quiet) 1 x" { simp [review_return_def, review_allow_def, elog_of_def] }
  have one "puts (Put 1 x Quiet) Quiet 1 x" { apply review_first_put; apply puts_refl }
  have ok "positive_puts (Put 1 x Quiet) Quiet" { simp [positive_puts_def] }
  conjs
  { apply stream_done "review_allow" "review_return 1 x" "Put 1 x Quiet" "Quiet" "x" "1" >> { assumption | simp } }
  { unfold [stream_told_def]; right; left; exists "Put 0 x Quiet"; split { simp } { right; unfold [stream_short_def]; exists "Quiet" "0" "x" "1"
    conjs >> { assumption | arith | { apply review_first_put; apply puts_refl } | { apply flush_put; apply positive_puts_refl } } } }
  { unfold [stream_told_def]; right; left; exists "Put 1 x Quiet"; split { simp } { right
    apply stream_missing "review_return 2 x" "Put 1 x Quiet" "Quiet" "1" "x" "2"
    >> { assumption | arith | simp [review_return_def, review_allow_def, elog_of_def] } } }
qed

theorem review_not_exit: !x k t. ~(Put 1 x Quiet = Exit k t)
proof intro1; intro1; intro1; simp qed

theorem review_encoded_prefix_denied: !(x:num -> num).
  ~stream_told review_allow (review_return 1048577 x) (Put 1 x Quiet)
proof
  intro; unfold_at h1 [stream_told_def]; cases h1
  { have live "stream_live review_allow (review_return 1048577 x) (Put 1 x Quiet)" { assumption }
    unfold_at live [stream_live_def]; cases h2
    { have ret "review_allow (elog_of (Put 1 x Quiet))" { assumption }
      have ne "~review_allow (elog_of (Put 1 x Quiet))" { simp [review_allow_def, elog_of_def] }
      absurd }
    { have orig "t1 = Quiet /\ k = 1048577" { apply review_origin "1048577" "x" "t1" "k" "y"; assumption }
      cases orig
      have eq "t1 = Quiet" { assumption }
      have ways "Put 1 x Quiet = t1 \/ (k <= 1048576 /\ (positive_puts (Put 1 x Quiet) t1 \/ (j < k /\ flush_step (Put 1 x Quiet) t1 0)))" { assumption }
      cases ways
      { have same "Put 1 x Quiet = t1" { assumption }; unfold_at same [eq]
        have no "~(Put 1 x Quiet = Quiet)" { apply review_not_quiet }; absurd }
      { arith } } }
  { have no "~(Put 1 x Quiet = Exit 2 t1)" { apply review_not_exit }; absurd }
  { have no "~(Put 1 x Quiet = Exit 0 t2)" { apply review_not_exit }; absurd }
  { have no "~(Put 1 x Quiet = Exit (exit_code k) t1)" { apply review_not_exit }; absurd }
qed
