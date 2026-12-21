define pel_poll_once_code = Cons (Movz 3 0) (Cons (Movz 4 8) (Cons (Movz 8 73) (Cons Undefined (Cons Ret Nil))));

theorem pp_pair_load: !n h p. load (n + 2) h p =
  h p + 256 * h (p + 1) + 65536 * load n h (p + 2)
proof
  intro; have e "n + 2 = SUC (SUC n)" { arith }
  have a "p + 1 + 1 = p + 2" { arith }
  rewrite [e, load_def, a]; arith
qed

theorem poll_unpack: !h p. (!x. h x < 256) ==>
  load 8 h p = load 6 h p + 281474976710656 * load 2 h (p + 6) /\
  load 6 h p < 281474976710656 /\ MOD (load 8 h p) 281474976710656 = load 6 h p
proof
  intro
  have room6 "room 6 = 281474976710656"
    { have step "!n m. n = SUC m ==> room n = 256 * room m" { intro; rewrite [h2, room_def] }
      have a "room 8 = WORD" { apply room_word }
      have b "room 8 = 256 * room 7" { apply step; arith }
      have c "room 7 = 256 * room 6" { apply step; arith }
      arith [WORD_def] }
  have lo "load 6 h p < 281474976710656" { use load_less "6" "h" "p"; arith }
  have eq "load 8 h p = load 6 h p + 281474976710656 * load 2 h (p + 6)"
    { use pp_pair_load "6" "h" "p"
      use pp_pair_load "4" "h" "p"
      use pp_pair_load "4" "h" "p + 2"
      use pp_pair_load "2" "h" "p + 2"
      use pp_pair_load "2" "h" "p + 4"
      use pp_pair_load "0" "h" "p + 4"
      simp_all [load_def, add_assoc]; arith }
  conjs { assumption } { assumption }
  { apply arith_mod "load 8 h p" "281474976710656" "load 2 h (p + 6)" "load 6 h p" >> arith }
qed

theorem poll_count_at: !n h p i. i < n ==>
  (pp_count n h p = 0 ==> pp_mask h p i = 0) /\
  (pp_count n h p = n ==> ~(pp_mask h p i = 0))
proof
  apply num_induct
  { intro; split >> { intro; arith } }
  { intro; rewrite [pp_count_def]
    have le "pp_count n h p <= n" { apply pp_count_bound }
    cases "i = n"
    { have eq "i = n" { assumption }
      rewrite [eq]; cases "pp_mask h p n = 0" >> { simp; arith } }
    { have lt "i < n" { arith }
      use h1 "h" "p" "i"
      cases "pp_mask h p n = 0" >> { simp; auto } } }
qed

theorem poll_outcome: !p n q h m v.
  n <= 2147483647 /\ pp_return p n q h m v ==>
  (v <= n \/ 18446744073709547521 <= v) /\
  (v <= n ==> v = pp_count n m p /\ load 8 m (q + 8) < 1000000000 /\
   (load 8 m q < load 8 h q \/ (load 8 m q = load 8 h q /\ load 8 m (q + 8) <= load 8 h (q + 8))))
proof
  intro
  have le "pp_count n m p <= n" { apply pp_count_bound }
  unfold_at h2 [pp_return_def]
  have ret "pp_success p n q h m v \/ (WORD <= v + 4095 /\ v < WORD)" { assumption }
  cases ret
  { have ok "pp_success p n q h m v" { assumption }
    unfold_at ok [pp_success_def, pp_timeout_def]
    split { left; arith } { intro; conjs >> assumption } }
  { split { right; arith [WORD_def] } { intro; contradiction; arith [WORD_def] } }
qed

theorem poll_row_after: !p n q h m v i.
  n <= 2147483647 /\ pp_disjoint p n q /\ pp_return p n q h m v /\
  (!x. h x < 256) /\ (!x. m x < 256) /\ i < n ==>
  MOD (load 8 m (p + 8 * i)) 281474976710656 = MOD (load 8 h (p + 8 * i)) 281474976710656 /\
  (v = 0 ==> load 8 m (p + 8 * i) < 281474976710656) /\
  (v = n ==> 281474976710656 <= load 8 m (p + 8 * i))
proof
  intro
  use poll_unpack "h" "p + 8 * i"
  use poll_unpack "m" "p + 8 * i"
  have ret "pp_return p n q h m v" { assumption }; unfold_at ret [pp_return_def]
  have low "load 6 m (p + 8 * i) = load 6 h (p + 8 * i)"
    { apply load_same; intro; apply pp_fixed "p" "n" "q" "h" "m" "i" >> { assumption | arith } }
  have count "v <= n ==> v = pp_count n m p"
    { intro; have bound "v + 4095 < WORD" { arith [WORD_def] }
      use pp_exact_count "p" "n" "q" "h" "m" "v"; assumption }
  have at "(pp_count n m p = 0 ==> pp_mask m p i = 0) /\ (pp_count n m p = n ==> ~(pp_mask m p i = 0))"
    { apply poll_count_at; assumption }
  unfold_at at [pp_mask_def]
  conjs
  { arith }
  { intro; have c "v = pp_count n m p" { apply count; arith }
    have z "load 2 m (p + 8 * i + 6) = 0" { auto }
    arith }
  { intro; have c "v = pp_count n m p" { apply count; arith }
    have z "~(load 2 m (p + 8 * i + 6) = 0)" { auto }
    arith }
qed

define poll_words (h:num -> num) a n = sq_of n (\i. load 8 h (a + 8 * i));

theorem poll_length: !h a n. sq_len (poll_words h a n) = n
proof intro; rewrite [poll_words_def, sq_len_of] qed

theorem poll_word_at: !h a n i. i < n ==> sq_at (poll_words h a n) i = load 8 h (a + 8 * i)
proof intro; simp [poll_words_def, sq_at_of_if, h1] qed

theorem poll_input: !U h a n s. sq_len s = n /\ readq U h a n (sq_at s) ==> poll_words h a n = s
proof intro; unfold_at h2 [readq_def]; unfold [poll_words_def]; apply sq_of_eq >> assumption qed

define poll_event (r:num -> num) h m v = Ev 9 (6 + 2 * r 1) (pp_record r h m v) Enil;

theorem poll_event_at: !r h m v i. i < 6 + 2 * r 1 ==>
  sq_at (sview (poll_event r h m v) 9) i = pp_record r h m v i
proof
  intro; unfold [sview_def, poll_event_def]
  use kseq_one "9" "6 + 2 * r 1" "pp_record r h m v"
  have one "!i. i < 6 + 2 * r 1 ==> sq_at (kseq 9 (Ev 9 (6 + 2 * r 1) (pp_record r h m v) Enil)) i = pp_record r h m v i" { assumption }
  apply one; assumption
qed

theorem poll_payload: !r h m v.
  (!i. i < r 1 ==> sq_at (sview (poll_event r h m v) 9) (6 + i) = load 8 h (r 0 + 8 * i)) /\
  (!i. i < r 1 ==> sq_at (sview (poll_event r h m v) 9) (6 + r 1 + i) = load 8 m (r 0 + 8 * i))
proof
  intro; split
  { intro
    have at "sq_at (sview (poll_event r h m v) 9) (6 + i) = pp_record r h m v (6 + i)" { apply poll_event_at; arith }
    rewrite [at, pp_record_def, diff_cancel]; ifs; simp }
  { intro
    have at "sq_at (sview (poll_event r h m v) 9) (6 + r 1 + i) = pp_record r h m v (6 + r 1 + i)" { apply poll_event_at; arith }
    rewrite [at, pp_record_def, diff_cancel]; ifs; simp }
qed

theorem poll_post: !r h m v t e.
  r 1 <= 2147483647 /\ pp_disjoint (r 0) (r 1) (r 2) /\ pp_return (r 0) (r 1) (r 2) h m v /\
  (!x. h x < 256) /\ (!x. m x < 256) /\ e = poll_event r h m v ==>
  pel_poll_once_ensures (poll_words h (r 0) (r 1)) (poll_words h (r 2) 2)
    (poll_words m (r 0) (r 1)) (poll_words m (r 2) 2) v
    (gread e) (ecount e) (gwrote e) (wcount e) (sview e) (scount e) (zview e) (zcount e) t e
proof
  intro
  use poll_outcome "r 0" "r 1" "r 2" "h" "m" "v"
  have row "!i. i < r 1 ==> MOD (sq_at (poll_words m (r 0) (r 1)) i) 281474976710656 = MOD (sq_at (poll_words h (r 0) (r 1)) i) 281474976710656 /\ (v = 0 ==> sq_at (poll_words m (r 0) (r 1)) i < 281474976710656) /\ (v = r 1 ==> 281474976710656 <= sq_at (poll_words m (r 0) (r 1)) i)"
    { intro; have lt "i < r 1" { assumption }
      have nh "sq_at (poll_words h (r 0) (r 1)) i = load 8 h (r 0 + 8 * i)" { apply poll_word_at; assumption }
      have nm "sq_at (poll_words m (r 0) (r 1)) i = load 8 m (r 0 + 8 * i)" { apply poll_word_at; assumption }
      rewrite [nh, nm]; apply poll_row_after "r 0" "r 1" "r 2" "h" "m" "v" "i" >> assumption }
  have ts "!a. sq_at (poll_words a (r 2) 2) 0 = load 8 a (r 2)" { intro; simp [poll_words_def, sq_at_of_if] }
  have ns "!a. sq_at (poll_words a (r 2) 2) 1 = load 8 a (r 2 + 8)" { intro; simp [poll_words_def, sq_at_of_if] }
  have nine "16 * 0 + 9 = 9" { arith }
  unfold [pel_poll_once_ensures_def, poll_length, nine, ts, ns]
  conjs
  { assumption }
  { intro; use row "v_i"; assumption }
  { intro; use row "v_i"; auto }
  { intro; use row "v_i"; auto }
  { intro; auto }
  { intro; auto }
  { simp [scount_def, h6, poll_event_def, kcount_eq] }
  { simp [sview_def, h6, poll_event_def, kseq_len, klen_eq] }
  { have slot "sq_at (sview (poll_event r h m v) 9) 0 = pp_record r h m v 0" { apply poll_event_at; arith }
    rewrite [h6, slot]; simp [pp_record_def] }
  { have slot "sq_at (sview (poll_event r h m v) 9) 1 = pp_record r h m v 1" { apply poll_event_at; arith }
    rewrite [h6, slot]; simp [pp_record_def] }
  { have slot "sq_at (sview (poll_event r h m v) 9) 2 = pp_record r h m v 2" { apply poll_event_at; arith }
    rewrite [h6, slot]; simp [pp_record_def] }
  { have slot "sq_at (sview (poll_event r h m v) 9) 3 = pp_record r h m v 3" { apply poll_event_at; arith }
    rewrite [h6, slot]; simp [pp_record_def] }
  { have slot "sq_at (sview (poll_event r h m v) 9) 4 = pp_record r h m v 4" { apply poll_event_at; arith }
    rewrite [h6, slot]; simp [pp_record_def] }
  { have slot "sq_at (sview (poll_event r h m v) 9) 5 = pp_record r h m v 5" { apply poll_event_at; arith }
    rewrite [h6, slot]; simp [pp_record_def] }
  { intro; have read "sq_at (poll_words h (r 0) (r 1)) v_i = load 8 h (r 0 + 8 * v_i)" { apply poll_word_at; assumption }
    rewrite [h6, read]; use poll_payload "r" "h" "m" "v"; auto }
  { intro; have read "sq_at (poll_words m (r 0) (r 1)) v_i = load 8 m (r 0 + 8 * v_i)" { apply poll_word_at; assumption }
    rewrite [h6, read]; use poll_payload "r" "h" "m" "v"; auto }
  { simp [ecount_k, h6, poll_event_def, kcount_eq] }
  { simp [wcount_k, h6, poll_event_def, kcount_eq] }
  { simp [gread_len, elen_k, h6, poll_event_def, klen_eq] }
  { simp [gwrote_len, wlen_k, h6, poll_event_def, klen_eq] }
  { intro; simp [h6, poll_event_def, scount_def, kcount_eq]; ifs; arith }
qed

theorem poll_apart: !a b n m.
  0 < n /\ 0 < m /\ (!i j. i < n ==> j < m ==> ~(a + i = b + j)) ==>
  a + n <= b \/ b + m <= a
proof
  intro; cases "a <= b"
  { left; cases "a + n <= b" { assumption }
    { have away "~(a + DIFF b a = b + 0)" { apply h3 >> { arith | { diffs; arith } } }
      have touch "a + DIFF b a = b + 0" { diffs; arith }; absurd } }
  { right; cases "b + m <= a" { assumption }
    { have away "~(a + 0 = b + DIFF a b)" { apply h3 >> { arith | { diffs; arith } } }
      have touch "a + 0 = b + DIFF a b" { diffs; arith }; absurd } }
qed

define poll_regs (r:num -> num) = UPDATE (UPDATE (UPDATE r 3 0) 4 8) 8 73;
theorem poll_registers: !r.
  poll_regs r 0 = r 0 /\ poll_regs r 1 = r 1 /\ poll_regs r 2 = r 2 /\
  poll_regs r 3 = 0 /\ poll_regs r 4 = 8 /\ poll_regs r 8 = 73 /\
  poll_regs r 30 = r 30
proof intro; simp [poll_regs_def, UPDATE_def] qed

theorem poll_spec: !r h t Q U V R W.
  pel_poll_once_spec U V r h t Q /\ (!x. U x ==> R x) /\ (!x. V x ==> W x) ==>
  pp_args (poll_regs r) h R W /\ r 3 = 2 /\
  (!v m. pp_return (r 0) (r 1) (r 2) h m v /\ (!x. h x < 256) /\ (!x. m x < 256) ==>
     Q v m (eapp (poll_event r h m v) t))
proof
  intro
  unfold_at h1 [pel_poll_once_spec_def, pel_poll_once_call_def, contract_sys_def]
  have rq "pel_poll_once_requires s_rows s_timeout" { assumption }
  unfold_at rq [pel_poll_once_requires_def]
  have rn "sq_len s_rows = r 1" { assumption }
  have tn "sq_len s_timeout = r 3" { assumption }
  have two "r 3 = 2" { arith }
  have rows "readq U h (r 0) (r 1) (sq_at s_rows)" { assumption }
  have time "readq U h (r 2) (r 3) (sq_at s_timeout)" { assumption }
  have old "poll_words h (r 0) (r 1) = s_rows" { apply poll_input "U" >> assumption }
  have ts "poll_words h (r 2) 2 = s_timeout" { apply poll_input "U" { arith } { unfold_at time [two]; assumption } }
  have apart "pp_disjoint (r 0) (r 1) (r 2)"
    { unfold [pp_disjoint_def]; apply poll_apart { arith } { arith }
      { intro; have dis "!i j. i < 8 * r 1 ==> j < 8 * r 3 ==> ~(r 0 + i = r 2 + j)" { assumption }
        apply dis "i" "j" >> arith } }
  have cap "r 1 <= 2147483647" { arith }
  have ok "pp_timeout h (r 2)"
    { have ts0 "sq_at s_timeout 0 = load 8 h (r 2)" { have e "s_timeout = poll_words h (r 2) 2" { rewrite [ts] }; simp [e, poll_words_def, sq_at_of_if] }
      have ts1 "sq_at s_timeout 1 = load 8 h (r 2 + 8)" { have e "s_timeout = poll_words h (r 2) 2" { rewrite [ts] }; simp [e, poll_words_def, sq_at_of_if] }
      unfold [pp_timeout_def]; split >> arith }
  unfold_at rows [readq_def]; unfold_at time [readq_def]
  have vr "!x. r 0 <= x /\ x < r 0 + 8 * r 1 ==> V x" { assumption }
  have vt "!x. r 2 <= x /\ x < r 2 + 8 * r 3 ==> V x" { assumption }
  have ur "!x. r 0 <= x /\ x < r 0 + 8 * r 1 ==> U x" { assumption }
  have ut "!x. r 2 <= x /\ x < r 2 + 8 * r 3 ==> U x" { assumption }
  conjs
  { rewrite [pp_args_def, poll_registers]
    conjs >> { simp | assumption | arith
      | { intro; apply h2; apply ur >> arith }
      | { intro; apply h2; apply ut >> arith }
      | { intro; apply h3; have wr "pp_mutable (r 0) (r 1) (r 2) x" { assumption }; unfold_at wr [pp_mutable_def]
          have range "(?k. k < r 1 /\ r 0 + 8 * k + 6 <= x /\ x < r 0 + 8 * k + 8) \/ (r 2 <= x /\ x < r 2 + 16)" { assumption }
          cases range { apply vr >> arith } { apply vt >> arith } } } }
  { assumption }
  { intro
    have qq "!e w v. sys_only e /\ pel_poll_once_ensures s_rows s_timeout (w 0) (w 1) v (gread e) (ecount e) (gwrote e) (wcount e) (sview e) (scount e) (zview e) (zcount e) t e ==> (!h1. sq_len (w 0) = r 1 /\ (!i. i < r 1 ==> load 8 h1 (r 0 + 8 * i) = sq_at (w 0) i) /\ sq_len (w 1) = r 3 /\ (!i. i < r 3 ==> load 8 h1 (r 2 + 8 * i) = sq_at (w 1) i) ==> (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp e t))" { assumption }
    apply qq "poll_event r h m v" "\i. if i = 0 then poll_words m (r 0) (r 1) else poll_words m (r 2) 2" "v"
    { simp [poll_event_def, sys_only_def] }
    { have post "pel_poll_once_ensures (poll_words h (r 0) (r 1)) (poll_words h (r 2) 2) (poll_words m (r 0) (r 1)) (poll_words m (r 2) 2) v (gread (poll_event r h m v)) (ecount (poll_event r h m v)) (gwrote (poll_event r h m v)) (wcount (poll_event r h m v)) (sview (poll_event r h m v)) (scount (poll_event r h m v)) (zview (poll_event r h m v)) (zcount (poll_event r h m v)) t (poll_event r h m v)" { apply poll_post >> { assumption | simp } }
      unfold_at post [old, ts]; simp; assumption }
    { simp [poll_length, two] | assumption }
    { intro; simp; use poll_word_at "m" "r 0" "r 1" "i"; arith }
    { simp [poll_length, two] | assumption }
    { intro; simp; have lt "i < 2" { arith }; use poll_word_at "m" "r 2" "2" "i"; arith } }
qed

theorem poll_at: !h q. placed pel_poll_once_code h q ==>
  fetch h q = Movz 3 0 /\ ~svc h q /\
  fetch h (q + 4) = Movz 4 8 /\ ~svc h (q + 4) /\
  fetch h (q + 8) = Movz 8 73 /\ ~svc h (q + 8) /\
  svc h (q + 12) /\ fetch h (q + 16) = Ret /\ ~svc h (q + 16)
proof
  intro; simp_at h1 [pel_poll_once_code_def, placed_def, add_assoc]; conjs >> assumption
qed

theorem poll_leave: !R W r z c q h m G Q nf vf v e.
  fetch m (q + 16) = Ret /\ ~svc m (q + 16) /\ G (elog_of e) /\
  (Q:num -> (num -> num) -> elog -> bool) v m (elog_of e) /\ (!x. ~pel_poll_once_writes r x ==> m x = h x) ==>
  ends (tlog R W) G 1
    (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~pel_poll_once_writes r p ==> memory u p = h p))
    (Mach (UPDATE (poll_regs r) 0 v) z c (q + 12 + 4) m nf vf) (elog_of e)
proof
  intro
  have add "q + 12 + 4 = q + 16" { arith }
  have ret "fetch m (q + 16) = Ret" { assumption }
  have link "UPDATE (poll_regs r) 0 v 30 = r 30" { simp [UPDATE_def, poll_registers] }
  have result "UPDATE (poll_regs r) 0 v 0 = v" { simp [UPDATE_def] }
  have taken "go (fetch m (q + 16)) R W (UPDATE (poll_regs r) 0 v) z c (q + 16) m nf vf = Mach (UPDATE (poll_regs r) 0 v) z c (r 30) m nf vf" { rewrite [ret, go_def, link] }
  rewrite [add]
  apply ends_le "0 + 1" { arith }
  apply tstep { assumption } { assumption }
  rewrite [taken]
  apply ends_rule1; simp [mpc_def, regs_def, memory_def, result]
  conjs >> { assumption | { unfold [abi_def]; intro1; intro
    have large "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
    have a "~(y = 0)" { arith }; have b "~(y = 3)" { arith }
    have d "~(y = 4)" { arith }; have f "~(y = 8)" { arith }
    simp [poll_regs_def, UPDATE_def, a, b, d, f] } }
qed

theorem poll_frame: !r h m v.
  r 3 = 2 /\ pp_return (r 0) (r 1) (r 2) h m v ==>
  !x. ~pel_poll_once_writes r x ==> m x = h x
proof
  intro; unfold_at h2 [pp_return_def, pp_frame_def]
  have kept "!x. ~pp_mutable (r 0) (r 1) (r 2) x ==> m x = h x" { assumption }
  apply kept
  intro; have wr "pp_mutable (r 0) (r 1) (r 2) x" { assumption }; unfold_at wr [pp_mutable_def]
  have range "(?k. k < r 1 /\ r 0 + 8 * k + 6 <= x /\ x < r 0 + 8 * k + 8) \/ (r 2 <= x /\ x < r 2 + 16)" { assumption }
  have clash "pel_poll_once_writes r x"
    { unfold [pel_poll_once_writes_def]
      cases range { left; split >> arith } { right; split >> arith } }
  absurd
qed

theorem poll_run: !R W r z c q h t0 lo hi U V Q nf vf.
  placed pel_poll_once_code h q /\ lo <= q /\ q + 20 <= hi /\ hi < WORD /\ untouched W lo hi /\ fine r h /\
  pel_poll_once_spec U V r h (elog_of t0) Q /\ (!x. U x ==> R x) /\ (!x. V x ==> W x) ==>
  ends (tlog R W) (pel_poll_once_allowed r h (elog_of t0)) (1 + 1 + 1 + 1 + 1)
    (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_poll_once_writes r p ==> memory u p = h p))
    (Mach r z c q h nf vf) (elog_of t0)
proof
  intro
  use poll_at "h" "q"
  use poll_spec "r" "h" "elog_of t0" "Q" "U" "V" "R" "W"
  have k8 "poll_regs r 8 = 73" { rewrite [poll_registers] }
  have args "pp_args (poll_regs r) h R W" { assumption }
  have res "!v m. pp_return (r 0) (r 1) (r 2) h m v /\ (!x. h x < 256) /\ (!x. m x < 256) ==> (Q:num -> (num -> num) -> elog -> bool) v m (eapp (poll_event r h m v) (elog_of t0))" { assumption }
  have f0 "fetch h q = Movz 3 0" { assumption }
  have f4 "fetch h (q + 4) = Movz 4 8" { assumption }
  have f8 "fetch h (q + 8) = Movz 8 73" { assumption }
  have g0 "pel_poll_once_allowed r h (elog_of t0) (elog_of t0)"
    { unfold [pel_poll_once_allowed_def, pel_poll_once_may_def]; apply sys_any_refl }
  have a4 "WADD q 4 = q + 4" { apply wadd_small; arith }
  have a8 "WADD (q + 4) 4 = q + 8" { have e "WADD (q + 4) 4 = q + 4 + 4" { apply wadd_small; arith }; arith }
  have a12 "WADD (q + 8) 4 = q + 12" { have e "WADD (q + 8) 4 = q + 8 + 4" { apply wadd_small; arith }; arith }
  have issued "UPDATE (UPDATE (UPDATE r 3 0) 4 8) 8 73 = poll_regs r" { rewrite [poll_regs_def] }
  have fine0 "fine r h" { assumption }; unfold_at fine0 [fine_def]
  have byte "!x. h x < 256" { assumption }
  apply tstep { assumption } { assumption }; rewrite [f0, go_def, a4]
  apply ends_le "3 + 1" { arith }
  apply tstep { assumption } { assumption }; rewrite [f4, go_def, a8]
  apply ends_le "2 + 1" { arith }
  apply tstep { assumption } { assumption }; rewrite [f8, go_def, a12, issued]
  apply ends_le "1 + 1" { arith }
  apply tsys_wait { assumption } { assumption } { assumption } { assumption } { assumption }
  intro
  have ret "pp_return (poll_regs r 0) (poll_regs r 1) (poll_regs r 2) h m v" { assumption }
  use pp_keeps "poll_regs r" "h" "m" "v" "R" "W"
  have keep "!x. ~W x ==> m x = h x" { assumption }
  have bytes "!x. m x < 256"
    { have ok "(!x. h x < 256) ==> (!x. m x < 256)" { assumption }
      apply ok; assumption }
  unfold_at ret [poll_registers]
  have after "placed pel_poll_once_code m q"
    { apply placed_same "pel_poll_once_code" "h" "m" "lo" "hi" "q"
      { assumption }
      { intro; apply keep; have unt "untouched W lo hi" { assumption }; unfold_at unt [untouched_def]; auto }
      { assumption }
      { rewrite [pel_poll_once_sized, pel_poll_once_size_def]; arith } }
  use poll_at "m" "q"
  have rec "pp_record (poll_regs r) h m v = pp_record r h m v" { ext; simp [pp_record_def, poll_registers] }
  have log "elog_of (Sys 6 (6 + 2 * poll_regs r 1) (pp_record (poll_regs r) h m v) t0) = eapp (poll_event r h m v) (elog_of t0)"
    { simp [rec, poll_registers, poll_event_def, elog_of_def, eapp_def] }
  apply poll_leave
  { assumption }
  { assumption }
  { rewrite [log, poll_event_def, eapp_def]; unfold [pel_poll_once_allowed_def, pel_poll_once_may_def]; apply sys_put; arith }
  { rewrite [log]; apply res >> assumption }
  { use poll_frame "r" "h" "m" "v"; assumption }
qed

theorem pel_poll_once_contract: !m0 lo hi q n. placed pel_poll_once_code m0 q /\ lo <= q /\ q + pel_poll_once_size <= hi /\ hi < WORD ==>
  meets2_any tlog (sys_conv lo hi m0) n pel_poll_once_writes pel_poll_once_allowed pel_poll_once_spec q
proof
  intro
  have sz "q + 20 <= hi" { have a "q + pel_poll_once_size <= hi" { assumption }; unfold_at a [pel_poll_once_size_def]; assumption }
  unfold [meets2_any_def, sys_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have mm "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have b "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at b [se, memory_def]; assumption }
  have fn "fine x0 x4" { have b "fine (regs s) (memory s)" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zz "pel_poll_once_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { have b "pel_poll_once_spec (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zc "pel_poll_once_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { assumption }
  unfold_at zz [pel_poll_once_spec_def, evlog_def]
  have te "t = elog_of t0" { assumption }
  have pl "placed pel_poll_once_code x4 q" { apply placed_same "pel_poll_once_code" "m0" "x4" "lo" "hi" "q" >> { assumption | arith | { rewrite [pel_poll_once_sized, pel_poll_once_size_def]; arith } } }
  rewrite [se, regs_def, memory_def, pq, te]
  exists "1 + 1 + 1 + 1 + 1"
  apply ends_weak "tlog R W" "pel_poll_once_allowed x0 x4 (elog_of t0)" "pel_poll_once_allowed x0 x4 (elog_of t0)" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~pel_poll_once_writes x0 p ==> memory u p = x4 p)"
  { intro; assumption }
  { intro_as "v" "t1"; intro
    have fr "!p. ~pel_poll_once_writes x0 p ==> memory v p = x4 p" { assumption }
    conjs >> { assumption | { intro; apply fr; assumption } } }
  { apply poll_run "R" "W" "x0" "x1" "x2" "q" "x4" "t0" "lo" "hi" "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "Q" "x5" "x6" >> { assumption | arith | { unfold_at zc [te]; assumption } | { intro; assumption } } }
qed
