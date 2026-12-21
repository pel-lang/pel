define pel_fd_open_code = Cons (Mov 1 0) (Cons (Movz 0 0) (Cons (Subi 0 0 100) (Cons (Movz 8 56) (Cons Undefined (Cons Ret Nil)))));

theorem fd_open_names: !d n (b:num -> num). anyseq 5 (Ev (16 * d + 5) n b Enil) = kseq (16 * d + 5) (Ev (16 * d + 5) n b Enil)
proof intro; apply anyseq_single; apply anyk_k5 qed

theorem fd_open_at: !h q. placed pel_fd_open_code h q ==>
  fetch h q = Mov 1 0 /\ ~svc h q /\ fetch h (q + 4) = Movz 0 0 /\ ~svc h (q + 4) /\ fetch h (q + 8) = Subi 0 0 100 /\ ~svc h (q + 8) /\ fetch h (q + 12) = Movz 8 56 /\ ~svc h (q + 12) /\ svc h (q + 16) /\ fetch h (q + 20) = Ret /\ ~svc h (q + 20)
proof
  intro
  have e8 "q + 4 + 4 = q + 8" { arith }
  have e12 "q + 8 + 4 = q + 12" { arith }
  have e16 "q + 12 + 4 = q + 16" { arith }
  have e20 "q + 16 + 4 = q + 20" { arith }
  unfold_at h1 [pel_fd_open_code_def, placed_def]
  simp_at h1 []
  simp_at h2 [e8, e12, e16, e20]
  simp_at h3 [e8, e12, e16, e20]
  simp_at h4 [e8, e12, e16, e20]
  simp_at h5 [e8, e12, e16, e20]
  simp_at h6 [e8, e12, e16, e20]
  conjs >> assumption
qed

theorem fd_open_at_dir: WSUB 0 100 = 18446744073709551516
proof unfold [WSUB_def, WORD_def]; simp [] qed

theorem fd_open_path: !r h R W v l s_path.
  sq_len s_path = l + 1 /\ reads R h (r 1) (l + 1) (sq_at s_path) /\
  pel_fd_open_requires s_path (r 2) (r 3) /\ v + 4095 < WORD ==>
  ?b. sysop 56 r h R W v (16 * v + 2) (l + 3) b h
proof
  intro
  have input "reads R h (r 1) (l + 1) (sq_at s_path)" { assumption }
  unfold_at input [reads_def]
  have rd "!i. i < l + 1 ==> R (r 1 + i) /\ h (r 1 + i) = sq_at s_path i" { assumption }
  have rq "pel_fd_open_requires s_path (r 2) (r 3)" { assumption }
  unfold_at rq [pel_fd_open_requires_def]
  have end "DIFF (sq_len s_path) 1 = l" { diffs; arith }
  have nz "!j. 0 <= j /\ j < DIFF (sq_len s_path) 1 ==> ~(sq_at s_path j = 0)" { assumption }
  have nul "sq_at s_path (DIFF (sq_len s_path) 1) = 0" { assumption }
  unfold_at nul [end]
  exists "\i. if i < l then h (r 1 + i) else if i = l then r 2 else if i = l + 1 then r 3 else r 0"
  apply sysop_open_i
  { assumption }
  { arith }
  { intro; have a "R (r 1 + i) /\ h (r 1 + i) = sq_at s_path i" { apply rd; arith }; cases a; assumption }
  { have a "R (r 1 + l) /\ h (r 1 + l) = sq_at s_path l" { apply rd; arith }; cases a; arith }
  { intro; have a "R (r 1 + i) /\ h (r 1 + i) = sq_at s_path i" { apply rd; arith }; cases a
    have b "~(sq_at s_path i = 0)" { apply nz >> arith }; arith }
qed

theorem fd_open_run: !R W r z c q h t0 lo hi U V Q nf vf.
  placed pel_fd_open_code h q /\ lo <= q /\ q + 24 <= hi /\ hi < WORD /\ untouched W lo hi /\ fine r h /\
  pel_fd_open_spec U V r h (elog_of t0) Q ==>
  ends (tlog R W) (pel_fd_open_allowed r h (elog_of t0)) (5 + 1)
    (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_open_writes r p ==> memory u p = h p))
    (Mach r z c q h nf vf) (elog_of t0)
proof
  intro
  have pl "placed pel_fd_open_code h q" { assumption }
  have at "fetch h q = Mov 1 0 /\ ~svc h q /\ fetch h (q + 4) = Movz 0 0 /\ ~svc h (q + 4) /\ fetch h (q + 8) = Subi 0 0 100 /\ ~svc h (q + 8) /\ fetch h (q + 12) = Movz 8 56 /\ ~svc h (q + 12) /\ svc h (q + 16) /\ fetch h (q + 20) = Ret /\ ~svc h (q + 20)" { apply fd_open_at; assumption }
  cases at
  have f0 "fetch h q = Mov 1 0" { assumption }
  have f4 "fetch h (q + 4) = Movz 0 0" { assumption }
  have f8 "fetch h (q + 8) = Subi 0 0 100" { assumption }
  have f12 "fetch h (q + 12) = Movz 8 56" { assumption }
  have f20 "fetch h (q + 20) = Ret" { assumption }
  have sp "pel_fd_open_spec U V r h (elog_of t0) Q" { assumption }
  unfold_at sp [pel_fd_open_spec_def, pel_fd_open_call_def, contract_sys_def, reads_def]
  have ln "sq_len s_path = r 1" { assumption }
  clear h19
  have rq "pel_fd_open_requires s_path (r 2) (r 3)" { assumption }
  unfold_at rq [pel_fd_open_requires_def]
  have one "1 <= sq_len s_path" { assumption }
  have rz "sq_at s_path (DIFF (sq_len s_path) 1) = 0" { assumption }
  have rnz "!v_j. 0 <= v_j /\ v_j < DIFF (sq_len s_path) 1 ==> ~(sq_at s_path v_j = 0)" { assumption }
  have rd "!i. i < r 1 ==> U (r 0 + i) /\ h (r 0 + i) = sq_at s_path i" { assumption }
  have qq "!e (w:num) v. sys_only e /\ pel_fd_open_ensures s_path (r 2) (r 3) v (gread e) (ecount e) (gwrote e) (wcount e) (sview e) (scount e) (zview e) (zcount e) (elog_of t0) e ==> (!h1. (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp e (elog_of t0)))" { assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small >> arith }
  have w3 "WADD (q + 8) 4 = q + 12" { apply wadd_small >> arith }
  have w4 "WADD (q + 12) 4 = q + 16" { apply wadd_small >> arith }
  have e20 "q + 16 + 4 = q + 20" { arith }
  have k20 "(UPDATE (UPDATE r 1 (r 0)) 0 0) 0 = 0" { simp [UPDATE_def] }
  have k8 "(UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 8 = 56" { simp [UPDATE_def] }
  have k0 "(UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 = 18446744073709551516" { simp [UPDATE_def] }
  have k1 "(UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 = r 0" { simp [UPDATE_def] }
  have k2 "(UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 = r 2" { simp [UPDATE_def] }
  have k3 "(UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 = r 3" { simp [UPDATE_def] }
  have g0 "pel_fd_open_allowed r h (elog_of t0) (elog_of t0)" { unfold [pel_fd_open_allowed_def, pel_fd_open_may_def]; apply sys_any_refl }
  have s1 "go (fetch h q) R W r z c q h nf vf = Mach (UPDATE r 1 (r 0)) z c (q + 4) h nf vf" { rewrite [f0, go_def, w1] }
  have s2 "go (fetch h (q + 4)) R W (UPDATE r 1 (r 0)) z c (q + 4) h nf vf = Mach (UPDATE (UPDATE r 1 (r 0)) 0 0) z c (q + 8) h nf vf" { rewrite [f4, go_def, w2] }
  have s3 "go (fetch h (q + 8)) R W (UPDATE (UPDATE r 1 (r 0)) 0 0) z c (q + 8) h nf vf = Mach (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) z c (q + 12) h nf vf" { rewrite [f8, go_def, w3, k20, fd_open_at_dir] }
  have s4 "go (fetch h (q + 12)) R W (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) z c (q + 12) h nf vf = Mach (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) z c (q + 16) h nf vf" { rewrite [f12, go_def, w4] }
  have ww "!v l. v + 4095 < WORD /\ ~eheld (elog_of t0) v /\ h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + l) = 0 /\ (!i. i < l ==> ~(h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) = 0)) ==> ends (tlog R W) (pel_fd_open_allowed r h (elog_of t0)) 1 (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_open_writes r p ==> memory u p = h p)) (Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v) z c (q + 16 + 4) h nf vf) (elog_of (Sys (16 * v + 2) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) t0))" { intro
      have hz "h (r 0 + l) = 0" { have a "h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + l) = 0" { assumption }; unfold_at a [k1]; assumption }
      have nz "!i. i < l ==> ~(h (r 0 + i) = 0)" { intro1; intro1; have a "~(h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) = 0)" { have b "!i. i < l ==> ~(h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) = 0)" { assumption }; apply b; assumption }; unfold_at a [k1]; assumption }
      have le "l + 1 = r 1" {
        cases "l + 1 < r 1"
        { have b "U (r 0 + l) /\ h (r 0 + l) = sq_at s_path l" { apply rd; arith }
          cases b
          have x "h (r 0 + l) = sq_at s_path l" { assumption }
          have nzq "~(sq_at s_path l = 0)" { apply rnz >> { arith | { diffs; arith } } }
          arith }
        { cases "r 1 < l + 1"
          { have m1 "DIFF (sq_len s_path) 1 < l" { diffs; arith }
            have a "~(h (r 0 + DIFF (sq_len s_path) 1) = 0)" { apply nz; assumption }
            have b "U (r 0 + DIFF (sq_len s_path) 1) /\ h (r 0 + DIFF (sq_len s_path) 1) = sq_at s_path (DIFF (sq_len s_path) 1)" { apply rd; diffs; arith }
            cases b
            have x "h (r 0 + DIFF (sq_len s_path) 1) = sq_at s_path (DIFF (sq_len s_path) 1)" { assumption }
            arith }
          { arith } } }
      have dl "DIFF (sq_len s_path) 1 = l" { diffs; arith }
      have dl2 "sq_len s_path = l + 1" { arith }
      have vb "v <= 18446744073709547520" { arith [WORD_def] }
      have nh "~zheld (elog_of t0) v" { unfold [zheld_def]; intro; absurd }
      have e5 "16 * v + 2 + 3 = 16 * v + 5" { arith }
      have ne0 "~(16 * v + 5 = 0)" { arith }
      have ne1 "~(16 * v + 5 = 1)" { arith }
      have n0 "~(l < l)" { arith }
      have n1 "~(l + 1 < l)" { arith }
      have n2 "~(l + 1 = l)" { arith }
      have n3 "~(l + 2 < l)" { arith }
      have n4 "~(l + 2 = l)" { arith }
      have n5 "~(l + 2 = l + 1)" { arith }
      have p1 "~(r 1 < l)" { arith }
      have p2 "~(r 1 = l)" { arith }
      have p3 "~(r 1 + 1 < l)" { arith }
      have p4 "~(r 1 + 1 = l)" { arith }
      have p5 "~(r 1 + 1 = r 1)" { arith }
      have p6 "~(l + 2 = r 1)" { arith }
      have r30 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v 30 = r 30" { simp [UPDATE_def] }
      have s7 "go (fetch h (q + 20)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v) z c (q + 20) h nf vf = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v) z c (r 30) h nf vf" { rewrite [f20, go_def, r30] }
      have sy "elog_of (Sys (16 * v + 2) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) t0) = (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) (elog_of t0))" { rewrite [elog_of_def, e5] }
      have gr "pel_fd_open_allowed r h (elog_of t0) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) (elog_of t0))" { unfold [pel_fd_open_allowed_def, pel_fd_open_may_def]; apply sys_put; arith }
      have qn "!h1. (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil) (elog_of t0))" { apply qq "(Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)" "0" "v"
            { simp [sys_only_def]; arith }
            { have go1 "sq_len (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) = l + 3 /\ (!i. i < l + 3 ==> sq_at (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) i = (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) i)" { apply kseq_one }
              cases go1
              have gl "sq_len (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) = l + 3" { assumption }
              have ga "!i. i < l + 3 ==> sq_at (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) i = (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) i" { assumption }
              have kc "kcount (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil) = 1" { simp [kcount_eq] }
              have wc "wcount (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil) = 0" { rewrite [wcount_k]; simp [kcount_eq, ne1] }
              have wl "sq_len (gwrote (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) = 0" { rewrite [gwrote_len, wlen_k]; simp [klen_eq, ne1] }
              have ec "ecount (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil) = 0" { rewrite [ecount_k]; simp [kcount_eq, ne0] }
              have el "sq_len (gread (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) = 0" { rewrite [gread_len, elen_k]; simp [klen_eq, ne0] }
              have a0 "!j. j < l ==> sq_at (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) j = sq_at s_path j" { intro
                have a "sq_at (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) j = (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) j" { apply ga; arith }
                have b "U (r 0 + j) /\ h (r 0 + j) = sq_at s_path j" { apply rd; arith }
                cases b
                have jl "j < l" { assumption }
                rewrite [a]; simp [jl, k1]; assumption }
              have a1 "sq_at (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) l = r 2" { have a "sq_at (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) l = (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) l" { apply ga; arith }; rewrite [a]; { { simp [n0, k2] } | { simp [k0, k1, k2, k3]; ifs; arith } } }
              have a2 "sq_at (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) (l + 1) = r 3" { have a "sq_at (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) (l + 1) = (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) (l + 1)" { apply ga; arith }; rewrite [a]; { { simp [n1, n2, p1, p2, k3] } | { simp [k0, k1, k2, k3]; ifs; arith } } }
              have a3 "sq_at (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) (l + 2) = 18446744073709551516" { have a "sq_at (kseq (16 * v + 5) (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil)) (l + 2) = (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) (l + 2)" { apply ga; arith }; rewrite [a]; { { simp [n3, n4, n5, p3, p4, p5, p6, k0] } | { simp [k0, k1, k2, k3]; ifs; arith } } }
              have i2 "l + 1 + 1 = l + 2" { arith }
              have i3 "l + 1 + 2 = l + 3" { arith }
              unfold [pel_fd_open_ensures_def, sview_def, scount_def, zview_def, zcount_def]; rewrite [cut_last_one, cut_diff_one, cut_first, gl, kc, wc, wl, ec, el, dl, dl2, i2]; conjs >>
              { { simp [vb] } | arith | { simp } | { simp; arith } | { intro; apply a0; arith } | { intro; assumption } | assumption | auto
              | { intro; have ne "~(16 * v + 5 = pel_k)" { arith }; simp [kcount_eq, ne] } | { simp [anyseq_len, anyview_single, anyk_k5] } | { intro; rewrite [fd_open_names] } | { rewrite [fd_open_names]; intro; simp } } } }
      have ea "eapp (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil) (elog_of t0) = (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) (elog_of t0))" { rewrite [eapp_def] }
      have gr2 "pel_fd_open_allowed r h (elog_of t0) (elog_of (Sys (16 * v + 2) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) t0))" { rewrite [sy]; assumption }
      have qn2 "!h1. (Q:num -> (num -> num) -> elog -> bool) v h1 (elog_of (Sys (16 * v + 2) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) t0))" { rewrite [sy]; intro; have q5 "(Q:num -> (num -> num) -> elog -> bool) v h1 (eapp (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil) (elog_of t0))" { apply qn }; unfold_at q5 [ea]; assumption }
      have v0 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v 0 = v" { simp [UPDATE_def] }
      have q6 "(Q:num -> (num -> num) -> elog -> bool) v h (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) (elog_of t0))" { have q5 "(Q:num -> (num -> num) -> elog -> bool) v h (eapp (Ev (16 * v + 5) (l + 3) (\i. if i < l then h ((UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 1 + i) else if i = l then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 2 else if i = l + 1 then (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 3 else (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0) Enil) (elog_of t0))" { apply qn }; unfold_at q5 [ea]; assumption }
      rewrite [e20]
      apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s7]
      apply ends_rule1; simp [mpc_def, regs_def, memory_def]
      conjs >> { { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        have a "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v y = r y" { have b1 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v y = (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) y" { apply update_same; arith }; have b2 "(UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) y = (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) y" { apply update_same; arith }; have b3 "(UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) y = (UPDATE (UPDATE r 1 (r 0)) 0 0) y" { apply update_same; arith }; have b4 "(UPDATE (UPDATE r 1 (r 0)) 0 0) y = (UPDATE r 1 (r 0)) y" { apply update_same; arith }; have b5 "(UPDATE r 1 (r 0)) y = r y" { apply update_same; arith }; rewrite [b1, b2, b3, b4, b5] }
        { { rewrite [a] } | { apply a } | assumption } }
      | { intro; simp }
      | { rewrite [v0]; apply qn2 }
      | { apply qn2 }
      | { rewrite [v0]; assumption }
      | { simp_at q6 [UPDATE_def]; assumption }
      | assumption } } } } } }
  have ee "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) (pel_fd_open_allowed r h (elog_of t0)) 1 (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_open_writes r p ==> memory u p = h p)) (Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v) z c (q + 16 + 4) h nf vf) (elog_of t0)" { intro
      have r30 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v 30 = r 30" { simp [UPDATE_def] }
      have s7 "go (fetch h (q + 20)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v) z c (q + 20) h nf vf = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v) z c (r 30) h nf vf" { rewrite [f20, go_def, r30] }
      have vn "~(v <= 18446744073709547520)" { arith [WORD_def] }
      have nh "~zheld (elog_of t0) v" { unfold [zheld_def]; intro; arith }
      have q0 "!h1. (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp Enil (elog_of t0))" { apply qq "Enil" "0" "v"
          { simp [sys_only_def] }
          { unfold [pel_fd_open_ensures_def, sview_def, scount_def, zview_def, zcount_def]; simp [anyseq_len, anyview_nil, cut_nil, gwrote_nil, gread_nil, kseq_nil, kcount_nil, wcount_def, ecount_def, vn]; conjs >> { arith | { intro; arith } | assumption | { simp [vn] } } } }
      have ea "eapp Enil (elog_of t0) = elog_of t0" { rewrite [eapp_def] }
      unfold_at q0 [ea]
      have v0 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v 0 = v" { simp [UPDATE_def] }
      rewrite [e20]
      apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s7]
      apply ends_rule1; simp [mpc_def, regs_def, memory_def]
      conjs >> { { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        have a "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v y = r y" { have b1 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) 0 v y = (UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) y" { apply update_same; arith }; have b2 "(UPDATE (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) 8 56) y = (UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) y" { apply update_same; arith }; have b3 "(UPDATE (UPDATE (UPDATE r 1 (r 0)) 0 0) 0 18446744073709551516) y = (UPDATE (UPDATE r 1 (r 0)) 0 0) y" { apply update_same; arith }; have b4 "(UPDATE (UPDATE r 1 (r 0)) 0 0) y = (UPDATE r 1 (r 0)) y" { apply update_same; arith }; have b5 "(UPDATE r 1 (r 0)) y = r y" { apply update_same; arith }; rewrite [b1, b2, b3, b4, b5] }
        { { rewrite [a] } | { apply a } | assumption } }
      | { intro; simp }
      | { rewrite [v0]; apply q0 }
      | { apply q0 }
      | assumption } } } } } }
  apply ends_le "5 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s1]
  apply ends_le "4 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s2]
  apply ends_le "3 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s3]
  apply ends_le "2 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s4]
  apply ends_le "1 + 1" >> { arith | { apply tsys_open
  conjs >> assumption } } } } } } } } } } } } } } } } } }
qed

theorem pel_fd_open_contract: !m0 lo hi q n. placed pel_fd_open_code m0 q /\ lo <= q /\ q + pel_fd_open_size <= hi /\ hi < WORD ==>
  meets2_any tlog (sys_conv lo hi m0) n pel_fd_open_writes pel_fd_open_allowed pel_fd_open_spec q
proof
  intro
  have sz "q + 24 <= hi" { have a "q + pel_fd_open_size <= hi" { assumption }; unfold_at a [pel_fd_open_size_def]; assumption }
  unfold [meets2_any_def, sys_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have mm "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have b "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at b [se, memory_def]; assumption }
  have fn "fine x0 x4" { have b "fine (regs s) (memory s)" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zz "pel_fd_open_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { have b "pel_fd_open_spec (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zc "pel_fd_open_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { assumption }
  unfold_at zz [pel_fd_open_spec_def]
  have te "t = elog_of t0" { assumption }
  have pl "placed pel_fd_open_code x4 q" { apply placed_same "pel_fd_open_code" "m0" "x4" "lo" "hi" "q" >> { assumption | arith | { rewrite [pel_fd_open_sized, pel_fd_open_size_def]; arith } } }
  rewrite [se, regs_def, memory_def, pq, te]
  exists "5 + 1"
  apply ends_weak "tlog R W" "pel_fd_open_allowed x0 x4 (elog_of t0)" "pel_fd_open_allowed x0 x4 (elog_of t0)" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_open_writes x0 p ==> memory u p = x4 p)"
  { intro; assumption }
  { intro_as "v" "t1"; intro
    have fr "!p. ~pel_fd_open_writes x0 p ==> memory v p = x4 p" { assumption }
    conjs >> { assumption | { intro; apply fr; assumption } } }
  { apply fd_open_run "R" "W" "x0" "x1" "x2" "q" "x4" "t0" "lo" "hi" "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "Q" "x5" "x6" >> { assumption | arith | { unfold_at zc [te]; assumption } } }
qed
