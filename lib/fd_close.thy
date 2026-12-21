define pel_fd_close_code = Cons (Movz 8 57) (Cons Undefined (Cons Ret Nil));

theorem fd_close_at: !h q. placed pel_fd_close_code h q ==>
  fetch h q = Movz 8 57 /\ ~svc h q /\ svc h (q + 4) /\ fetch h (q + 8) = Ret /\ ~svc h (q + 8)
proof
  intro
  have e8 "q + 4 + 4 = q + 8" { arith }
  unfold_at h1 [pel_fd_close_code_def, placed_def]
  simp_at h1 []
  simp_at h2 [e8]
  simp_at h3 [e8]
  conjs >> assumption
qed

theorem fd_close_run: !R W r z c q h t0 lo hi U V Q nf vf.
  placed pel_fd_close_code h q /\ lo <= q /\ q + 12 <= hi /\ hi < WORD /\ untouched W lo hi /\ fine r h /\
  pel_fd_close_spec U V r h (elog_of t0) Q ==>
  ends (tlog R W) (pel_fd_close_allowed r h (elog_of t0)) (2 + 1)
    (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_close_writes r p ==> memory u p = h p))
    (Mach r z c q h nf vf) (elog_of t0)
proof
  intro
  have pl "placed pel_fd_close_code h q" { assumption }
  have at "fetch h q = Movz 8 57 /\ ~svc h q /\ svc h (q + 4) /\ fetch h (q + 8) = Ret /\ ~svc h (q + 8)" { apply fd_close_at; assumption }
  cases at
  have f0 "fetch h q = Movz 8 57" { assumption }
  have f8 "fetch h (q + 8) = Ret" { assumption }
  have sp "pel_fd_close_spec U V r h (elog_of t0) Q" { assumption }
  unfold_at sp [pel_fd_close_spec_def, pel_fd_close_call_def, contract_sys_def]
  clear h13
  have qq "!e (w:num) v. sys_only e /\ pel_fd_close_ensures (r 0) v (gread e) (ecount e) (gwrote e) (wcount e) (sview e) (scount e) (zview e) (zcount e) (elog_of t0) e ==> (!h1. (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp e (elog_of t0)))" { assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have e8 "q + 4 + 4 = q + 8" { arith }
  have k8 "(UPDATE r 8 57) 8 = 57" { simp [UPDATE_def] }
  have k0 "(UPDATE r 8 57) 0 = r 0" { simp [UPDATE_def] }
  have kk "!y. ~(y = 8) ==> (UPDATE r 8 57) y = r y" { intro; simp [UPDATE_def]; simp [h1] }
  have e6 "16 * r 0 + 3 + 3 = 16 * r 0 + 6" { arith }
  have ne0 "~(16 * r 0 + 6 = 0)" { arith }
  have ne1 "~(16 * r 0 + 6 = 1)" { arith }
  have g0 "pel_fd_close_allowed r h (elog_of t0) (elog_of t0)" { unfold [pel_fd_close_allowed_def, pel_fd_close_may_def]; apply sys_any_refl }
  have s1 "go (fetch h q) R W r z c q h nf vf = Mach (UPDATE r 8 57) z c (q + 4) h nf vf" { rewrite [f0, go_def, w1] }
  have ww "ends (tlog R W) (pel_fd_close_allowed r h (elog_of t0)) 1 (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_close_writes r p ==> memory u p = h p)) (Mach (UPDATE (UPDATE r 8 57) 0 0) z c (q + 4 + 4) h nf vf) (elog_of (Sys (16 * (UPDATE r 8 57) 0 + 3) 0 (\i. 0) t0))" {
      have r30 "UPDATE (UPDATE r 8 57) 0 0 30 = r 30" { simp [UPDATE_def] }
      have s7 "go (fetch h (q + 8)) R W (UPDATE (UPDATE r 8 57) 0 0) z c (q + 8) h nf vf = Mach (UPDATE (UPDATE r 8 57) 0 0) z c (r 30) h nf vf" { rewrite [f8, go_def, r30] }
      have sy "elog_of (Sys (16 * (UPDATE r 8 57) 0 + 3) 0 (\i. 0) t0) = Ev (16 * r 0 + 6) 0 (\i. 0) (elog_of t0)" { rewrite [k0, elog_of_def, e6] }
      have gr "pel_fd_close_allowed r h (elog_of t0) (Ev (16 * r 0 + 6) 0 (\i. 0) (elog_of t0))" { unfold [pel_fd_close_allowed_def, pel_fd_close_may_def]; apply sys_put; arith }
      have qn "!h1. (Q:num -> (num -> num) -> elog -> bool) 0 h1 (eapp (Ev (16 * r 0 + 6) 0 (\i. 0) Enil) (elog_of t0))" { apply qq "(Ev (16 * r 0 + 6) 0 (\i. 0) Enil)" "0" "0"
            { simp [sys_only_def]; arith }
            { have go1 "sq_len (kseq (16 * r 0 + 6) (Ev (16 * r 0 + 6) 0 (\i. 0) Enil)) = 0 /\ (!i. i < 0 ==> sq_at (kseq (16 * r 0 + 6) (Ev (16 * r 0 + 6) 0 (\i. 0) Enil)) i = (\i:num. 0) i)" { apply kseq_one }
              cases go1
              have gl "sq_len (kseq (16 * r 0 + 6) (Ev (16 * r 0 + 6) 0 (\i. 0) Enil)) = 0" { assumption }
              have kc "kcount (16 * r 0 + 6) (Ev (16 * r 0 + 6) 0 (\i. 0) Enil) = 1" { simp [kcount_eq] }
              have wc "wcount (Ev (16 * r 0 + 6) 0 (\i. 0) Enil) = 0" { rewrite [wcount_k]; simp [kcount_eq, ne1] }
              have wl "sq_len (gwrote (Ev (16 * r 0 + 6) 0 (\i. 0) Enil)) = 0" { rewrite [gwrote_len, wlen_k]; simp [klen_eq, ne1] }
              have ec "ecount (Ev (16 * r 0 + 6) 0 (\i. 0) Enil) = 0" { rewrite [ecount_k]; simp [kcount_eq, ne0] }
              have el "sq_len (gread (Ev (16 * r 0 + 6) 0 (\i. 0) Enil)) = 0" { rewrite [gread_len, elen_k]; simp [klen_eq, ne0] }
              unfold [pel_fd_close_ensures_def, sview_def, scount_def]; rewrite [gl, kc, wc, wl, ec, el]; conjs >>
              { { simp } | { simp [vn] } | arith | auto | { intro; have ne "~(16 * r 0 + 6 = pel_k)" { arith }; simp [kcount_eq, ne] } | { simp [anyseq_len, anyview_single, anyk_k6] } } } }
      have ea "eapp (Ev (16 * r 0 + 6) 0 (\i. 0) Enil) (elog_of t0) = Ev (16 * r 0 + 6) 0 (\i. 0) (elog_of t0)" { rewrite [eapp_def] }
      have gr2 "pel_fd_close_allowed r h (elog_of t0) (elog_of (Sys (16 * (UPDATE r 8 57) 0 + 3) 0 (\i. 0) t0))" { rewrite [sy]; assumption }
      have qn2 "!h1. (Q:num -> (num -> num) -> elog -> bool) 0 h1 (elog_of (Sys (16 * (UPDATE r 8 57) 0 + 3) 0 (\i. 0) t0))" { rewrite [sy]; intro; have q5 "(Q:num -> (num -> num) -> elog -> bool) 0 h1 (eapp (Ev (16 * r 0 + 6) 0 (\i. 0) Enil) (elog_of t0))" { apply qn }; unfold_at q5 [ea]; assumption }
      have v0 "UPDATE (UPDATE r 8 57) 0 0 0 = 0" { simp [UPDATE_def] }
      have q6 "(Q:num -> (num -> num) -> elog -> bool) 0 h (Ev (16 * r 0 + 6) 0 (\i. 0) (elog_of t0))" { have q5 "(Q:num -> (num -> num) -> elog -> bool) 0 h (eapp (Ev (16 * r 0 + 6) 0 (\i. 0) Enil) (elog_of t0))" { apply qn }; unfold_at q5 [ea]; assumption }
      rewrite [e8]
      apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s7]
      apply ends_rule1; simp [mpc_def, regs_def, memory_def]
      conjs >> { { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        have a "UPDATE (UPDATE r 8 57) 0 0 y = (UPDATE r 8 57) y" { apply update_same; arith }
        rewrite [a]; apply kk; arith }
      | { intro; simp }
      | { rewrite [v0]; apply qn2 }
      | { apply qn2 }
      | assumption } } } } } }
  have ee "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) (pel_fd_close_allowed r h (elog_of t0)) 1 (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_close_writes r p ==> memory u p = h p)) (Mach (UPDATE (UPDATE r 8 57) 0 v) z c (q + 4 + 4) h nf vf) (elog_of (Sys (16 * (UPDATE r 8 57) 0 + 3) 1 (\i. 0) t0))" { intro
      have vn "~(v = 0)" { arith [WORD_def] }
      have r30 "UPDATE (UPDATE r 8 57) 0 v 30 = r 30" { simp [UPDATE_def] }
      have s7 "go (fetch h (q + 8)) R W (UPDATE (UPDATE r 8 57) 0 v) z c (q + 8) h nf vf = Mach (UPDATE (UPDATE r 8 57) 0 v) z c (r 30) h nf vf" { rewrite [f8, go_def, r30] }
      have sy "elog_of (Sys (16 * (UPDATE r 8 57) 0 + 3) 1 (\i. 0) t0) = Ev (16 * r 0 + 6) 1 (\i. 0) (elog_of t0)" { rewrite [k0, elog_of_def, e6] }
      have gr "pel_fd_close_allowed r h (elog_of t0) (Ev (16 * r 0 + 6) 1 (\i. 0) (elog_of t0))" { unfold [pel_fd_close_allowed_def, pel_fd_close_may_def]; apply sys_put; arith }
      have qn "!h1. (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp (Ev (16 * r 0 + 6) 1 (\i. 0) Enil) (elog_of t0))" { apply qq "(Ev (16 * r 0 + 6) 1 (\i. 0) Enil)" "0" "v"
            { simp [sys_only_def]; arith }
            { have go1 "sq_len (kseq (16 * r 0 + 6) (Ev (16 * r 0 + 6) 1 (\i. 0) Enil)) = 1 /\ (!i. i < 1 ==> sq_at (kseq (16 * r 0 + 6) (Ev (16 * r 0 + 6) 1 (\i. 0) Enil)) i = (\i:num. 0) i)" { apply kseq_one }
              cases go1
              have gl "sq_len (kseq (16 * r 0 + 6) (Ev (16 * r 0 + 6) 1 (\i. 0) Enil)) = 1" { assumption }
              have kc "kcount (16 * r 0 + 6) (Ev (16 * r 0 + 6) 1 (\i. 0) Enil) = 1" { simp [kcount_eq] }
              have wc "wcount (Ev (16 * r 0 + 6) 1 (\i. 0) Enil) = 0" { rewrite [wcount_k]; simp [kcount_eq, ne1] }
              have wl "sq_len (gwrote (Ev (16 * r 0 + 6) 1 (\i. 0) Enil)) = 0" { rewrite [gwrote_len, wlen_k]; simp [klen_eq, ne1] }
              have ec "ecount (Ev (16 * r 0 + 6) 1 (\i. 0) Enil) = 0" { rewrite [ecount_k]; simp [kcount_eq, ne0] }
              have el "sq_len (gread (Ev (16 * r 0 + 6) 1 (\i. 0) Enil)) = 0" { rewrite [gread_len, elen_k]; simp [klen_eq, ne0] }
              unfold [pel_fd_close_ensures_def, sview_def, scount_def]; rewrite [gl, kc, wc, wl, ec, el]; conjs >>
              { { simp } | { simp [vn] } | arith | auto | { intro; have ne "~(16 * r 0 + 6 = pel_k)" { arith }; simp [kcount_eq, ne] } | { simp [anyseq_len, anyview_single, anyk_k6] } } } }
      have ea "eapp (Ev (16 * r 0 + 6) 1 (\i. 0) Enil) (elog_of t0) = Ev (16 * r 0 + 6) 1 (\i. 0) (elog_of t0)" { rewrite [eapp_def] }
      have gr2 "pel_fd_close_allowed r h (elog_of t0) (elog_of (Sys (16 * (UPDATE r 8 57) 0 + 3) 1 (\i. 0) t0))" { rewrite [sy]; assumption }
      have qn2 "!h1. (Q:num -> (num -> num) -> elog -> bool) v h1 (elog_of (Sys (16 * (UPDATE r 8 57) 0 + 3) 1 (\i. 0) t0))" { rewrite [sy]; intro; have q5 "(Q:num -> (num -> num) -> elog -> bool) v h1 (eapp (Ev (16 * r 0 + 6) 1 (\i. 0) Enil) (elog_of t0))" { apply qn }; unfold_at q5 [ea]; assumption }
      have v0 "UPDATE (UPDATE r 8 57) 0 v 0 = v" { simp [UPDATE_def] }
      have q6 "(Q:num -> (num -> num) -> elog -> bool) v h (Ev (16 * r 0 + 6) 1 (\i. 0) (elog_of t0))" { have q5 "(Q:num -> (num -> num) -> elog -> bool) v h (eapp (Ev (16 * r 0 + 6) 1 (\i. 0) Enil) (elog_of t0))" { apply qn }; unfold_at q5 [ea]; assumption }
      rewrite [e8]
      apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s7]
      apply ends_rule1; simp [mpc_def, regs_def, memory_def]
      conjs >> { { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        have a "UPDATE (UPDATE r 8 57) 0 v y = (UPDATE r 8 57) y" { apply update_same; arith }
        rewrite [a]; apply kk; arith }
      | { intro; simp }
      | { rewrite [v0]; apply qn2 }
      | { apply qn2 }
      | assumption } } } } } }
  apply ends_le "2 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s1]
  apply ends_le "1 + 1" >> { arith | { apply tsys_close
  conjs >> assumption } } } } } }
qed

theorem pel_fd_close_contract: !m0 lo hi q n. placed pel_fd_close_code m0 q /\ lo <= q /\ q + pel_fd_close_size <= hi /\ hi < WORD ==>
  meets2_any tlog (sys_conv lo hi m0) n pel_fd_close_writes pel_fd_close_allowed pel_fd_close_spec q
proof
  intro
  have sz "q + 12 <= hi" { have a "q + pel_fd_close_size <= hi" { assumption }; unfold_at a [pel_fd_close_size_def]; assumption }
  unfold [meets2_any_def, sys_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have mm "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have b "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at b [se, memory_def]; assumption }
  have fn "fine x0 x4" { have b "fine (regs s) (memory s)" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zz "pel_fd_close_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { have b "pel_fd_close_spec (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zc "pel_fd_close_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { assumption }
  unfold_at zz [pel_fd_close_spec_def]
  have te "t = elog_of t0" { assumption }
  have pl "placed pel_fd_close_code x4 q" { apply placed_same "pel_fd_close_code" "m0" "x4" "lo" "hi" "q" >> { assumption | arith | { rewrite [pel_fd_close_sized, pel_fd_close_size_def]; arith } } }
  rewrite [se, regs_def, memory_def, pq, te]
  exists "2 + 1"
  apply ends_weak "tlog R W" "pel_fd_close_allowed x0 x4 (elog_of t0)" "pel_fd_close_allowed x0 x4 (elog_of t0)" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_close_writes x0 p ==> memory u p = x4 p)"
  { intro; assumption }
  { intro_as "v" "t1"; intro
    have fr "!p. ~pel_fd_close_writes x0 p ==> memory v p = x4 p" { assumption }
    conjs >> { assumption | { intro; apply fr; assumption } } }
  { apply fd_close_run "R" "W" "x0" "x1" "x2" "q" "x4" "t0" "lo" "hi" "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "Q" "x5" "x6" >> { assumption | arith | { unfold_at zc [te]; assumption } } }
qed
