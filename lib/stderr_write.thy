define pel_stderr_write_code = Cons (Mov 2 1) (Cons (Mov 1 0) (Cons (Movz 0 2) (Cons (Movz 8 64) (Cons Undefined (Cons (Cmp 2 0) (Cons (Bhs 8) (Cons (Addi 0 2 1) (Cons Ret Nil))))))));

theorem stderr_write_at: !h q. placed pel_stderr_write_code h q ==>
  fetch h q = Mov 2 1 /\ ~svc h q /\ fetch h (q + 4) = Mov 1 0 /\ ~svc h (q + 4) /\ fetch h (q + 8) = Movz 0 2 /\ ~svc h (q + 8) /\
  fetch h (q + 12) = Movz 8 64 /\ ~svc h (q + 12) /\ svc h (q + 16) /\ fetch h (q + 20) = Cmp 2 0 /\ ~svc h (q + 20) /\
  fetch h (q + 24) = Bhs 8 /\ ~svc h (q + 24) /\ fetch h (q + 28) = Addi 0 2 1 /\ ~svc h (q + 28) /\ fetch h (q + 32) = Ret /\ ~svc h (q + 32)
proof
  intro
  have e8 "q + 4 + 4 = q + 8" { arith }
  have e12 "q + 8 + 4 = q + 12" { arith }
  have e16 "q + 12 + 4 = q + 16" { arith }
  have e20 "q + 16 + 4 = q + 20" { arith }
  have e24 "q + 20 + 4 = q + 24" { arith }
  have e28 "q + 24 + 4 = q + 28" { arith }
  have e32 "q + 28 + 4 = q + 32" { arith }
  unfold_at h1 [pel_stderr_write_code_def, placed_def]
  simp_at h1 []
  simp_at h2 [e8, e12, e16, e20, e24, e28, e32]
  simp_at h3 [e8, e12, e16, e20, e24, e28, e32]
  simp_at h4 [e8, e12, e16, e20, e24, e28, e32]
  simp_at h5 [e8, e12, e16, e20, e24, e28, e32]
  simp_at h6 [e8, e12, e16, e20, e24, e28, e32]
  simp_at h7 [e8, e12, e16, e20, e24, e28, e32]
  simp_at h8 [e8, e12, e16, e20, e24, e28, e32]
  simp_at h9 [e8, e12, e16, e20, e24, e28, e32]
  conjs >> assumption
qed

theorem stderr_write_run: !R W r z c q h t0 lo hi U V Q nf vf.
  placed pel_stderr_write_code h q /\ lo <= q /\ q + 36 <= hi /\ hi < WORD /\ untouched W lo hi /\ fine r h /\
  pel_stderr_write_spec U V r h (elog_of t0) Q ==>
  ends (tlog R W) (pel_stderr_write_allowed r h (elog_of t0)) (9 + 1)
    (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~pel_stderr_write_writes r p ==> memory u p = h p))
    (Mach r z c q h nf vf) (elog_of t0)
proof
  intro
  have pl "placed pel_stderr_write_code h q" { assumption }
  have at "fetch h q = Mov 2 1 /\ ~svc h q /\ fetch h (q + 4) = Mov 1 0 /\ ~svc h (q + 4) /\ fetch h (q + 8) = Movz 0 2 /\ ~svc h (q + 8) /\ fetch h (q + 12) = Movz 8 64 /\ ~svc h (q + 12) /\ svc h (q + 16) /\ fetch h (q + 20) = Cmp 2 0 /\ ~svc h (q + 20) /\ fetch h (q + 24) = Bhs 8 /\ ~svc h (q + 24) /\ fetch h (q + 28) = Addi 0 2 1 /\ ~svc h (q + 28) /\ fetch h (q + 32) = Ret /\ ~svc h (q + 32)" { apply stderr_write_at; assumption }
  cases at
  have f0 "fetch h q = Mov 2 1" { assumption }
  have f1 "fetch h (q + 4) = Mov 1 0" { assumption }
  have f2 "fetch h (q + 8) = Movz 0 2" { assumption }
  have f3 "fetch h (q + 12) = Movz 8 64" { assumption }
  have fn "fine r h" { assumption }
  unfold_at fn [fine_def]
  have wd "!y. (r:num -> num) y < WORD" { assumption }
  have hb "!x. (h:num -> num) x < 256" { assumption }
  have ut "untouched W lo hi" { assumption }
  have uu "!x. lo <= x /\ x < hi ==> ~W x" { unfold_at ut [untouched_def]; assumption }
  have sp "pel_stderr_write_spec U V r h (elog_of t0) Q" { assumption }
  unfold_at sp [pel_stderr_write_spec_def, pel_stderr_write_call_def, contract_sys_def, reads_def]
  have ln "sq_len s_buf = r 1" { assumption }
  clear h27
  have rq "pel_stderr_write_requires s_buf" { assumption }
  unfold_at rq [pel_stderr_write_requires_def]
  have big "sq_len s_buf <= 1048576" { assumption }
  have rd "!i. i < r 1 ==> U (r 0 + i) /\ h (r 0 + i) = sq_at s_buf i" { assumption }
  have qq "!e (w:num) v. sys_only e /\ pel_stderr_write_ensures s_buf v (gread e) (ecount e) (gwrote e) (wcount e) (sview e) (scount e) (zview e) (zcount e) (elog_of t0) e ==> (!h1. (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp e (elog_of t0)))" { assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small >> arith }
  have w3 "WADD (q + 8) 4 = q + 12" { apply wadd_small >> arith }
  have w4 "WADD (q + 12) 4 = q + 16" { apply wadd_small >> arith }
  have w5 "WADD (q + 20) 4 = q + 24" { apply wadd_small >> arith }
  have w6 "WADD (q + 24) 4 = q + 28" { apply wadd_small >> arith }
  have w7 "WADD (q + 24) 8 = q + 32" { apply wadd_small >> arith }
  have w8 "WADD (q + 28) 4 = q + 32" { apply wadd_small >> arith }
  have e20 "q + 16 + 4 = q + 20" { arith }
  have k8 "(UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 8 = 64" { simp [UPDATE_def] }
  have k0 "(UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 = 2" { simp [UPDATE_def] }
  have k1 "(UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 = r 0" { simp [UPDATE_def] }
  have k2 "(UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 2 = r 1" { simp [UPDATE_def] }
  have kk "!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) y = r y" { intro; simp [UPDATE_def]; simp [h1, h2, h3, h4] }
  have g0 "pel_stderr_write_allowed r h (elog_of t0) (elog_of t0)" { unfold [pel_stderr_write_allowed_def, pel_stderr_write_may_def]; apply sys_any_refl }
  have s1 "go (fetch h q) R W r z c q h nf vf = Mach (UPDATE r 2 (r 1)) z c (q + 4) h nf vf" { rewrite [f0, go_def, w1] }
  have s2 "go (fetch h (q + 4)) R W (UPDATE r 2 (r 1)) z c (q + 4) h nf vf = Mach (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) z c (q + 8) h nf vf" { rewrite [f1, go_def, w2] }
  have s3 "go (fetch h (q + 8)) R W (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) z c (q + 8) h nf vf = Mach (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) z c (q + 12) h nf vf" { rewrite [f2, go_def, w3] }
  have s4 "go (fetch h (q + 12)) R W (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) z c (q + 12) h nf vf = Mach (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) z c (q + 16) h nf vf" { rewrite [f3, go_def, w4] }
  have k9 "~((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 = 1)" { rewrite [k0]; simp [] }
  have ww "!n. n <= (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 2 /\ (!i. i < n ==> R ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) ==> ends (tlog R W) (pel_stderr_write_allowed r h (elog_of t0)) 4 (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_stderr_write_writes r p ==> memory u p = h p)) (Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n) z c (q + 16 + 4) h nf vf) (elog_of (Sys (16 * (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 + 1) n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) t0))" { intro
      have nl "n <= r 1" { have a "n <= (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 2" { assumption }; unfold_at a [k2]; assumption }
      have f20 "fetch h (q + 20) = Cmp 2 0" { assumption }
      have f24 "fetch h (q + 24) = Bhs 8" { assumption }
      have f32 "fetch h (q + 32) = Ret" { assumption }
      have cc "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2" { simp [UPDATE_def, k2]; assumption }
      have s5 "go (fetch h (q + 20)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n) z c (q + 20) h nf vf = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (q + 24) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) T)" { rewrite [f20, go_def, w5] }
      have s6 "go (fetch h (q + 24)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (q + 24) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) T) = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (q + 32) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) T)" { rewrite [f24, go_def]; simp [UPDATE_def, k2, nl, w7] }
      have r30 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 30 = r 30" { have a "(UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 30 = r 30" { apply kk; conjs >> arith }; simp [UPDATE_def, a] }
      have s7 "go (fetch h (q + 32)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (q + 32) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) T) = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (r 30) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n 0) T)" { rewrite [f32, go_def, r30] }
      have gr "pel_stderr_write_allowed r h (elog_of t0) (elog_of (Sys 33 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) t0))" { unfold [pel_stderr_write_allowed_def, pel_stderr_write_may_def, elog_of_def]; apply sys_put; arith }
      have qn "!h1. (Q:num -> (num -> num) -> elog -> bool) n h1 (eapp (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil) (elog_of t0))" { apply qq "Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil" "0" "n"
            { simp [sys_only_def] }
            { have go1 "sq_len (kseq 36 (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil)) = n /\ (!i. i < n ==> sq_at (kseq 36 (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil)) i = (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) i)" { apply kseq_one }
              cases go1
              have gl "sq_len (kseq 36 (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil)) = n" { assumption }
              have ga "!i. i < n ==> sq_at (kseq 36 (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil)) i = (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) i" { assumption }
              have kc "kcount 36 (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil) = 1" { simp [kcount_eq] }
              have wc "wcount (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil) = 0" { simp [wcount_def] }
              have wl "sq_len (gwrote (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil)) = 0" { rewrite [gwrote_len]; simp [wlen_def] }
              have ec "ecount (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil) = 0" { simp [ecount_def] }
              have el "sq_len (gread (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil)) = 0" { rewrite [gread_len]; simp [elen_def] }
              unfold [pel_stderr_write_ensures_def, sview_def, scount_def]; rewrite [gl, kc, wc, wl, ec, el]; conjs
              { rewrite [ln]; assumption }
              { simp }
              { simp }
              { intro; have ii "v_j < n" { arith }; have il "v_j < r 1" { arith }
                have a "sq_at (kseq 36 (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil)) v_j = (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) v_j" { apply ga; assumption }
                have b "U (r 0 + v_j) /\ h (r 0 + v_j) = sq_at s_buf v_j" { apply rd; assumption }
                cases b
                rewrite [a]; simp [k1]; assumption }
              { auto } { auto } { auto } { auto } { auto }
              { intro; have ne "~(36 = pel_k)" { arith }; simp [kcount_eq, ne] } } }
      have ea "eapp (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil) (elog_of t0) = elog_of (Sys 33 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) t0)" { rewrite [eapp_def, elog_of_def]; simp [] }
      have sy "elog_of (Sys (16 * (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 + 1) n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) t0) = elog_of (Sys 33 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) t0)" { rewrite [k0]; simp [] }
      rewrite [sy]
      rewrite [e20]
      apply ends_le "2 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s5]
      apply ends_le "1 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s6]
      apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s7]
      apply ends_rule1; simp [mpc_def, regs_def, memory_def]
      conjs >> { { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        have a "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 n y = (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) y" { apply update_same; arith }
        rewrite [a]; apply kk; conjs >> { intro; arith } }
      | { intro; simp }
      | { have q5 "(Q:num -> (num -> num) -> elog -> bool) n h (eapp (Ev 36 n (\i. h ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 1 + i)) Enil) (elog_of t0))" { apply qn }; simp_at q5 [eapp_def, k1]; assumption } } } } } } } } } } } } } } }
  have ee "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) (pel_stderr_write_allowed r h (elog_of t0)) 4 (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_stderr_write_writes r p ==> memory u p = h p)) (Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) z c (q + 16 + 4) h nf vf) (elog_of t0)" { intro
      have f20 "fetch h (q + 20) = Cmp 2 0" { assumption }
      have f24 "fetch h (q + 24) = Bhs 8" { assumption }
      have f28 "fetch h (q + 28) = Addi 0 2 1" { assumption }
      have f32 "fetch h (q + 32) = Ret" { assumption }
      have nc "~(UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2)" { simp [UPDATE_def, k2]; have l "r 1 <= 1048576" { have a "sq_len s_buf <= 1048576" { assumption }; unfold_at a [ln]; assumption }; arith [WORD_def] }
      have s5 "go (fetch h (q + 20)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) z c (q + 20) h nf vf = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (q + 24) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T)" { rewrite [f20, go_def, w5] }
      have s6 "go (fetch h (q + 24)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (q + 24) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T) = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (q + 28) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T)" { rewrite [f24, go_def]; rewrite [nc, cond_false, w6] }
      have len "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2 = r 1" { simp [UPDATE_def] }
      have add "WADD (r 1) 1 = r 1 + 1" { apply wadd_small; unfold [WORD_def]; arith }
      have s7 "go (fetch h (q + 28)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (q + 28) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T) = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) 0 (r 1 + 1)) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (q + 32) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T)" { rewrite [f28, go_def, w8, len, add] }
      have r30 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) 0 (r 1 + 1) 30 = r 30" { simp [UPDATE_def] }
      have s8 "go (fetch h (q + 32)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) 0 (r 1 + 1)) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (q + 32) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T) = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) 0 (r 1 + 1)) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (r 30) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v 0) T)" { rewrite [f32, go_def, r30] }
      have q0 "!h1. (Q:num -> (num -> num) -> elog -> bool) (r 1 + 1) h1 (eapp Enil (elog_of t0))" { apply qq "Enil" "0" "r 1 + 1"
          { simp [sys_only_def] }
          { unfold [pel_stderr_write_ensures_def, sview_def, scount_def]; simp [gwrote_nil, gread_nil, kseq_nil, kcount_nil, wcount_def, ecount_def]; conjs >> { arith | { intro; arith } } } }
      have ea "eapp Enil (elog_of t0) = elog_of t0" { rewrite [eapp_def] }
      unfold_at q0 [ea]
      rewrite [e20]
      apply ends_le "3 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s5]
      apply ends_le "2 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s6]
      apply ends_le "1 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s7]
      apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s8]
      apply ends_rule1; simp [mpc_def, regs_def, memory_def]
      conjs >> { { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        have a "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) 0 (r 1 + 1) y = (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) y" { have b1 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) 0 (r 1 + 1) y = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v y" { apply update_same; arith }; have b2 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v y = (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) y" { apply update_same; arith }; rewrite [b1, b2] }
        rewrite [a]; apply kk; conjs >> { intro; arith } }
      | { have v0 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 2) 8 64) 0 v) 0 (r 1 + 1) 0 = r 1 + 1" { simp [UPDATE_def] }; rewrite [v0]; apply q0 }
      | assumption } } } } } } } } } } } } } } } } }
    }
  apply ends_le "8 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s1]
  apply ends_le "7 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s2]
  apply ends_le "6 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s3]
  apply ends_le "5 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s4]
  apply ends_le "4 + 1" >> { arith | { apply tsys_out
  conjs >> assumption } } } } } } } } } } } } } } } } } }
qed

theorem pel_stderr_write_contract: !m0 lo hi q n. placed pel_stderr_write_code m0 q /\ lo <= q /\ q + pel_stderr_write_size <= hi /\ hi < WORD ==>
  meets2_any tlog (sys_conv lo hi m0) n pel_stderr_write_writes pel_stderr_write_allowed pel_stderr_write_spec q
proof
  intro
  have sz "q + 36 <= hi" { have a "q + pel_stderr_write_size <= hi" { assumption }; unfold_at a [pel_stderr_write_size_def]; assumption }
  unfold [meets2_any_def, sys_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have mm "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have b "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at b [se, memory_def]; assumption }
  have fn "fine x0 x4" { have b "fine (regs s) (memory s)" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zz "pel_stderr_write_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { have b "pel_stderr_write_spec (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zc "pel_stderr_write_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { assumption }
  unfold_at zz [pel_stderr_write_spec_def]
  have te "t = elog_of t0" { assumption }
  have pl "placed pel_stderr_write_code x4 q" { apply placed_same "pel_stderr_write_code" "m0" "x4" "lo" "hi" "q" >> { assumption | arith | { rewrite [pel_stderr_write_sized, pel_stderr_write_size_def]; arith } } }
  rewrite [se, regs_def, memory_def, pq, te]
  exists "9 + 1"
  apply ends_weak "tlog R W" "pel_stderr_write_allowed x0 x4 (elog_of t0)" "pel_stderr_write_allowed x0 x4 (elog_of t0)" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~pel_stderr_write_writes x0 p ==> memory u p = x4 p)"
  { intro; assumption }
  { intro_as "v" "t1"; intro
    have fr "!p. ~pel_stderr_write_writes x0 p ==> memory v p = x4 p" { assumption }
    conjs >> { assumption | { intro; apply fr; assumption } } }
  { apply stderr_write_run "R" "W" "x0" "x1" "x2" "q" "x4" "t0" "lo" "hi" "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "Q" "x5" "x6" >> { assumption | arith | { unfold_at zc [te]; assumption } } }
qed
