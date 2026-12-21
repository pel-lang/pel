define pel_fd_read_code = Cons (Movz 8 63) (Cons Undefined (Cons (Cmp 2 0) (Cons (Bhs 8) (Cons (Addi 0 2 1) (Cons Ret Nil)))));

theorem fd_read_at: !h q. placed pel_fd_read_code h q ==>
  fetch h q = Movz 8 63 /\ ~svc h q /\ svc h (q + 4) /\ fetch h (q + 8) = Cmp 2 0 /\ ~svc h (q + 8) /\ fetch h (q + 12) = Bhs 8 /\ ~svc h (q + 12) /\ fetch h (q + 16) = Addi 0 2 1 /\ ~svc h (q + 16) /\ fetch h (q + 20) = Ret /\ ~svc h (q + 20)
proof
  intro
  have e8 "q + 4 + 4 = q + 8" { arith }
  have e12 "q + 8 + 4 = q + 12" { arith }
  have e16 "q + 12 + 4 = q + 16" { arith }
  have e20 "q + 16 + 4 = q + 20" { arith }
  unfold_at h1 [pel_fd_read_code_def, placed_def]
  simp_at h1 []
  simp_at h2 [e8, e12, e16, e20]
  simp_at h3 [e8, e12, e16, e20]
  simp_at h4 [e8, e12, e16, e20]
  simp_at h5 [e8, e12, e16, e20]
  simp_at h6 [e8, e12, e16, e20]
  conjs >> assumption
qed

theorem fd_read_run: !R W r z c q h t0 lo hi U V Q nf vf.
  placed pel_fd_read_code h q /\ lo <= q /\ q + 24 <= hi /\ hi < WORD /\ untouched W lo hi /\ fine r h /\
  pel_fd_read_spec U V r h (elog_of t0) Q /\ (!i. i < r 2 ==> W (r 1 + i)) ==>
  ends (tlog R W) (pel_fd_read_allowed r h (elog_of t0)) (5 + 1)
    (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_read_writes r p ==> memory u p = h p))
    (Mach r z c q h nf vf) (elog_of t0)
proof
  intro
  have pl "placed pel_fd_read_code h q" { assumption }
  have at "fetch h q = Movz 8 63 /\ ~svc h q /\ svc h (q + 4) /\ fetch h (q + 8) = Cmp 2 0 /\ ~svc h (q + 8) /\ fetch h (q + 12) = Bhs 8 /\ ~svc h (q + 12) /\ fetch h (q + 16) = Addi 0 2 1 /\ ~svc h (q + 16) /\ fetch h (q + 20) = Ret /\ ~svc h (q + 20)" { apply fd_read_at; assumption }
  cases at
  have f0 "fetch h q = Movz 8 63" { assumption }
  have fn "fine r h" { assumption }
  unfold_at fn [fine_def]
  have wd "!y. (r:num -> num) y < WORD" { assumption }
  have hb "!x. (h:num -> num) x < 256" { assumption }
  have ut "untouched W lo hi" { assumption }
  have uu "!x. lo <= x /\ x < hi ==> ~W x" { unfold_at ut [untouched_def]; assumption }
  have bw "!i. i < r 2 ==> W (r 1 + i)" { assumption }
  have sp "pel_fd_read_spec U V r h (elog_of t0) Q" { assumption }
  unfold_at sp [pel_fd_read_spec_def, pel_fd_read_call_def, contract_sys_def, reads_def]
  have ln "sq_len s_buf = r 2" { assumption }
  clear h22
  have rq "pel_fd_read_requires (r 0) s_buf" { assumption }
  unfold_at rq [pel_fd_read_requires_def]
  have big "sq_len s_buf <= 1048576" { assumption }
  have fz "~(r 0 = 0)" { assumption }
  have rd "!i. i < r 2 ==> U (r 1 + i) /\ h (r 1 + i) = sq_at s_buf i" { assumption }
  have qq "!e w v. sys_only e /\ pel_fd_read_ensures (r 0) s_buf w v (gread e) (ecount e) (gwrote e) (wcount e) (sview e) (scount e) (zview e) (zcount e) (elog_of t0) e ==> (!h1. sq_len w = r 2 /\ (!i. i < r 2 ==> h1 (r 1 + i) = sq_at w i) ==> (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp e (elog_of t0)))" { assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have w5 "WADD (q + 8) 4 = q + 12" { apply wadd_small >> arith }
  have w6 "WADD (q + 12) 4 = q + 16" { apply wadd_small >> arith }
  have w7 "WADD (q + 12) 8 = q + 20" { apply wadd_small >> arith }
  have w8 "WADD (q + 16) 4 = q + 20" { apply wadd_small >> arith }
  have e20 "q + 4 + 4 = q + 8" { arith }
  have k8 "(UPDATE r 8 63) 8 = 63" { simp [UPDATE_def] }
  have k0 "(UPDATE r 8 63) 0 = r 0" { simp [UPDATE_def] }
  have k1 "(UPDATE r 8 63) 1 = r 1" { simp [UPDATE_def] }
  have k2 "(UPDATE r 8 63) 2 = r 2" { simp [UPDATE_def] }
  have kz "~((UPDATE r 8 63) 0 = 0)" { rewrite [k0]; assumption }
  have kk "!y. ~(y = 8) ==> (UPDATE r 8 63) y = r y" { intro; simp [UPDATE_def]; simp [h1] }
  have ne0 "~(16 * r 0 + 3 = 0)" { arith }
  have ne1 "~(16 * r 0 + 3 = 1)" { arith }
  have g0 "pel_fd_read_allowed r h (elog_of t0) (elog_of t0)" { unfold [pel_fd_read_allowed_def, pel_fd_read_may_def]; apply sys_any_refl }
  have s1 "go (fetch h q) R W r z c q h nf vf = Mach (UPDATE r 8 63) z c (q + 4) h nf vf" { rewrite [f0, go_def, w1] }
  have rr "!n b. n <= (UPDATE r 8 63) 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W ((UPDATE r 8 63) 1 + i)) ==> ends (tlog R W) (pel_fd_read_allowed r h (elog_of t0)) 4 (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_read_writes r p ==> memory u p = h p)) (Mach (UPDATE (UPDATE r 8 63) 0 n) z c (q + 4 + 4) (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) nf vf) (elog_of (Sys (16 * (UPDATE r 8 63) 0) n b t0))" { intro
      have nl "n <= r 2" { have a "n <= (UPDATE r 8 63) 2" { assumption }; unfold_at a [k2]; assumption }
      have wn "!i. i < n ==> W ((UPDATE r 8 63) 1 + i)" { assumption }
      have same "!x. q <= x /\ x < q + 24 ==> (if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) = h x" { intro; rewrite [k1]
          cases "r 1 <= x /\ x < r 1 + n"
          { have d "x = r 1 + DIFF x (r 1)" { apply diff_spec; arith }
            have w "W (r 1 + DIFF x (r 1))" { have a "W ((UPDATE r 8 63) 1 + DIFF x (r 1))" { apply wn; arith }; unfold_at a [k1]; assumption }
            have e2 "r 1 + DIFF x (r 1) = x" { arith }
            unfold_at w [e2]
            have nw "~W x" { apply uu >> arith }
            absurd }
          { have no "~(r 1 <= x /\ x < r 1 + n)" { assumption }; rewrite [no, cond_false] } }
      have pl2 "placed pel_fd_read_code (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) q" { apply placed_same "pel_fd_read_code" "h" "\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x" "q" "q + 24" "q" >> { assumption | arith | { rewrite [pel_fd_read_sized, pel_fd_read_size_def]; arith } } }
      have at2 "fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) q = Movz 8 63 /\ ~svc (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) q /\ svc (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 4) /\ fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 8) = Cmp 2 0 /\ ~svc (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 8) /\ fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 12) = Bhs 8 /\ ~svc (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 12) /\ fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 16) = Addi 0 2 1 /\ ~svc (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 16) /\ fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 20) = Ret /\ ~svc (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 20)" { apply fd_read_at; assumption }
      cases at2
      have g20 "fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 8) = Cmp 2 0" { assumption }
      have g24 "fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 12) = Bhs 8" { assumption }
      have g32 "fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 20) = Ret" { assumption }
      have cc "UPDATE (UPDATE r 8 63) 0 n 0 <= UPDATE (UPDATE r 8 63) 0 n 2" { simp [UPDATE_def]; assumption }
      have s5 "go (fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 8)) R W (UPDATE (UPDATE r 8 63) 0 n) z c (q + 8) (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) nf vf = Mach (UPDATE (UPDATE r 8 63) 0 n) (UPDATE (UPDATE r 8 63) 0 n 2 = UPDATE (UPDATE r 8 63) 0 n 0) (UPDATE (UPDATE r 8 63) 0 n 0 <= UPDATE (UPDATE r 8 63) 0 n 2) (q + 12) (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 n 2) (UPDATE (UPDATE r 8 63) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 n 2) (UPDATE (UPDATE r 8 63) 0 n 0) T)" { rewrite [g20, go_def, w5] }
      have s6 "go (fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 12)) R W (UPDATE (UPDATE r 8 63) 0 n) (UPDATE (UPDATE r 8 63) 0 n 2 = UPDATE (UPDATE r 8 63) 0 n 0) (UPDATE (UPDATE r 8 63) 0 n 0 <= UPDATE (UPDATE r 8 63) 0 n 2) (q + 12) (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 n 2) (UPDATE (UPDATE r 8 63) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 n 2) (UPDATE (UPDATE r 8 63) 0 n 0) T) = Mach (UPDATE (UPDATE r 8 63) 0 n) (UPDATE (UPDATE r 8 63) 0 n 2 = UPDATE (UPDATE r 8 63) 0 n 0) (UPDATE (UPDATE r 8 63) 0 n 0 <= UPDATE (UPDATE r 8 63) 0 n 2) (q + 20) (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 n 2) (UPDATE (UPDATE r 8 63) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 n 2) (UPDATE (UPDATE r 8 63) 0 n 0) T)" { rewrite [g24, go_def]; rewrite [cc, cond_true, w7] }
      have r30 "UPDATE (UPDATE r 8 63) 0 n 30 = r 30" { simp [UPDATE_def] }
      have s7 "go (fetch (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (q + 20)) R W (UPDATE (UPDATE r 8 63) 0 n) (UPDATE (UPDATE r 8 63) 0 n 2 = UPDATE (UPDATE r 8 63) 0 n 0) (UPDATE (UPDATE r 8 63) 0 n 0 <= UPDATE (UPDATE r 8 63) 0 n 2) (q + 20) (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 n 2) (UPDATE (UPDATE r 8 63) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 n 2) (UPDATE (UPDATE r 8 63) 0 n 0) T) = Mach (UPDATE (UPDATE r 8 63) 0 n) (UPDATE (UPDATE r 8 63) 0 n 2 = UPDATE (UPDATE r 8 63) 0 n 0) (UPDATE (UPDATE r 8 63) 0 n 0 <= UPDATE (UPDATE r 8 63) 0 n 2) (r 30) (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 n 2) (UPDATE (UPDATE r 8 63) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 n 2) (UPDATE (UPDATE r 8 63) 0 n 0) T)" { rewrite [g32, go_def, r30] }
      have sy "elog_of (Sys (16 * (UPDATE r 8 63) 0) n b t0) = Ev (16 * r 0 + 3) n b (elog_of t0)" { rewrite [k0, elog_of_def] }
      have gr "pel_fd_read_allowed r h (elog_of t0) (Ev (16 * r 0 + 3) n b (elog_of t0))" { unfold [pel_fd_read_allowed_def, pel_fd_read_may_def]; apply sys_put; arith }
      have qn "(Q:num -> (num -> num) -> elog -> bool) n (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (eapp (Ev (16 * r 0 + 3) n b Enil) (elog_of t0))" { apply qq "(Ev (16 * r 0 + 3) n b Enil)" "sq_of (r 2) (\i. (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (r 1 + i))" "n"
            { simp [sys_only_def]; arith }
            { have go1 "sq_len (kseq (16 * r 0 + 3) (Ev (16 * r 0 + 3) n b Enil)) = n /\ (!i. i < n ==> sq_at (kseq (16 * r 0 + 3) (Ev (16 * r 0 + 3) n b Enil)) i = b i)" { apply kseq_one }
              cases go1
              have gl "sq_len (kseq (16 * r 0 + 3) (Ev (16 * r 0 + 3) n b Enil)) = n" { assumption }
              have ga "!i. i < n ==> sq_at (kseq (16 * r 0 + 3) (Ev (16 * r 0 + 3) n b Enil)) i = b i" { assumption }
              have kc "kcount (16 * r 0 + 3) (Ev (16 * r 0 + 3) n b Enil) = 1" { simp [kcount_eq] }
              have wc "wcount (Ev (16 * r 0 + 3) n b Enil) = 0" { rewrite [wcount_k]; simp [kcount_eq, ne1] }
              have wl "sq_len (gwrote (Ev (16 * r 0 + 3) n b Enil)) = 0" { rewrite [gwrote_len, wlen_k]; simp [klen_eq, ne1] }
              have ec "ecount (Ev (16 * r 0 + 3) n b Enil) = 0" { rewrite [ecount_k]; simp [kcount_eq, ne0] }
              have el "sq_len (gread (Ev (16 * r 0 + 3) n b Enil)) = 0" { rewrite [gread_len, elen_k]; simp [klen_eq, ne0] }
              unfold [pel_fd_read_ensures_def, sview_def, scount_def]; rewrite [gl, kc, wc, wl, ec, el]; conjs
              { rewrite [ln]; assumption }
              { simp }
              { simp }
              { intro; have ii "v_j < n" { arith }; have il "v_j < r 2" { arith }
                have a "sq_at (kseq (16 * r 0 + 3) (Ev (16 * r 0 + 3) n b Enil)) v_j = b v_j" { apply ga; assumption }
                rewrite [a, k1]; simp [sq_at_of_if, il]
                have in "r 1 <= r 1 + v_j /\ r 1 + v_j < r 1 + n" { split >> arith }
                simp [in, diff_add] }
              { intro; have il "v_j < r 2" { arith }
                have no "~(r 1 <= r 1 + v_j /\ r 1 + v_j < r 1 + n)" { arith }
                have a "U (r 1 + v_j) /\ h (r 1 + v_j) = sq_at s_buf v_j" { apply rd; assumption }
                cases a
                rewrite [k1]; simp [sq_at_of_if, il, no]; assumption }
              { auto } { auto } { auto } { auto } { auto }
              { intro; have ne "~(16 * r 0 + 3 = pel_k)" { arith }; simp [kcount_eq, ne] } }
            { simp [sq_len_of] }
            { intro; simp [sq_at_of_if]; simp [h1] } }
      have ea "eapp (Ev (16 * r 0 + 3) n b Enil) (elog_of t0) = Ev (16 * r 0 + 3) n b (elog_of t0)" { rewrite [eapp_def] }
      unfold_at qn [ea]
      have gr2 "pel_fd_read_allowed r h (elog_of t0) (elog_of (Sys (16 * (UPDATE r 8 63) 0) n b t0))" { rewrite [sy]; assumption }
      have qn2 "(Q:num -> (num -> num) -> elog -> bool) n (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (elog_of (Sys (16 * (UPDATE r 8 63) 0) n b t0))" { rewrite [sy]; assumption }
      rewrite [e20]
      apply ends_le "2 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s5]
      apply ends_le "1 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s6]
      apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s7]
      apply ends_rule1; simp [mpc_def, regs_def, memory_def]
      conjs >> { { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        have a "UPDATE (UPDATE r 8 63) 0 n y = (UPDATE r 8 63) y" { apply update_same; arith }
        rewrite [a]; apply kk; arith }
      | { have q4 "(Q:num -> (num -> num) -> elog -> bool) n (\x. if (UPDATE r 8 63) 1 <= x /\ x < (UPDATE r 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE r 8 63) 1)) else h x) (Ev (16 * r 0 + 3) n b (elog_of t0))" { assumption }; simp_at q4 [UPDATE_def]; assumption }
      | { intro1; intro
        cases "r 1 <= p /\ p < r 1 + n"
        { have wr "pel_fd_read_writes r p" { unfold [pel_fd_read_writes_def]; apply owned_take "UPDATE (\y. Dead) 1 Unique" "lens r" "r" "1" "p" >> { simp [UPDATE_def] | { simp [lens_def]; arith } | arith } }
          absurd }
        { have no "~(r 1 <= p /\ p < r 1 + n)" { assumption }; rewrite [k1, no, cond_false] } } } } } } } } } } } } } } } }
  have ee "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) (pel_fd_read_allowed r h (elog_of t0)) 4 (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_read_writes r p ==> memory u p = h p)) (Mach (UPDATE (UPDATE r 8 63) 0 v) z c (q + 4 + 4) h nf vf) (elog_of t0)" { intro
      have f20 "fetch h (q + 8) = Cmp 2 0" { assumption }
      have f24 "fetch h (q + 12) = Bhs 8" { assumption }
      have f28 "fetch h (q + 16) = Addi 0 2 1" { assumption }
      have f32 "fetch h (q + 20) = Ret" { assumption }
      have nc "~(UPDATE (UPDATE r 8 63) 0 v 0 <= UPDATE (UPDATE r 8 63) 0 v 2)" { simp [UPDATE_def]; have l "r 2 <= 1048576" { have a "sq_len s_buf <= 1048576" { assumption }; unfold_at a [ln]; assumption }; arith [WORD_def] }
      have s5 "go (fetch h (q + 8)) R W (UPDATE (UPDATE r 8 63) 0 v) z c (q + 8) h nf vf = Mach (UPDATE (UPDATE r 8 63) 0 v) (UPDATE (UPDATE r 8 63) 0 v 2 = UPDATE (UPDATE r 8 63) 0 v 0) (UPDATE (UPDATE r 8 63) 0 v 0 <= UPDATE (UPDATE r 8 63) 0 v 2) (q + 12) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T)" { rewrite [f20, go_def, w5] }
      have s6 "go (fetch h (q + 12)) R W (UPDATE (UPDATE r 8 63) 0 v) (UPDATE (UPDATE r 8 63) 0 v 2 = UPDATE (UPDATE r 8 63) 0 v 0) (UPDATE (UPDATE r 8 63) 0 v 0 <= UPDATE (UPDATE r 8 63) 0 v 2) (q + 12) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T) = Mach (UPDATE (UPDATE r 8 63) 0 v) (UPDATE (UPDATE r 8 63) 0 v 2 = UPDATE (UPDATE r 8 63) 0 v 0) (UPDATE (UPDATE r 8 63) 0 v 0 <= UPDATE (UPDATE r 8 63) 0 v 2) (q + 16) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T)" { rewrite [f24, go_def]; rewrite [nc, cond_false, w6] }
      have len "UPDATE (UPDATE r 8 63) 0 v 2 = r 2" { simp [UPDATE_def] }
      have add "WADD (r 2) 1 = r 2 + 1" { apply wadd_small; unfold [WORD_def]; arith }
      have s7 "go (fetch h (q + 16)) R W (UPDATE (UPDATE r 8 63) 0 v) (UPDATE (UPDATE r 8 63) 0 v 2 = UPDATE (UPDATE r 8 63) 0 v 0) (UPDATE (UPDATE r 8 63) 0 v 0 <= UPDATE (UPDATE r 8 63) 0 v 2) (q + 16) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T) = Mach (UPDATE (UPDATE (UPDATE r 8 63) 0 v) 0 (r 2 + 1)) (UPDATE (UPDATE r 8 63) 0 v 2 = UPDATE (UPDATE r 8 63) 0 v 0) (UPDATE (UPDATE r 8 63) 0 v 0 <= UPDATE (UPDATE r 8 63) 0 v 2) (q + 20) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T)" { rewrite [f28, go_def, w8, len, add] }
      have r30 "UPDATE (UPDATE (UPDATE r 8 63) 0 v) 0 (r 2 + 1) 30 = r 30" { simp [UPDATE_def] }
      have s8 "go (fetch h (q + 20)) R W (UPDATE (UPDATE (UPDATE r 8 63) 0 v) 0 (r 2 + 1)) (UPDATE (UPDATE r 8 63) 0 v 2 = UPDATE (UPDATE r 8 63) 0 v 0) (UPDATE (UPDATE r 8 63) 0 v 0 <= UPDATE (UPDATE r 8 63) 0 v 2) (q + 20) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T) = Mach (UPDATE (UPDATE (UPDATE r 8 63) 0 v) 0 (r 2 + 1)) (UPDATE (UPDATE r 8 63) 0 v 2 = UPDATE (UPDATE r 8 63) 0 v 0) (UPDATE (UPDATE r 8 63) 0 v 0 <= UPDATE (UPDATE r 8 63) 0 v 2) (r 30) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE r 8 63) 0 v 2) (UPDATE (UPDATE r 8 63) 0 v 0) T)" { rewrite [f32, go_def, r30] }
      have q0 "(Q:num -> (num -> num) -> elog -> bool) (r 2 + 1) h (eapp Enil (elog_of t0))" { apply qq "Enil" "s_buf" "r 2 + 1"
          { simp [sys_only_def] }
          { unfold [pel_fd_read_ensures_def, sview_def, scount_def]; simp [gwrote_nil, gread_nil, kseq_nil, kcount_nil, wcount_def, ecount_def]; conjs >> { arith | { intro; arith } } }
          { assumption }
          { intro; have a "U (r 1 + i) /\ h (r 1 + i) = sq_at s_buf i" { apply rd; assumption }; cases a; assumption } }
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
        have a "UPDATE (UPDATE (UPDATE r 8 63) 0 v) 0 (r 2 + 1) y = (UPDATE r 8 63) y" { have b1 "UPDATE (UPDATE (UPDATE r 8 63) 0 v) 0 (r 2 + 1) y = UPDATE (UPDATE r 8 63) 0 v y" { apply update_same; arith }; have b2 "UPDATE (UPDATE r 8 63) 0 v y = (UPDATE r 8 63) y" { apply update_same; arith }; rewrite [b1, b2] }
        rewrite [a]; apply kk; arith }
      | { have v0 "UPDATE (UPDATE (UPDATE r 8 63) 0 v) 0 (r 2 + 1) 0 = r 2 + 1" { simp [UPDATE_def] }; rewrite [v0]; assumption }
      | assumption } } } } } } } } } } } } } } } } }
    }
  apply ends_le "5 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s1]
  apply ends_le "4 + 1" >> { arith | { apply tsys_in
  conjs >> assumption } } } } } }
qed

theorem pel_fd_read_contract: !m0 lo hi q n. placed pel_fd_read_code m0 q /\ lo <= q /\ q + pel_fd_read_size <= hi /\ hi < WORD ==>
  meets2_any tlog (sys_conv lo hi m0) n pel_fd_read_writes pel_fd_read_allowed pel_fd_read_spec q
proof
  intro
  have sz "q + 24 <= hi" { have a "q + pel_fd_read_size <= hi" { assumption }; unfold_at a [pel_fd_read_size_def]; assumption }
  unfold [meets2_any_def, sys_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have mm "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have b "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at b [se, memory_def]; assumption }
  have fn "fine x0 x4" { have b "fine (regs s) (memory s)" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zz "pel_fd_read_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { have b "pel_fd_read_spec (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zc "pel_fd_read_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { assumption }
  unfold_at zz [pel_fd_read_spec_def]
  have te "t = elog_of t0" { assumption }
  have vv "!i. i < x0 2 ==> W (x0 1 + i) /\ ~(x0 31 <= x0 1 + i + n /\ x0 1 + i < x0 31)" { assumption }
  have pl "placed pel_fd_read_code x4 q" { apply placed_same "pel_fd_read_code" "m0" "x4" "lo" "hi" "q" >> { assumption | arith | { rewrite [pel_fd_read_sized, pel_fd_read_size_def]; arith } } }
  rewrite [se, regs_def, memory_def, pq, te]
  exists "5 + 1"
  apply ends_weak "tlog R W" "pel_fd_read_allowed x0 x4 (elog_of t0)" "pel_fd_read_allowed x0 x4 (elog_of t0)" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~pel_fd_read_writes x0 p ==> memory u p = x4 p)"
  { intro; assumption }
  { intro_as "v" "t1"; intro
    have fr "!p. ~pel_fd_read_writes x0 p ==> memory v p = x4 p" { assumption }
    conjs >> { assumption | { intro; apply fr; assumption } } }
  { apply fd_read_run "R" "W" "x0" "x1" "x2" "q" "x4" "t0" "lo" "hi" "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "Q" "x5" "x6" >> { assumption | arith | { unfold_at zc [te]; assumption } | { intro; use vv "i"; assumption } } }
qed
