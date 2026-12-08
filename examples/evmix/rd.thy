define pel_rd_code = Cons (Mov 0 2) (Cons (Mov 1 3) (Cons (Branch 4) Nil));

theorem stack_less: !R W r n. stack R W r (n + 96 + 16) ==> stack R W r n
proof
  intro; have a "stack R W r (n + 96 + 16)" { assumption }; unfold_at a [stack_def]
  unfold [stack_def]; conjs >> { assumption | arith | { intro; apply h4 >> arith } }
qed

theorem fill_writes_in: !r p. pel_fill_writes r p ==> r 0 <= p /\ p < r 0 + r 1
proof
  intro1; intro1; intro
  have w "pel_fill_writes r p" { assumption }
  unfold_at w [pel_fill_writes_def, owned_def]
  have xu "x = 0" { apply only_one; assumption }
  have il "i < r 1" { have t "i < lens r x" { assumption }; simp_at t [lens_def, xu]; assumption }
  have qe "p = r x + i" { assumption }
  rewrite [qe, xu]; split >> arith
qed

theorem pel_rd_contract: !m0 lo hi q n. placed pel_rd_code m0 q /\ lo <= q /\ q + pel_rd_size <= hi /\ hi < WORD /\
  meets2 tlog (sys_conv lo hi m0) n pel_fill_writes anyl pel_fill_spec (q + pel_rd_size) ==>
  meets2 tlog (sys_conv lo hi m0) (n + 96 + 16) pel_rd_writes anyl pel_rd_spec q
proof
  intro
  have sz "q + 12 <= hi" { have a "q + pel_rd_size <= hi" { assumption }; unfold_at a [pel_rd_size_def]; assumption }
  have fm "meets2 tlog (sys_conv lo hi m0) n pel_fill_writes anyl pel_fill_spec (q + 12)" { have a "meets2 tlog (sys_conv lo hi m0) n pel_fill_writes anyl pel_fill_spec (q + pel_rd_size)" { assumption }; unfold_at a [pel_rd_size_def]; assumption }
  unfold [meets2_def, sys_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have mm "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have b "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at b [se, memory_def]; assumption }
  have fn "fine x0 x4" { have b "fine (regs s) (memory s)" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have wd "!y. (x0:num -> num) y < WORD" { unfold_at fn [fine_def]; assumption }
  have st "stack R W x0 (n + 96 + 16)" { have b "stack R W (regs s) (n + 96 + 16)" { assumption }; unfold_at b [se, regs_def]; assumption }
  have ut "untouched W lo hi" { assumption }
  have zz "pel_rd_spec (\p. R p /\ ~(x0 31 <= p + (n + 96 + 16) /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + (n + 96 + 16) /\ p < x0 31)) x0 x4 t Q" { have b "pel_rd_spec (\p. R p /\ ~(regs s 31 <= p + (n + 96 + 16) /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + (n + 96 + 16) /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  unfold_at zz [pel_rd_spec_def, pel_rd_call_def, contract_ev_def, reads_def]
  have te "t = elog_of t0" { assumption }
  have pl "placed pel_rd_code x4 q" { apply placed_same "pel_rd_code" "m0" "x4" "lo" "hi" "q" >> { assumption | arith | { rewrite [pel_rd_sized, pel_rd_size_def]; arith } } }
  have pl2 "placed pel_rd_code x4 q" { assumption }
  unfold_at pl2 [pel_rd_code_def, placed_def]
  have e8 "q + 4 + 4 = q + 8" { arith }
  simp_at h27 [e8]
  simp_at h26 []
  simp_at h28 [e8]
  have i0 "fetch x4 q = Mov 0 2" { assumption }
  have i1 "fetch x4 (q + 4) = Mov 1 3" { assumption }
  have i2 "fetch x4 (q + 8) = Branch 4" { assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small >> arith }
  have w3 "WADD (q + 8) 4 = q + 12" { apply wadd_small >> arith }
  have ra0 "(UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) 0 = x0 2" { simp [UPDATE_def] }
  have ra1 "(UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) 1 = x0 3" { simp [UPDATE_def] }
  have rak "!y. ~(y = 0) /\ ~(y = 1) ==> (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) y = x0 y" { intro; simp [UPDATE_def]; simp [h1, h2] }
  have ra31 "(UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) 31 = x0 31" { apply rak >> arith }
  have ra30 "(UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) 30 = x0 30" { apply rak >> arith }
  have s1 "go (fetch x4 q) R W x0 x1 x2 q x4 x5 x6 = Mach (UPDATE x0 0 (x0 2)) x1 x2 (q + 4) x4 x5 x6" { rewrite [i0, go_def, w1] }
  have s2 "go (fetch x4 (q + 4)) R W (UPDATE x0 0 (x0 2)) x1 x2 (q + 4) x4 x5 x6 = Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 8) x4 x5 x6" { rewrite [i1, go_def, w2] }
  have s3 "go (fetch x4 (q + 8)) R W (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 8) x4 x5 x6 = Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6" { rewrite [i2, go_def, w3] }
  have en "c_enter (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6) (q + 12)" { simp [sys_conv_parts, mpc_def, regs_def, memory_def]; conjs >> { assumption |
      { apply fine_update >> { { simp [UPDATE_def]; apply wd } | { apply fine_update >> { apply wd | assumption } } } } } }
  have sn "stack R W (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) n" { apply stack_same "x0" >> { { apply stack_less "R" "W" "x0" "n"; assumption } | assumption } }
  have rm "c_room (sys_conv lo hi m0) R W (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6) n" { simp [sys_conv_parts, regs_def] }
  have zf "pel_fill_spec (\p. R p /\ ~c_own (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6) n p) (\p. W p /\ ~c_own (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6) n p) (c_args (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6)) (elog_of t0) (Q:num -> (num -> num) -> elog -> bool)" { simp [sys_conv_parts, regs_def, memory_def]
    unfold [pel_fill_spec_def, pel_fill_call_def, contract_ev_def, reads_def]
    split { exists "t0"; simp } { exists "s_out"; rewrite [ra0, ra1]; conjs
      { assumption }
      { assumption }
      { intro; have a "(R (x0 2 + i) /\ ~(x0 31 <= x0 2 + i + (n + 96 + 16) /\ x0 2 + i < x0 31)) /\ x4 (x0 2 + i) = sq_at s_out i" { apply h20; assumption }
        cases a; conjs >> { assumption | { intro; have c1 "x0 31 <= x0 2 + i + (n + 96 + 16) /\ x0 2 + i < x0 31" { split >> arith }; absurd } } }
      { assumption }
      { intro; have a "W (x0 2 + i) /\ ~(x0 31 <= x0 2 + i + (n + 96 + 16) /\ x0 2 + i < x0 31)" { apply h22; assumption }
        cases a; conjs >> { assumption | { intro; have c1 "x0 31 <= x0 2 + i + (n + 96 + 16) /\ x0 2 + i < x0 31" { split >> arith }; absurd } } }
      { have rq "pel_rd_requires s_input s_out" { assumption }; unfold_at rq [pel_rd_requires_def]; unfold [pel_fill_requires_def]; assumption }
      { intro
        have fe "pel_fill_ensures s_out w v (gread e)" { assumption }
        unfold_at fe [pel_fill_ensures_def]
        have tt "elog_of t0 = t" { rewrite [te] }
        rewrite [tt]
        apply h25 "e" "w" "v" >> { assumption | { unfold [pel_rd_ensures_def]; conjs >> assumption } } } } }
  have fa "evs (tlog R W) (anyl (c_args (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6)) (c_mem (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6)) (elog_of t0)) (\u t1. c_leave (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6) u /\ (Q:num -> (num -> num) -> elog -> bool) (c_result (sys_conv lo hi m0) u) (c_mem (sys_conv lo hi m0) u) t1 /\ (!p1. ~c_own (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6) n p1 /\ ~pel_fill_writes (c_args (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6)) p1 ==> c_mem (sys_conv lo hi m0) u p1 = c_mem (sys_conv lo hi m0) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6) p1)) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6) (elog_of t0)" { apply meets2_at "tlog" "sys_conv lo hi m0" "n" "pel_fill_writes" "anyl" "pel_fill_spec" "q + 12" "R" "W" "Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6" "elog_of t0" "Q" >> assumption }
  simp_at fa [sys_conv_parts, regs_def, memory_def, ra30, ra31]
  have f2 "evs (tlog R W) (anyl (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x4 (elog_of t0)) (\u t1. (mpc u = x0 30 /\ abi (regs u) (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3))) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p1. ~(x0 31 <= p1 + n /\ p1 < x0 31) /\ ~pel_fill_writes (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) p1 ==> memory u p1 = x4 p1)) (Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6) (elog_of t0)" { assumption }
  have g0 "anyl x0 x4 (elog_of t0) (elog_of t0)" { simp [anyl_def] }
  rewrite [se, regs_def, memory_def, pq, te]
  apply evs_seq "tlog R W" "anyl x0 x4 (elog_of t0)" "\s1 t1. s1 = Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6 /\ t1 = elog_of t0"
  { apply ends_evs "tlog R W" "anyl x0 x4 (elog_of t0)" "\s1 t1. s1 = Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6 /\ t1 = elog_of t0" "3"
    apply ends_le "2 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s1]
    apply ends_le "1 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s2]
    apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s3]
    apply ends_rule1; simp } } } } } } } } } } } } }
  { intro_as "s1" "t1"; intro
    have ss "s1 = Mach (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x1 x2 (q + 12) x4 x5 x6" { assumption }
    have tt "t1 = elog_of t0" { assumption }
    rewrite [ss, tt]
    apply evs_weak "tlog R W" "anyl (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) x4 (elog_of t0)" "anyl x0 x4 (elog_of t0)" "\u t1. (mpc u = x0 30 /\ abi (regs u) (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3))) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p1. ~(x0 31 <= p1 + n /\ p1 < x0 31) /\ ~pel_fill_writes (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) p1 ==> memory u p1 = x4 p1)" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~(x0 31 <= p + (n + 96 + 16) /\ p < x0 31) /\ ~pel_rd_writes x0 p ==> memory u p = x4 p)"
    { intro; simp [anyl_def] }
    { intro_as "u" "e"; intro
      have fr "!p1. ~(x0 31 <= p1 + n /\ p1 < x0 31) /\ ~pel_fill_writes (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) p1 ==> memory u p1 = x4 p1" { assumption }
      have ab "abi (regs u) (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3))" { assumption }
      conjs
      { assumption }
      { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        have ab3 "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> regs u y = (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) y" { unfold_at ab [abi_def]; assumption }
        have a "regs u y = (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) y" { apply ab3; assumption }
        have b "(UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) y = x0 y" { apply rak >> arith }
        rewrite [a, b] }
      { assumption }
      { intro1; intro; apply fr
        { intro; have c1 "x0 31 <= p + (n + 96 + 16) /\ p < x0 31" { split >> arith }; absurd }
        { intro; have w "(UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) 0 <= p /\ p < (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) 0 + (UPDATE (UPDATE x0 0 (x0 2)) 1 (UPDATE x0 0 (x0 2) 3)) 1" { apply fill_writes_in; assumption }
          have mw "pel_rd_writes x0 p" { unfold [pel_rd_writes_def]; apply owned_take "UPDATE (UPDATE (\y. Dead) 2 Unique) 0 Shared" "lens x0" "x0" "2" "p" >> { simp [UPDATE_def] | { simp [lens_def]; unfold_at w [ra0, ra1]; arith } | { unfold_at w [ra0, ra1]; arith } } }
          absurd } } }
    { assumption } }
qed
