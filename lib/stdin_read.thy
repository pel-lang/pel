define pel_stdin_read_code = Cons (Mov 2 1) (Cons (Mov 1 0) (Cons (Movz 0 0) (Cons (Movz 8 63) (Cons Undefined (Cons (Cmp 2 0) (Cons (Bhs 8) (Cons (Addi 0 2 1) (Cons Ret Nil))))))));

theorem stdin_read_at: !h q. placed pel_stdin_read_code h q ==>
  fetch h q = Mov 2 1 /\ ~svc h q /\ fetch h (q + 4) = Mov 1 0 /\ ~svc h (q + 4) /\ fetch h (q + 8) = Movz 0 0 /\ ~svc h (q + 8) /\
  fetch h (q + 12) = Movz 8 63 /\ ~svc h (q + 12) /\ svc h (q + 16) /\ fetch h (q + 20) = Cmp 2 0 /\ ~svc h (q + 20) /\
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
  unfold_at h1 [pel_stdin_read_code_def, placed_def]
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

theorem stdin_read_run: !R W r z c q h t0 lo hi U V Q nf vf.
  placed pel_stdin_read_code h q /\ lo <= q /\ q + 36 <= hi /\ hi < WORD /\ untouched W lo hi /\ fine r h /\
  pel_stdin_read_spec U V r h (elog_of t0) Q /\ (!i. i < r 1 ==> W (r 0 + i)) ==>
  ends (tlog R W) (pel_stdin_read_allowed r h (elog_of t0)) (9 + 1)
    (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~pel_stdin_read_writes r p ==> memory u p = h p))
    (Mach r z c q h nf vf) (elog_of t0)
proof
  intro
  have pl "placed pel_stdin_read_code h q" { assumption }
  have at "fetch h q = Mov 2 1 /\ ~svc h q /\ fetch h (q + 4) = Mov 1 0 /\ ~svc h (q + 4) /\ fetch h (q + 8) = Movz 0 0 /\ ~svc h (q + 8) /\ fetch h (q + 12) = Movz 8 63 /\ ~svc h (q + 12) /\ svc h (q + 16) /\ fetch h (q + 20) = Cmp 2 0 /\ ~svc h (q + 20) /\ fetch h (q + 24) = Bhs 8 /\ ~svc h (q + 24) /\ fetch h (q + 28) = Addi 0 2 1 /\ ~svc h (q + 28) /\ fetch h (q + 32) = Ret /\ ~svc h (q + 32)" { apply stdin_read_at; assumption }
  cases at
  have f0 "fetch h q = Mov 2 1" { assumption }
  have f1 "fetch h (q + 4) = Mov 1 0" { assumption }
  have f2 "fetch h (q + 8) = Movz 0 0" { assumption }
  have f3 "fetch h (q + 12) = Movz 8 63" { assumption }
  have fn "fine r h" { assumption }
  unfold_at fn [fine_def]
  have wd "!y. (r:num -> num) y < WORD" { assumption }
  have hb "!x. (h:num -> num) x < 256" { assumption }
  have ut "untouched W lo hi" { assumption }
  have uu "!x. lo <= x /\ x < hi ==> ~W x" { unfold_at ut [untouched_def]; assumption }
  have bw "!i. i < r 1 ==> W (r 0 + i)" { assumption }
  have sp "pel_stdin_read_spec U V r h (elog_of t0) Q" { assumption }
  unfold_at sp [pel_stdin_read_spec_def, pel_stdin_read_call_def, contract_observed_def, reads_def]
  have ln "sq_len s_buf = r 1" { assumption }
  clear h28
  have rq "pel_stdin_read_requires s_buf" { assumption }
  unfold_at rq [pel_stdin_read_requires_def]
  have big "sq_len s_buf <= 1048576" { assumption }
  have rd "!i. i < r 1 ==> U (r 0 + i) /\ h (r 0 + i) = sq_at s_buf i" { assumption }
  have qq "!e w v. reads_only e /\ ecount e <= 1 /\ elen e <= sq_len s_buf /\ pel_stdin_read_ensures s_buf w v (gread e) (ecount e) ==> (!h1. sq_len w = r 1 /\ (!i. i < r 1 ==> h1 (r 0 + i) = sq_at w i) ==> (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp e (elog_of t0)))" { assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small >> arith }
  have w3 "WADD (q + 8) 4 = q + 12" { apply wadd_small >> arith }
  have w4 "WADD (q + 12) 4 = q + 16" { apply wadd_small >> arith }
  have w5 "WADD (q + 20) 4 = q + 24" { apply wadd_small >> arith }
  have w6 "WADD (q + 24) 4 = q + 28" { apply wadd_small >> arith }
  have w7 "WADD (q + 24) 8 = q + 32" { apply wadd_small >> arith }
  have w8 "WADD (q + 28) 4 = q + 32" { apply wadd_small >> arith }
  have e20 "q + 16 + 4 = q + 20" { arith }
  have k8 "(UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 8 = 63" { simp [UPDATE_def] }
  have k0 "(UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 = 0" { simp [UPDATE_def] }
  have k1 "(UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 = r 0" { simp [UPDATE_def] }
  have k2 "(UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 2 = r 1" { simp [UPDATE_def] }
  have kk "!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) y = r y" { intro; simp [UPDATE_def]; simp [h1, h2, h3, h4] }
  have g0 "pel_stdin_read_allowed r h (elog_of t0) (elog_of t0)" { unfold [pel_stdin_read_allowed_def, pel_stdin_read_may_def]; apply rd_ok_refl }
  have s1 "go (fetch h q) R W r z c q h nf vf = Mach (UPDATE r 2 (r 1)) z c (q + 4) h nf vf" { rewrite [f0, go_def, w1] }
  have s2 "go (fetch h (q + 4)) R W (UPDATE r 2 (r 1)) z c (q + 4) h nf vf = Mach (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) z c (q + 8) h nf vf" { rewrite [f1, go_def, w2] }
  have s3 "go (fetch h (q + 8)) R W (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) z c (q + 8) h nf vf = Mach (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) z c (q + 12) h nf vf" { rewrite [f2, go_def, w3] }
  have s4 "go (fetch h (q + 12)) R W (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) z c (q + 12) h nf vf = Mach (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) z c (q + 16) h nf vf" { rewrite [f3, go_def, w4] }
  have rr "!n b. n <= (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + i)) ==> ends (tlog R W) (pel_stdin_read_allowed r h (elog_of t0)) 4 (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_stdin_read_writes r p ==> memory u p = h p)) (Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n) z c (q + 16 + 4) (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) nf vf) (elog_of (Got n b t0))" { intro
      have nl "n <= r 1" { have a "n <= (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 2" { assumption }; unfold_at a [k2]; assumption }
      have wn "!i. i < n ==> W ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + i)" { assumption }
      have same "!x. q <= x /\ x < q + 36 ==> (if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) = h x" { intro; rewrite [k1]
          cases "r 0 <= x /\ x < r 0 + n"
          { have d "x = r 0 + DIFF x (r 0)" { apply diff_spec; arith }
            have w "W (r 0 + DIFF x (r 0))" { have a "W ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + DIFF x (r 0))" { apply wn; arith }; unfold_at a [k1]; assumption }
            have e2 "r 0 + DIFF x (r 0) = x" { arith }
            unfold_at w [e2]
            have nw "~W x" { apply uu >> arith }
            absurd }
          { have no "~(r 0 <= x /\ x < r 0 + n)" { assumption }; rewrite [no, cond_false] } }
      have pl2 "placed pel_stdin_read_code (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) q" { apply placed_same "pel_stdin_read_code" "h" "\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x" "q" "q + 36" "q" >> { assumption | arith | { rewrite [pel_stdin_read_sized, pel_stdin_read_size_def]; arith } } }
      have at2 "fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) q = Mov 2 1 /\ ~svc (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) q /\ fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 4) = Mov 1 0 /\ ~svc (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 4) /\ fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 8) = Movz 0 0 /\ ~svc (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 8) /\ fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 12) = Movz 8 63 /\ ~svc (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 12) /\ svc (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 16) /\ fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 20) = Cmp 2 0 /\ ~svc (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 20) /\ fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 24) = Bhs 8 /\ ~svc (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 24) /\ fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 28) = Addi 0 2 1 /\ ~svc (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 28) /\ fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 32) = Ret /\ ~svc (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 32)" { apply stdin_read_at; assumption }
      cases at2
      have g20 "fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 20) = Cmp 2 0" { assumption }
      have g24 "fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 24) = Bhs 8" { assumption }
      have g32 "fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 32) = Ret" { assumption }
      have cc "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2" { simp [UPDATE_def, k2]; assumption }
      have s5 "go (fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 20)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n) z c (q + 20) (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) nf vf = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (q + 24) (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) T)" { rewrite [g20, go_def, w5] }
      have s6 "go (fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 24)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (q + 24) (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) T) = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (q + 32) (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) T)" { rewrite [g24, go_def]; simp [UPDATE_def, k2, nl, w7] }
      have r30 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 30 = r 30" { have a "(UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 30 = r 30" { apply kk; conjs >> arith }; simp [UPDATE_def, a] }
      have s7 "go (fetch (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (q + 32)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (q + 32) (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) T) = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (r 30) (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n 0) T)" { rewrite [g32, go_def, r30] }
      have gr "pel_stdin_read_allowed r h (elog_of t0) (elog_of (Got n b t0))" { unfold [pel_stdin_read_allowed_def, pel_stdin_read_may_def, elog_of_def]; apply rd_ok_one; simp [sq_len_of]; split >> arith }
      have qn "(Q:num -> (num -> num) -> elog -> bool) n (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (eapp (Ev 0 n b Enil) (elog_of t0))" { apply qq "Ev 0 n b Enil" "sq_of (r 1) (\i. (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (r 0 + i))" "n"
            { simp [reads_only_def] }
            { rewrite [ecount_one]; arith }
            { rewrite [elen_one]; arith }
            { have go1 "sq_len (gread (Ev 0 n b Enil)) = n /\ (!i. i < n ==> sq_at (gread (Ev 0 n b Enil)) i = b i)" { apply gread_one }
              cases go1
              have gl "sq_len (gread (Ev 0 n b Enil)) = n" { assumption }
              have ga "!i. i < n ==> sq_at (gread (Ev 0 n b Enil)) i = b i" { assumption }
              unfold [pel_stdin_read_ensures_def]; rewrite [gl, ecount_one]; conjs
              { arith }
              { simp }
              { simp }
              { intro; have ii "v_j < n" { arith }; have il "v_j < r 1" { arith }
                have a "sq_at (gread (Ev 0 n b Enil)) v_j = b v_j" { apply ga; assumption }
                rewrite [a, k1]; simp [sq_at_of_if, il]
                have in "r 0 <= r 0 + v_j /\ r 0 + v_j < r 0 + n" { split >> arith }
                simp [in, diff_add] }
              { intro; have il "v_j < r 1" { arith }
                have no "~(r 0 <= r 0 + v_j /\ r 0 + v_j < r 0 + n)" { arith }
                have a "U (r 0 + v_j) /\ h (r 0 + v_j) = sq_at s_buf v_j" { apply rd; assumption }
                cases a
                rewrite [k1]; simp [sq_at_of_if, il, no]; assumption } }
            { simp [sq_len_of] }
            { intro; simp [sq_at_of_if]; simp [h1] } }
      have ea "eapp (Ev 0 n b Enil) (elog_of t0) = elog_of (Got n b t0)" { rewrite [eapp_def, elog_of_def] }
      unfold_at qn [ea]
      rewrite [e20]
      apply ends_le "2 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s5]
      apply ends_le "1 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s6]
      apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s7]
      apply ends_rule1; simp [mpc_def, regs_def, memory_def]
      conjs >> { { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        have a "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 n y = (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) y" { apply update_same; arith }
        rewrite [a]; apply kk; conjs >> { intro; arith } }
      | { have q4 "(Q:num -> (num -> num) -> elog -> bool) n (\x. if (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 <= x /\ x < (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1 + n then (b:num -> num) (DIFF x ((UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 1)) else h x) (elog_of (Got n b t0))" { assumption }; simp_at q4 [elog_of_def]; assumption }
      | { intro1; intro
        cases "r 0 <= p /\ p < r 0 + n"
        { have wr "pel_stdin_read_writes r p" { unfold [pel_stdin_read_writes_def]; apply owned_take "UPDATE (\y. Dead) 0 Unique" "lens r" "r" "0" "p" >> { simp [UPDATE_def] | { simp [lens_def]; arith } | arith } }
          absurd }
        { have no "~(r 0 <= p /\ p < r 0 + n)" { assumption }; rewrite [no, cond_false] } } } } } } } } } } } } } } } }
  have ee "!v. WORD <= v + 4095 /\ v < WORD ==> ends (tlog R W) (pel_stdin_read_allowed r h (elog_of t0)) 4 (\u t1. (mpc u = r 30 /\ abi (regs u) r) /\ (Q:num -> (num -> num) -> elog -> bool) (regs u 0) (memory u) t1 /\ (!p. ~pel_stdin_read_writes r p ==> memory u p = h p)) (Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) z c (q + 16 + 4) h nf vf) (elog_of t0)" { intro
      have f20 "fetch h (q + 20) = Cmp 2 0" { assumption }
      have f24 "fetch h (q + 24) = Bhs 8" { assumption }
      have f28 "fetch h (q + 28) = Addi 0 2 1" { assumption }
      have f32 "fetch h (q + 32) = Ret" { assumption }
      have nc "~(UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2)" { simp [UPDATE_def, k2]; have l "r 1 <= 1048576" { have a "sq_len s_buf <= 1048576" { assumption }; unfold_at a [ln]; assumption }; arith [WORD_def] }
      have s5 "go (fetch h (q + 20)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) z c (q + 20) h nf vf = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (q + 24) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T)" { rewrite [f20, go_def, w5] }
      have s6 "go (fetch h (q + 24)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (q + 24) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T) = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (q + 28) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T)" { rewrite [f24, go_def]; rewrite [nc, cond_false, w6] }
      have len "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2 = r 1" { simp [UPDATE_def] }
      have add "WADD (r 1) 1 = r 1 + 1" { apply wadd_small; unfold [WORD_def]; arith }
      have s7 "go (fetch h (q + 28)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (q + 28) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T) = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) 0 (r 1 + 1)) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (q + 32) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T)" { rewrite [f28, go_def, w8, len, add] }
      have r30 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) 0 (r 1 + 1) 30 = r 30" { simp [UPDATE_def] }
      have s8 "go (fetch h (q + 32)) R W (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) 0 (r 1 + 1)) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (q + 32) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T) = Mach (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) 0 (r 1 + 1)) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2 = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0 <= UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (r 30) h (aneg 1 (MOD (asum 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T) (alim 1))) (aov 1 1 (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 2) (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v 0) T)" { rewrite [f32, go_def, r30] }
      have q0 "(Q:num -> (num -> num) -> elog -> bool) (r 1 + 1) h (eapp Enil (elog_of t0))" { apply qq "Enil" "s_buf" "r 1 + 1"
          { simp [reads_only_def] }
          { rewrite [ecount_def]; arith }
          { rewrite [elen_def]; arith }
          { unfold [pel_stdin_read_ensures_def]; simp [gread_nil, ecount_def]; conjs >> { arith | { intro; arith } } }
          { assumption }
          { intro; have a "U (r 0 + i) /\ h (r 0 + i) = sq_at s_buf i" { apply rd; assumption }; cases a; assumption } }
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
        have a "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) 0 (r 1 + 1) y = (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) y" { have b1 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) 0 (r 1 + 1) y = UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v y" { apply update_same; arith }; have b2 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v y = (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) y" { apply update_same; arith }; rewrite [b1, b2] }
        rewrite [a]; apply kk; conjs >> { intro; arith } }
      | { have v0 "UPDATE (UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63) 0 v) 0 (r 1 + 1) 0 = r 1 + 1" { simp [UPDATE_def] }; rewrite [v0]; assumption }
      | assumption } } } } } } } } } } } } } } } } }
    }
  apply ends_le "8 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s1]
  apply ends_le "7 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s2]
  apply ends_le "6 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s3]
  apply ends_le "5 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s4]
  apply ends_le "4 + 1" >> { arith | { apply tread
  conjs >> assumption } } } } } } } } } } } } } } } } } }
qed

theorem pel_stdin_read_contract: !m0 lo hi q n. placed pel_stdin_read_code m0 q /\ lo <= q /\ q + pel_stdin_read_size <= hi /\ hi < WORD ==>
  meets2_any tlog (sys_conv lo hi m0) n pel_stdin_read_writes pel_stdin_read_allowed pel_stdin_read_spec q
proof
  intro
  have sz "q + 36 <= hi" { have a "q + pel_stdin_read_size <= hi" { assumption }; unfold_at a [pel_stdin_read_size_def]; assumption }
  unfold [meets2_any_def, sys_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have mm "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have b "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at b [se, memory_def]; assumption }
  have fn "fine x0 x4" { have b "fine (regs s) (memory s)" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zz "pel_stdin_read_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { have b "pel_stdin_read_spec (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have zc "pel_stdin_read_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { assumption }
  unfold_at zz [pel_stdin_read_spec_def]
  have te "t = elog_of t0" { assumption }
  have vv "!i. i < x0 1 ==> W (x0 0 + i) /\ ~(x0 31 <= x0 0 + i + n /\ x0 0 + i < x0 31)" { assumption }
  have pl "placed pel_stdin_read_code x4 q" { apply placed_same "pel_stdin_read_code" "m0" "x4" "lo" "hi" "q" >> { assumption | arith | { rewrite [pel_stdin_read_sized, pel_stdin_read_size_def]; arith } } }
  rewrite [se, regs_def, memory_def, pq, te]
  exists "9 + 1"
  apply ends_weak "tlog R W" "pel_stdin_read_allowed x0 x4 (elog_of t0)" "pel_stdin_read_allowed x0 x4 (elog_of t0)" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~pel_stdin_read_writes x0 p ==> memory u p = x4 p)"
  { intro; assumption }
  { intro_as "v" "t1"; intro
    have fr "!p. ~pel_stdin_read_writes x0 p ==> memory v p = x4 p" { assumption }
    conjs >> { assumption | { intro; apply fr; assumption } } }
  { apply stdin_read_run "R" "W" "x0" "x1" "x2" "q" "x4" "t0" "lo" "hi" "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "Q" "x5" "x6" >> { assumption | arith | { unfold_at zc [te]; assumption } | { intro; use vv "i"; assumption } } }
qed
