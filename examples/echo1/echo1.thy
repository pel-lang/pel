theorem fetch_same4: !h h1 p. (!i. i < 4 ==> h1 (p + i) = h (p + i)) ==> fetch h1 p = fetch h p
proof
  intro
  have e0 "h1 p = (h:num -> num) p" { have t "h1 (p + 0) = (h:num -> num) (p + 0)" { apply h1; arith }; simp_at t []; assumption }
  have e1 "h1 (p + 1) = (h:num -> num) (p + 1)" { apply h1; arith }
  have e2 "h1 (p + 2) = (h:num -> num) (p + 2)" { apply h1; arith }
  have e3 "h1 (p + 3) = (h:num -> num) (p + 3)" { apply h1; arith }
  unfold [fetch_def]; rewrite [e0, e1, e2, e3]
qed

theorem tstep: !R W G k P r z c p h e nf vf. ~svc h p ==> G (elog_of e) ==> ends (tlog R W) G k P (go (fetch h p) R W r z c p h nf vf) (elog_of e) ==> ends (tlog R W) G (k + 1) P (Mach r z c p h nf vf) (elog_of e)
proof
  intro
  have fx "fixed_at (fetch h) (Mach r z c p h nf vf)" { unfold [fixed_at_def, memory_def, mpc_def]; split { simp } { assumption } }
  have q "!s1 e1. tlog R W (Mach r z c p h nf vf) (elog_of e) s1 e1 <=> s1 = step (Mach r z c p h nf vf) (fetch h) R W /\ e1 = elog_of e" { intro; apply tlog_fixed; assumption }
  have st "step (Mach r z c p h nf vf) (fetch h) R W = go (fetch h p) R W r z c p h nf vf" { rewrite [step_def] }
  apply ends_rule2 >> { assumption
    | { unfold [canstep_def]; exists "go (fetch h p) R W r z c p h nf vf" "elog_of e"; rewrite [q, st]; simp }
    | { intro; have tn "tlog R W (Mach r z c p h nf vf) (elog_of e) s1 t1" { assumption }; unfold_at tn [q, st]
        have q1 "s1 = go (fetch h p) R W r z c p h nf vf" { assumption }
        have q2 "t1 = elog_of e" { assumption }
        rewrite [q1, q2]; assumption } }
qed

theorem tstep_one: !R W G P r z c p h e nf vf. ~svc h p ==> G (elog_of e) ==> ends (tlog R W) G 0 P (go (fetch h p) R W r z c p h nf vf) (elog_of e) ==> ends (tlog R W) G 1 P (Mach r z c p h nf vf) (elog_of e)
proof
  intro; apply ends_le "0 + 1" >> { arith | { apply tstep >> assumption } }
qed

define echo1_at (h:num -> num) q =
  (fetch h q = Mov 2 1 /\ ~svc h q /\
   fetch h (q + 4) = Mov 1 0 /\ ~svc h (q + 4) /\
   fetch h (q + 8) = Movz 0 0 /\ ~svc h (q + 8) /\
   fetch h (q + 12) = Movz 8 63 /\ ~svc h (q + 12) /\
   svc h (q + 16) /\
   fetch h (q + 20) = Ret /\ ~svc h (q + 20));

define echo1_allowed (a:num -> num) (h:num -> num) (t:elog) (t1:elog) = (t1 = t \/ ?n b. n <= a 1 /\ t1 = Ev 0 n b t);

define echo1_writes (a:num -> num) p = (a 0 <= p /\ p < a 0 + a 1);

define echo1_spec (U:num -> bool) (V:num -> bool) (a:num -> num) (h:num -> num) (t:elog) (Q:num -> (num -> num) -> elog -> bool) =
  ((?t0. t = elog_of t0) /\ (!i. i < a 1 ==> V (a 0 + i)) /\
   (!v h1 t1. (v <= a 1 /\ (?b. t1 = Ev 0 v b t /\ (!i. i < v ==> h1 (a 0 + i) = b i))) \/ (t1 = t /\ WORD <= v + 4095 /\ v < WORD) ==> Q v h1 t1));

theorem echo1_tail: !R W k r z c q h t0 Q lo hi U V nf vf.
  k 8 = 63 /\ k 0 = 0 /\ k 1 = r 0 /\ k 2 = r 1 /\ (!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> k y = r y) /\ k 30 = r 30 /\
  svc h (q + 16) /\ fetch h (q + 20) = Ret /\ ~svc h (q + 20) /\ q + 24 < WORD /\
  untouched W lo hi /\ lo <= q /\ q + 24 <= hi /\ echo1_spec U V r h (elog_of t0) Q ==>
  ends (tlog R W) (echo1_allowed r h (elog_of t0)) (0 + 1 + 1)
    (\u t1. (mpc u = r 30 /\ (!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs u y = r y)) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~echo1_writes r p ==> memory u p = h p))
    (Mach k z c (q + 16) h nf vf) (elog_of t0)
proof
  intro
  have k8 "k 8 = 63" { assumption }
  have k0 "k 0 = 0" { assumption }
  have k1 "k 1 = r 0" { assumption }
  have k2 "k 2 = r 1" { assumption }
  have kk "!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> k y = r y" { assumption }
  have k30 "k 30 = r 30" { assumption }
  have sv "svc h (q + 16)" { assumption }
  have fr "fetch h (q + 20) = Ret" { assumption }
  have nr "~svc h (q + 20)" { assumption }
  have ut "untouched W lo hi" { assumption }
  have sp "echo1_spec U V r h (elog_of t0) Q" { assumption }
  have uu "!x. lo <= x /\ x < hi ==> ~W x" { unfold_at ut [untouched_def]; assumption }
  have qq "!v h1 t1. (v <= r 1 /\ (?b. t1 = Ev 0 v b (elog_of t0) /\ (!i. i < v ==> h1 (r 0 + i) = b i))) \/ (t1 = elog_of t0 /\ WORD <= v + 4095 /\ v < WORD) ==> Q v h1 t1"
    { unfold_at sp [echo1_spec_def]; assumption }
  have q20 "q + 16 + 4 = q + 20" { arith }
  apply ends_rule2
  { unfold [echo1_allowed_def]; left; simp }
  { unfold [canstep_def]; exists "Mach (UPDATE k 0 0) z c (q + 16 + 4) (\x. if k 1 <= x /\ x < k 1 + 0 then (\i. 0) (DIFF x (k 1)) else h x) nf vf" "elog_of (Got 0 (\i. 0) t0)"
    apply tlog_tnext; rewrite [tnext_def]; right; left
    conjs >> { assumption | { exists "0" "\i:num. 0"; conjs >> { arith | simp } } } }
  { intro
    have tn "tlog R W (Mach k z c (q + 16) h nf vf) (elog_of t0) s1 t1" { assumption }
    obtain "?u1. t1 = elog_of u1 /\ tnext (Mach k z c (q + 16) h nf vf) R W t0 s1 u1" { apply tlog_back; assumption }
    have te "t1 = elog_of u1" { assumption }
    have tx "tnext (Mach k z c (q + 16) h nf vf) R W t0 s1 u1" { assumption }
    have dj "(~svc h (q + 16) /\ s1 = go (fetch h (q + 16)) R W k z c (q + 16) h nf vf /\ u1 = t0) \/ (svc h (q + 16) /\ k 8 = 63 /\ k 0 = 0 /\ (?n b. n <= k 2 /\ (!i. b i < 256) /\ (!i. i < n ==> W (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (q + 16 + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf /\ u1 = Got n b t0)) \/ (svc h (q + 16) /\ k 8 = 64 /\ k 0 = 1 /\ (?n. n <= k 2 /\ (!i. i < n ==> R (k 1 + i)) /\ s1 = Mach (UPDATE k 0 n) z c (q + 16 + 4) h nf vf /\ u1 = Put n (\i. h (k 1 + i)) t0)) \/ (svc h (q + 16) /\ (k 8 = 63 \/ k 8 = 64) /\ (?v. WORD <= v + 4095 /\ v < WORD /\ s1 = Mach (UPDATE k 0 v) z c (q + 16 + 4) h nf vf /\ u1 = t0)) \/ (svc h (q + 16) /\ k 8 = 93 /\ ~closed t0 /\ s1 = Mach k z c (q + 16) h nf vf /\ u1 = Exit (k 0) t0) \/ (svc h (q + 16) /\ sysrun (k 8) k h R W z c (q + 16) nf vf t0 s1 u1)" { unfold_at tx [tnext_def]; assumption }
    cases dj
    { have no "~svc h (q + 16)" { assumption }; absurd }
    { have se "s1 = Mach (UPDATE k 0 n) z c (q + 16 + 4) (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) nf vf" { assumption }
      have ue "u1 = Got n b t0" { assumption }
      have nl "n <= r 1" { have a "n <= k 2" { assumption }; unfold_at a [k2]; assumption }
      have wn "!i. i < n ==> W (k 1 + i)" { assumption }
      have same "!i. i < 4 ==> (if k 1 <= q + 20 + i /\ q + 20 + i < k 1 + n then b (DIFF (q + 20 + i) (k 1)) else h (q + 20 + i)) = h (q + 20 + i)"
        { intro; rewrite [k1]
          cases "r 0 <= q + 20 + i /\ q + 20 + i < r 0 + n"
          { obtain "?j. q + 20 + i = r 0 + j /\ j < n" { have d "q + 20 + i = r 0 + DIFF (q + 20 + i) (r 0)" { apply diff_spec; arith }; exists "DIFF (q + 20 + i) (r 0)"; split >> arith }
            have je "q + 20 + i = r 0 + j" { assumption }
            have wq "W (r 0 + j)" { have t "W (k 1 + j)" { apply wn; assumption }; unfold_at t [k1]; assumption }
            have nw "~W (q + 20 + i)" { apply uu >> arith }
            have yes "W (q + 20 + i)" { rewrite [je]; assumption }
            absurd }
          { have out "~(r 0 <= q + 20 + i /\ q + 20 + i < r 0 + n)" { assumption }; rewrite [out, cond_false] } }
      have f2 "fetch (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) (q + 20) = Ret" { have t "fetch (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) (q + 20) = fetch h (q + 20)" { apply fetch_same4; assumption }; rewrite [t, fr] }
      have s2 "~svc (\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x) (q + 20)"
        { intro; have back "svc h (q + 20)" { apply svc_same "(\x. if k 1 <= x /\ x < k 1 + n then b (DIFF x (k 1)) else h x)" >> { assumption | { intro; have t "(if k 1 <= q + 20 + i /\ q + 20 + i < k 1 + n then b (DIFF (q + 20 + i) (k 1)) else h (q + 20 + i)) = h (q + 20 + i)" { apply same; assumption }; rewrite [t] } } }; absurd }
      rewrite [se, te, ue, q20]
      apply tstep_one >> { assumption | { unfold [echo1_allowed_def, elog_of_def]; right; exists "n" "b"; split { assumption } { simp } } | {
        rewrite [f2, go_def]; apply ends_rule1; simp [mpc_def, regs_def, memory_def]
        conjs >> { { simp [UPDATE_def, k30] } | { intro; simp [UPDATE_def]; apply kk; conjs >> assumption } | { apply qq; left; split { assumption } { exists "b"; split { rewrite [elog_of_def] } { intro; have a "r 0 <= r 0 + i /\ r 0 + i < r 0 + n" { split >> arith }; rewrite [a, diff_add]; simp } } } |
        { intro; have wr "~echo1_writes r p" { assumption }; unfold_at wr [echo1_writes_def]
          cases "r 0 <= p /\ p < r 0 + n"
          { have a "r 0 <= p /\ p < r 0 + n" { split >> assumption }; have b0 "r 0 <= p /\ p < r 0 + r 1" { split >> arith }; absurd }
          { have a "~(r 0 <= p /\ p < r 0 + n)" { assumption }; rewrite [a, cond_false] } } } } } }
    { have no "k 8 = 64" { assumption }; unfold_at no [k8]; arith }
    { have se "s1 = Mach (UPDATE k 0 v) z c (q + 16 + 4) h nf vf" { assumption }
      have ue "u1 = t0" { assumption }
      rewrite [se, te, ue, q20]
      apply tstep_one >> { assumption | { unfold [echo1_allowed_def]; left; simp } | {
        rewrite [fr, go_def]; apply ends_rule1; simp [mpc_def, regs_def, memory_def]
        conjs >> { { simp [UPDATE_def, k30] } | { intro; simp [UPDATE_def]; apply kk; conjs >> assumption } | { apply qq; right; conjs >> { simp | assumption } } } } } }
    { have no "k 8 = 93" { assumption }; unfold_at no [k8]; arith }
    { have other "~(k 8 = 93) /\ ~(k 8 = 63 /\ k 0 = 0) /\ ~(k 8 = 64 /\ k 0 = 1)"
        { apply sysrun_other "k 8" "k" "h" "R" "W" "z" "c" "q + 16" "nf" "vf" "t0" "s1" "u1"; assumption }
      have stdin "k 8 = 63 /\ k 0 = 0" { split >> assumption }
      cases other; absurd } }
qed

theorem same4: !h m0 lo hi p. (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ lo <= p /\ p + 4 <= hi ==> fetch h p = fetch m0 p /\ (svc h p <=> svc m0 p)
proof
  intro
  have e "!i. i < 4 ==> (h:num -> num) (p + i) = m0 (p + i)" { intro; apply h1 >> arith }
  have e2 "!i. i < 4 ==> (m0:num -> num) (p + i) = h (p + i)" { intro; have t "(h:num -> num) (p + i) = m0 (p + i)" { apply e; assumption }; rewrite [t] }
  split
  { apply fetch_same4; assumption }
  { split { intro; apply svc_same "h" >> assumption } { intro; apply svc_same "m0" >> assumption } }
qed

theorem echo1_at_same: !h m0 lo hi q. echo1_at m0 q /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ lo <= q /\ q + 24 <= hi ==> echo1_at h q
proof
  intro
  have a "echo1_at m0 q" { assumption }
  have s0 "fetch h q = fetch m0 q /\ (svc h q <=> svc m0 q)" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  have s1 "fetch h (q + 4) = fetch m0 (q + 4) /\ (svc h (q + 4) <=> svc m0 (q + 4))" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  have s2 "fetch h (q + 8) = fetch m0 (q + 8) /\ (svc h (q + 8) <=> svc m0 (q + 8))" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  have s3 "fetch h (q + 12) = fetch m0 (q + 12) /\ (svc h (q + 12) <=> svc m0 (q + 12))" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  have s4 "fetch h (q + 16) = fetch m0 (q + 16) /\ (svc h (q + 16) <=> svc m0 (q + 16))" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  have s5 "fetch h (q + 20) = fetch m0 (q + 20) /\ (svc h (q + 20) <=> svc m0 (q + 20))" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  unfold_at a [echo1_at_def]
  unfold [echo1_at_def]
  rewrite [s0, s1, s2, s3, s4, s5]
  conjs >> assumption
qed

theorem echo1_run: !R W r z c q h t0 Q lo hi U V nf vf. echo1_at h q /\ q + 24 < WORD /\ untouched W lo hi /\ lo <= q /\ q + 24 <= hi /\ echo1_spec U V r h (elog_of t0) Q ==>
  ends (tlog R W) (echo1_allowed r h (elog_of t0)) (0 + 1 + 1 + 1 + 1 + 1 + 1)
    (\u t1. (mpc u = r 30 /\ (!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs u y = r y)) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~echo1_writes r p ==> memory u p = h p))
    (Mach r z c q h nf vf) (elog_of t0)
proof
  intro
  have a "echo1_at h q" { assumption }
  have f0 "fetch h q = Mov 2 1" { unfold_at a [echo1_at_def]; assumption }
  have n0 "~svc h q" { unfold_at a [echo1_at_def]; assumption }
  have f1 "fetch h (q + 4) = Mov 1 0" { unfold_at a [echo1_at_def]; assumption }
  have n1 "~svc h (q + 4)" { unfold_at a [echo1_at_def]; assumption }
  have f2 "fetch h (q + 8) = Movz 0 0" { unfold_at a [echo1_at_def]; assumption }
  have n2 "~svc h (q + 8)" { unfold_at a [echo1_at_def]; assumption }
  have f3 "fetch h (q + 12) = Movz 8 63" { unfold_at a [echo1_at_def]; assumption }
  have n3 "~svc h (q + 12)" { unfold_at a [echo1_at_def]; assumption }
  have sv "svc h (q + 16)" { unfold_at a [echo1_at_def]; assumption }
  have f5 "fetch h (q + 20) = Ret" { unfold_at a [echo1_at_def]; assumption }
  have n5 "~svc h (q + 20)" { unfold_at a [echo1_at_def]; assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
  have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small { arith } { arith } }
  have w3 "WADD (q + 8) 4 = q + 12" { apply wadd_small { arith } { arith } }
  have w4 "WADD (q + 12) 4 = q + 16" { apply wadd_small { arith } { arith } }
  have g "echo1_allowed r h (elog_of t0) (elog_of t0)" { unfold [echo1_allowed_def]; left; simp }
  apply ends_le "5 + 1" >> { arith | { apply tstep >> { assumption | {
  rewrite [f0, go_def, w1]
  apply ends_le "4 + 1" >> { arith | { apply tstep >> { assumption | {
  rewrite [f1, go_def, w2]
  apply ends_le "3 + 1" >> { arith | { apply tstep >> { assumption | {
  rewrite [f2, go_def, w3]
  apply ends_le "2 + 1" >> { arith | { apply tstep >> { assumption | {
  rewrite [f3, go_def, w4]
  apply ends_le "0 + 1 + 1" >> { arith | { apply echo1_tail "R" "W" "UPDATE (UPDATE (UPDATE (UPDATE r 2 (r 1)) 1 (UPDATE r 2 (r 1) 0)) 0 0) 8 63" "r" "z" "c" "q" "h" "t0" "Q" "lo" "hi" "U" "V" "nf" "vf"
    >> { assumption | { simp [UPDATE_def] } | { intro; simp [UPDATE_def]; simp [h1, h2, h3, h4] } } } } } } } } } } } } } } } } } } } }
qed

theorem echo1_meets: !lo hi m0 q n. echo1_at m0 q /\ lo <= q /\ q + 24 <= hi /\ hi < WORD ==>
  meets2_any tlog (sys_conv lo hi m0) n echo1_writes echo1_allowed echo1_spec q
proof
  intro
  unfold [meets2_any_def, sys_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have mm "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have b "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at b [se, memory_def]; assumption }
  have ut "untouched W lo hi" { assumption }
  have zz "echo1_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q"
    { have b "echo1_spec (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
      unfold_at b [se, regs_def, memory_def]; assumption }
  have zc "echo1_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { assumption }
  unfold_at zz [echo1_spec_def]
  have te "t = elog_of t0" { assumption }
  have at "echo1_at x4 q" { apply echo1_at_same "x4" "m0" "lo" "hi" >> { assumption | arith } }
  rewrite [se, regs_def, memory_def, pq, te]
  exists "0 + 1 + 1 + 1 + 1 + 1 + 1"
  apply ends_weak "tlog R W" "echo1_allowed x0 x4 (elog_of t0)" "echo1_allowed x0 x4 (elog_of t0)" "\u t1. (mpc u = x0 30 /\ (!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs u y = x0 y)) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~echo1_writes x0 p ==> memory u p = x4 p)"
    >> { { intro; assumption }
       | { intro_as "v" "t1"; intro; have fr "!p. ~echo1_writes x0 p ==> memory v p = x4 p" { assumption }
           have kp "!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs v y = x0 y" { assumption }
           conjs >> { assumption | { intro; apply fr; assumption } | { unfold [abi_def]; intro1; intro; have big "8 < y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }; apply kp; conjs >> arith } } }
       | { apply echo1_run "R" "W" "x0" "x1" "x2" "q" "x4" "t0" "Q" "lo" "hi" "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "x5" "x6" >> { assumption | arith | { unfold_at zc [te]; assumption } } } }
qed

define echo_conv lo hi (m0:num -> num) = conv
  (\s q. mpc s = q /\ fine (regs s) (memory s) /\ (!x. lo <= x /\ x < hi ==> memory s x = m0 x))
  (\s u. mpc u = regs s 30 /\ (!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs u y = regs s y))
  regs
  (\u. regs u 0)
  memory
  (\R W s n. stack R W (regs s) n /\ untouched W lo hi)
  (\s n p. regs s 31 <= p + n /\ p < regs s 31);

theorem echo_conv_parts [simp]: !lo hi m0.
  c_enter (echo_conv lo hi m0) = (\s q. mpc s = q /\ fine (regs s) (memory s) /\ (!x. lo <= x /\ x < hi ==> memory s x = m0 x)) /\
  c_leave (echo_conv lo hi m0) = (\s u. mpc u = regs s 30 /\ (!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs u y = regs s y)) /\
  c_args (echo_conv lo hi m0) = regs /\
  c_result (echo_conv lo hi m0) = (\u. regs u 0) /\
  c_mem (echo_conv lo hi m0) = memory /\
  c_room (echo_conv lo hi m0) = (\R W s n. stack R W (regs s) n /\ untouched W lo hi) /\
  c_own (echo_conv lo hi m0) = (\s n p. regs s 31 <= p + n /\ p < regs s 31)
proof intro; unfold [echo_conv_def]; simp qed

theorem echo1_keeps: !lo hi m0 q n. echo1_at m0 q /\ lo <= q /\ q + 24 <= hi /\ hi < WORD ==>
  meets2_any tlog (echo_conv lo hi m0) n echo1_writes echo1_allowed echo1_spec q
proof
  intro
  unfold [meets2_any_def, echo_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have mm "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have b "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at b [se, memory_def]; assumption }
  have ut "untouched W lo hi" { assumption }
  have zz "echo1_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q"
    { have b "echo1_spec (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
      unfold_at b [se, regs_def, memory_def]; assumption }
  have zc "echo1_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { assumption }
  unfold_at zz [echo1_spec_def]
  have te "t = elog_of t0" { assumption }
  have at "echo1_at x4 q" { apply echo1_at_same "x4" "m0" "lo" "hi" >> { assumption | arith } }
  rewrite [se, regs_def, memory_def, pq, te]
  exists "0 + 1 + 1 + 1 + 1 + 1 + 1"
  apply ends_weak "tlog R W" "echo1_allowed x0 x4 (elog_of t0)" "echo1_allowed x0 x4 (elog_of t0)" "\u t1. (mpc u = x0 30 /\ (!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs u y = x0 y)) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~echo1_writes x0 p ==> memory u p = x4 p)"
    >> { { intro; assumption }
       | { intro_as "v" "t1"; intro; have fr "!p. ~echo1_writes x0 p ==> memory v p = x4 p" { assumption }
           have kp "!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs v y = x0 y" { assumption }
           conjs >> { assumption | { intro; apply fr; assumption } } }
       | { apply echo1_run "R" "W" "x0" "x1" "x2" "q" "x4" "t0" "Q" "lo" "hi" "\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)" "\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)" "x5" "x6" >> { assumption | arith | { unfold_at zc [te]; assumption } } } }
qed

define main1_at (h:num -> num) q =
  (fetch h q = Mov 15 30 /\ ~svc h q /\
   fetch h (q + 4) = Adr 14 16 /\ ~svc h (q + 4) /\
   fetch h (q + 8) = Blr 14 /\ ~svc h (q + 8) /\
   fetch h (q + 12) = Mov 30 15 /\ ~svc h (q + 12) /\
   fetch h (q + 16) = Ret /\ ~svc h (q + 16) /\
   echo1_at h (q + 20));

theorem main1_same: !h m0 lo hi q. main1_at m0 q /\ (!x. lo <= x /\ x < hi ==> h x = m0 x) /\ lo <= q /\ q + 44 <= hi ==> main1_at h q
proof
  intro
  have a "main1_at m0 q" { assumption }
  have s0 "fetch h q = fetch m0 q /\ (svc h q <=> svc m0 q)" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  have s1 "fetch h (q + 4) = fetch m0 (q + 4) /\ (svc h (q + 4) <=> svc m0 (q + 4))" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  have s2 "fetch h (q + 8) = fetch m0 (q + 8) /\ (svc h (q + 8) <=> svc m0 (q + 8))" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  have s3 "fetch h (q + 12) = fetch m0 (q + 12) /\ (svc h (q + 12) <=> svc m0 (q + 12))" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  have s4 "fetch h (q + 16) = fetch m0 (q + 16) /\ (svc h (q + 16) <=> svc m0 (q + 16))" { apply same4 "h" "m0" "lo" "hi" >> { assumption | arith } }
  have e1 "echo1_at m0 (q + 20)" { unfold_at a [main1_at_def]; assumption }
  have e2 "echo1_at h (q + 20)" { apply echo1_at_same "h" "m0" "lo" "hi" >> { assumption | arith } }
  unfold_at a [main1_at_def]
  unfold [main1_at_def]
  rewrite [s0, s1, s2, s3, s4]
  conjs >> assumption
qed

theorem elog_allowed: !a h t0 t1. echo1_allowed a h (elog_of t0) t1 ==> ?e. t1 = elog_of e
proof
  intro
  have b "t1 = elog_of t0 \/ (?n b. n <= a 1 /\ t1 = Ev 0 n b (elog_of t0))" { have c "echo1_allowed a h (elog_of t0) t1" { assumption }; unfold_at c [echo1_allowed_def]; assumption }
  cases b
  { exists "t0"; assumption }
  { exists "Got n b t0"; rewrite [elog_of_def]; assumption }
qed

theorem main1_meets: !lo hi m0 q n. main1_at m0 q /\ lo <= q /\ q + 44 <= hi /\ hi < WORD ==>
  meets2_any tlog (sys_conv lo hi m0) n echo1_writes echo1_allowed echo1_spec q
proof
  intro
  have ek "meets2_any tlog (echo_conv lo hi m0) n echo1_writes echo1_allowed echo1_spec (q + 20)"
    { apply echo1_keeps >> { { have a "main1_at m0 q" { assumption }; unfold_at a [main1_at_def]; assumption } | arith } }
  unfold [meets2_any_def, sys_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have fn "fine x0 x4" { have b "fine (regs s) (memory s)" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have wd "!y. (x0:num -> num) y < WORD" { unfold_at fn [fine_def]; assumption }
  have mm "!x. lo <= x /\ x < hi ==> x4 x = m0 x" { have b "!x. lo <= x /\ x < hi ==> memory s x = m0 x" { assumption }; unfold_at b [se, memory_def]; assumption }
  have st "stack R W x0 n" { have b "stack R W (regs s) n" { assumption }; unfold_at b [se, regs_def]; assumption }
  have ut "untouched W lo hi" { assumption }
  have uu "!x. lo <= x /\ x < hi ==> ~W x" { unfold_at ut [untouched_def]; assumption }
  have sq3 "!x. x0 31 <= x + n /\ x < x0 31 ==> R x /\ W x" { have b "stack R W x0 n" { assumption }; unfold_at b [stack_def]; assumption }
  have zz "echo1_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q"
    { have b "echo1_spec (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
      unfold_at b [se, regs_def, memory_def]; assumption }
  have zc "echo1_spec (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { assumption }
  unfold_at zz [echo1_spec_def]
  have te "t = elog_of t0" { assumption }
  have bufw "!i. i < x0 1 ==> W (x0 0 + i)" { intro; have b "!i. i < x0 1 ==> W (x0 0 + i) /\ ~(x0 31 <= x0 0 + i + n /\ x0 0 + i < x0 31)" { assumption }; use b "i"; assumption }
  have qa "!v h1 t1. (v <= x0 1 /\ (?b. t1 = Ev 0 v b (elog_of t0) /\ (!i. i < v ==> h1 (x0 0 + i) = b i))) \/ (t1 = elog_of t0 /\ WORD <= v + 4095 /\ v < WORD) ==> Q v h1 t1"
    { have b "!v h1 t1. (v <= x0 1 /\ (?b. t1 = Ev 0 v b t /\ (!i. i < v ==> h1 (x0 0 + i) = b i))) \/ (t1 = t /\ WORD <= v + 4095 /\ v < WORD) ==> Q v h1 t1" { assumption }
      unfold_at b [te]; assumption }
  have at "main1_at x4 q" { apply main1_same "x4" "m0" "lo" "hi" >> { assumption | arith } }
  have i0 "fetch x4 q = Mov 15 30" { unfold_at at [main1_at_def]; assumption }
  have n0 "~svc x4 q" { unfold_at at [main1_at_def]; assumption }
  have i1 "fetch x4 (q + 4) = Adr 14 16" { unfold_at at [main1_at_def]; assumption }
  have n1 "~svc x4 (q + 4)" { unfold_at at [main1_at_def]; assumption }
  have i2 "fetch x4 (q + 8) = Blr 14" { unfold_at at [main1_at_def]; assumption }
  have n2 "~svc x4 (q + 8)" { unfold_at at [main1_at_def]; assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
  have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small { arith } { arith } }
  have w2a "WADD (q + 4) 16 = q + 20" { apply wadd_small { arith } { arith } }
  have w3 "WADD (q + 8) 4 = q + 12" { apply wadd_small { arith } { arith } }
  have w4 "WADD (q + 12) 4 = q + 16" { apply wadd_small { arith } { arith } }
  obtain "?ra. ra = UPDATE (UPDATE (UPDATE x0 15 (x0 30)) 14 (q + 20)) 30 (q + 12)" { exists "UPDATE (UPDATE (UPDATE x0 15 (x0 30)) 14 (q + 20)) 30 (q + 12)"; simp }
  have rae "ra = UPDATE (UPDATE (UPDATE x0 15 (x0 30)) 14 (q + 20)) 30 (q + 12)" { assumption }
  have ra_keep "!y. ~(y = 15) /\ ~(y = 14) /\ ~(y = 30) ==> ra y = x0 y" { intro; rewrite [rae]; simp [UPDATE_def]; simp [h1] }
  have ra0 "ra 0 = x0 0" { apply ra_keep; conjs >> arith }
  have ra1 "ra 1 = x0 1" { apply ra_keep; conjs >> arith }
  have ra15 "ra 15 = x0 30" { rewrite [rae]; simp [UPDATE_def] }
  have ra30 "ra 30 = q + 12" { rewrite [rae]; simp [UPDATE_def] }
  have ra31 "ra 31 = x0 31" { apply ra_keep; conjs >> arith }
  have rafine "fine ra x4" { rewrite [rae]; apply fine_update >> { arith | assumption | apply wd | { apply fine_update >> { arith | assumption | apply wd | { apply fine_update >> { assumption | apply wd } } } } } }
  have rast "stack R W ra n" { apply stack_same "x0" >> assumption }
  have gs "!e. echo1_allowed ra x4 (elog_of t0) e <=> echo1_allowed x0 x4 (elog_of t0) e" { intro; unfold [echo1_allowed_def]; rewrite [ra1] }
  have s1 "go (fetch x4 q) R W x0 x1 x2 q x4 x5 x6 = Mach (UPDATE x0 15 (x0 30)) x1 x2 (q + 4) x4 x5 x6" { rewrite [i0, go_def, w1] }
  have s2 "go (fetch x4 (q + 4)) R W (UPDATE x0 15 (x0 30)) x1 x2 (q + 4) x4 x5 x6 = Mach (UPDATE (UPDATE x0 15 (x0 30)) 14 (q + 20)) x1 x2 (q + 8) x4 x5 x6" { rewrite [i1, go_def, w2, w2a] }
  have s3 "go (fetch x4 (q + 8)) R W (UPDATE (UPDATE x0 15 (x0 30)) 14 (q + 20)) x1 x2 (q + 8) x4 x5 x6 = Mach ra x1 x2 (q + 20) x4 x5 x6" { rewrite [i2, go_def, w3, update_at, rae] }
  have g0 "echo1_allowed x0 x4 (elog_of t0) (elog_of t0)" { unfold [echo1_allowed_def]; left; simp }
  obtain "?kg. ends (tlog R W) (echo1_allowed ra x4 (elog_of t0)) kg (\u t1. (mpc u = ra 30 /\ (!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs u y = ra y)) /\ (Q (regs u 0) (memory u) t1 /\ echo1_allowed x0 x4 (elog_of t0) t1) /\ (!p. ~(ra 31 <= p + n /\ p < ra 31) /\ ~echo1_writes ra p ==> memory u p = x4 p)) (Mach ra x1 x2 (q + 20) x4 x5 x6) (elog_of t0)"
    { have a "?k. ends (tlog R W) (echo1_allowed (c_args (echo_conv lo hi m0) (Mach ra x1 x2 (q + 20) x4 x5 x6)) (c_mem (echo_conv lo hi m0) (Mach ra x1 x2 (q + 20) x4 x5 x6)) (elog_of t0)) k (\v t1. c_leave (echo_conv lo hi m0) (Mach ra x1 x2 (q + 20) x4 x5 x6) v /\ (Q (c_result (echo_conv lo hi m0) v) (c_mem (echo_conv lo hi m0) v) t1 /\ echo1_allowed x0 x4 (elog_of t0) t1) /\ (!p. ~c_own (echo_conv lo hi m0) (Mach ra x1 x2 (q + 20) x4 x5 x6) n p /\ ~echo1_writes (c_args (echo_conv lo hi m0) (Mach ra x1 x2 (q + 20) x4 x5 x6)) p ==> c_mem (echo_conv lo hi m0) v p = c_mem (echo_conv lo hi m0) (Mach ra x1 x2 (q + 20) x4 x5 x6) p)) (Mach ra x1 x2 (q + 20) x4 x5 x6) (elog_of t0)"
        { apply meets2_any_at "tlog" "echo_conv lo hi m0" "n" "echo1_writes" "echo1_allowed" "echo1_spec" "q + 20" "R" "W" "Mach ra x1 x2 (q + 20) x4 x5 x6" "elog_of t0" "\v h1 t1. Q v h1 t1 /\ echo1_allowed x0 x4 (elog_of t0) t1" >> { assumption | {
            unfold [echo_conv_parts, mpc_def, regs_def, memory_def, echo1_spec_def, ra0, ra1, ra31]
            conjs >> { assumption | simp | { exists "t0"; simp } | { intro; have b "!i. i < x0 1 ==> W (x0 0 + i) /\ ~(x0 31 <= x0 0 + i + n /\ x0 0 + i < x0 31)" { assumption }; apply b; assumption }
              | { intro1; intro1; intro1; intro; have hd "(v <= x0 1 /\ (?b. t1 = Ev 0 v b (elog_of t0) /\ (!i. i < v ==> h1 (x0 0 + i) = b i))) \/ (t1 = elog_of t0 /\ WORD <= v + 4095 /\ v < WORD)" { assumption }; split { apply qa; assumption } { unfold [echo1_allowed_def]; cases hd { right; exists "v" "b"; split >> assumption } { left; assumption } } } } } } }
      unfold_at a [echo_conv_parts, regs_def, memory_def]; exists "k"; assumption }
  rewrite [se, regs_def, memory_def, pq, te]
  exists "3 + (kg + 2)"
  apply ends_sum "tlog R W" "echo1_allowed x0 x4 (elog_of t0)" "3" "kg + 2" "3 + (kg + 2)" "\s1 t1. s1 = Mach ra x1 x2 (q + 20) x4 x5 x6 /\ t1 = elog_of t0"
  { apply ends_le "2 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s1]
    apply ends_le "1 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s2]
    apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [s3]
    apply ends_rule1; simp } } } } } } } } } } } } }
  { intro_as "s1" "t1"; intro
    have ss "s1 = Mach ra x1 x2 (q + 20) x4 x5 x6" { assumption }
    have tt "t1 = elog_of t0" { assumption }
    rewrite [ss, tt]
    apply ends_sum "tlog R W" "echo1_allowed x0 x4 (elog_of t0)" "kg" "2" "kg + 2" "\u t1. (mpc u = ra 30 /\ (!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs u y = ra y)) /\ (Q (regs u 0) (memory u) t1 /\ echo1_allowed x0 x4 (elog_of t0) t1) /\ (!p. ~(ra 31 <= p + n /\ p < ra 31) /\ ~echo1_writes ra p ==> memory u p = x4 p)"
    { apply ends_weak "tlog R W" "echo1_allowed ra x4 (elog_of t0)" "echo1_allowed x0 x4 (elog_of t0)" "\u t1. (mpc u = ra 30 /\ (!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs u y = ra y)) /\ (Q (regs u 0) (memory u) t1 /\ echo1_allowed x0 x4 (elog_of t0) t1) /\ (!p. ~(ra 31 <= p + n /\ p < ra 31) /\ ~echo1_writes ra p ==> memory u p = x4 p)"
        >> { { rewrite [gs]; intro; assumption } | { intro1; intro1; intro; conjs >> assumption } | assumption } }
    { intro_as "u" "t2"; intro
      use mach_cases "u"
      have ue "u = Mach x0' x1' x2' x3' x4' x5' x6'" { assumption }
      have pu "x3' = q + 12" { have b "mpc u = ra 30" { assumption }; unfold_at b [ue, mpc_def, ra30]; assumption }
      have keep "!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> x0' y = ra y" { have b "!y. ~(y = 0) /\ ~(y = 1) /\ ~(y = 2) /\ ~(y = 8) ==> regs u y = ra y" { assumption }; unfold_at b [ue, regs_def]; assumption }
      have qu "Q (x0' 0) x4' t2" { have b "Q (regs u 0) (memory u) t2" { assumption }; unfold_at b [ue, regs_def, memory_def]; assumption }
      have al "echo1_allowed x0 x4 (elog_of t0) t2" { assumption }
      have fr "!p. ~(ra 31 <= p + n /\ p < ra 31) /\ ~echo1_writes ra p ==> x4' p = x4 p" { have b "!p. ~(ra 31 <= p + n /\ p < ra 31) /\ ~echo1_writes ra p ==> memory u p = x4 p" { assumption }; unfold_at b [ue, memory_def]; assumption }
      obtain "?e. t2 = elog_of e" { apply elog_allowed "x0" "x4" "t0"; assumption }
      have t2e "t2 = elog_of e" { assumption }
      have code "!x. lo <= x /\ x < hi ==> x4' x = x4 x"
        { intro; apply fr
          { rewrite [ra31]; intro; have w "W x" { have b "R x /\ W x" { apply sq3 >> assumption }; cases b; assumption }; have nw "~W x" { apply uu >> assumption }; absurd }
          { unfold [echo1_writes_def]; rewrite [ra0, ra1]; intro
            have d "x = x0 0 + DIFF x (x0 0)" { apply diff_spec; assumption }
            have w "W (x0 0 + DIFF x (x0 0))" { apply bufw; arith }
            have nw "~W x" { apply uu >> assumption }
            have yes "W x" { have e2 "x0 0 + DIFF x (x0 0) = x" { arith }; unfold_at w [e2]; assumption }
            absurd } }
      have mx "!x. lo <= x /\ x < hi ==> x4' x = m0 x" { intro; have a1 "x4' x = x4 x" { apply code >> assumption }; have a2 "x4 x = m0 x" { apply mm >> assumption }; rewrite [a1, a2] }
      have at2 "main1_at x4' q" { apply main1_same "x4'" "m0" "lo" "hi" >> { assumption | arith } }
      have i3 "fetch x4' (q + 12) = Mov 30 15" { unfold_at at2 [main1_at_def]; assumption }
      have n3 "~svc x4' (q + 12)" { unfold_at at2 [main1_at_def]; assumption }
      have i4 "fetch x4' (q + 16) = Ret" { unfold_at at2 [main1_at_def]; assumption }
      have n4 "~svc x4' (q + 16)" { unfold_at at2 [main1_at_def]; assumption }
      have y15 "x0' 15 = x0 30" { have b "x0' 15 = ra 15" { apply keep; conjs >> arith }; rewrite [b, ra15] }
      have t4 "go (fetch x4' (q + 12)) R W x0' x1' x2' (q + 12) x4' x5' x6' = Mach (UPDATE x0' 30 (x0 30)) x1' x2' (q + 16) x4' x5' x6'" { rewrite [i3, go_def, w4, y15] }
      have t5 "go (fetch x4' (q + 16)) R W (UPDATE x0' 30 (x0 30)) x1' x2' (q + 16) x4' x5' x6' = Mach (UPDATE x0' 30 (x0 30)) x1' x2' (x0 30) x4' x5' x6'" { rewrite [i4, go_def, update_at] }
      have ge "echo1_allowed x0 x4 (elog_of t0) (elog_of e)" { have b "echo1_allowed x0 x4 (elog_of t0) t2" { assumption }; unfold_at b [t2e]; assumption }
      have qe "Q (x0' 0) x4' (elog_of e)" { have b "Q (x0' 0) x4' t2" { assumption }; unfold_at b [t2e]; assumption }
      rewrite [ue, pu, t2e]
      apply ends_le "1 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [t4]
      apply ends_le "0 + 1" >> { arith | { apply tstep >> { assumption | { rewrite [t5]
      apply ends_rule1
      simp [mpc_def, regs_def, memory_def]
      conjs >> {
      { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        cases "y = 30"
        { have y30 "y = 30" { assumption }; rewrite [y30, update_at] }
        { have n30 "~(y = 30)" { assumption }
          have a1 "UPDATE x0' 30 (x0 30) y = x0' y" { apply update_same; assumption }
          rewrite [a1]
          have b "x0' y = ra y" { apply keep; conjs >> arith }
          have c "ra y = x0 y" { apply ra_keep; conjs >> arith }
          rewrite [b, c] } } |
      { have a "UPDATE x0' 30 (x0 30) 0 = x0' 0" { apply update_same; arith }; rewrite [a]; assumption } |
      { intro1; intro
        apply fr
        { rewrite [ra31]; assumption }
        { unfold [echo1_writes_def]; rewrite [ra0, ra1]; have b "~echo1_writes x0 p" { assumption }; unfold_at b [echo1_writes_def]; assumption } } } } } } } } } } } }
    { arith } }
  { arith }
qed
