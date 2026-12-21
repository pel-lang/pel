primrec elog_of:
  elog_of Quiet = Enil /\
  (!n (b:num -> num) t. elog_of (Got n b t) = Ev 0 n b (elog_of t)) /\
  (!n (b:num -> num) t. elog_of (Put n b t) = Ev 1 n b (elog_of t)) /\
  (!c t. elog_of (Exit c t) = Ev 2 c (\i. 0) (elog_of t)) /\
  (!k n (b:num -> num) t. elog_of (Sys k n b t) = Ev (k + 3) n b (elog_of t));

primrec trace_of:
  trace_of Enil = Quiet /\
  (!k n (b:num -> num) e. trace_of (Ev k n b e) = (if k = 0 then Got n b (trace_of e) else if k = 1 then Put n b (trace_of e) else if k = 2 then Exit n (trace_of e) else Sys (DIFF k 3) n b (trace_of e)));

theorem trace_of_elog: !t. trace_of (elog_of t) = t
proof
  apply trace_induct
  { rewrite [elog_of_def, trace_of_def] }
  { intro; rewrite [elog_of_def, trace_of_def, h1]; simp }
  { intro; rewrite [elog_of_def, trace_of_def, h1]; simp }
  { intro; rewrite [elog_of_def, trace_of_def, h1]; simp }
  { intro; rewrite [elog_of_def, trace_of_def, h1]
    have a "~(x0 + 3 = 0) /\ ~(x0 + 3 = 1) /\ ~(x0 + 3 = 2) /\ DIFF (x0 + 3) 3 = x0" { conjs >> { arith | { diffs; arith } } }
    simp [a] }
qed

theorem elog_of_inj: !t u. elog_of t = elog_of u ==> t = u
proof
  intro
  have a "trace_of (elog_of t) = trace_of (elog_of u)" { rewrite [h1] }
  unfold_at a [trace_of_elog]; assumption
qed

define tlog R W s (e:elog) s1 (e1:elog) = ?t t1. e = elog_of t /\ e1 = elog_of t1 /\ tnext s R W t s1 t1;

theorem tlog_tnext: !R W s t s1 t1. tnext s R W t s1 t1 ==> tlog R W s (elog_of t) s1 (elog_of t1)
proof intro; unfold [tlog_def]; exists "t" "t1"; conjs >> { simp | assumption } qed

theorem tlog_back: !R W s t s1 e1. tlog R W s (elog_of t) s1 e1 ==> ?t1. e1 = elog_of t1 /\ tnext s R W t s1 t1
proof
  intro; unfold_at h1 [tlog_def]
  have e "t = t'" { apply elog_of_inj; assumption }
  exists "t1"; split { assumption } { rewrite [e]; assumption }
qed

define fixed_at (f:num -> instr) s = (fetch (memory s) (mpc s) = f (mpc s) /\ ~svc (memory s) (mpc s));

theorem tnext_nosvc: !r z c p h R W t s1 t1 nf vf. ~svc h p ==> (tnext (Mach r z c p h nf vf) R W t s1 t1 <=> s1 = go (fetch h p) R W r z c p h nf vf /\ t1 = t)
proof intro; rewrite [tnext_def]; simp [h1] qed

theorem tlog_fixed: !f R W s t s1 e1. fixed_at f s ==> (tlog R W s (elog_of t) s1 e1 <=> s1 = step s f R W /\ e1 = elog_of t)
proof
  intro; use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pl "fixed_at f s" { assumption }; unfold_at pl [fixed_at_def, se, memory_def, mpc_def]
  have fe "fetch x4 x3 = f x3" { assumption }
  have ns "~svc x4 x3" { assumption }
  split
  { intro; obtain "?t1. e1 = elog_of t1 /\ tnext s R W t s1 t1" { apply tlog_back; assumption }
    have tn "tnext (Mach x0 x1 x2 x3 x4 x5 x6) R W t s1 t1" { have a "tnext s R W t s1 t1" { assumption }; unfold_at a [se]; assumption }
    have q "s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6 /\ t1 = t" { have e "tnext (Mach x0 x1 x2 x3 x4 x5 x6) R W t s1 t1 <=> s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6 /\ t1 = t" { apply tnext_nosvc; assumption }; unfold_at tn [e]; split >> assumption }
    have q1 "s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6" { cases q; assumption }
    have q2 "t1 = t" { cases q; assumption }
    split { rewrite [q1, se, step_def, fe] } { have e "e1 = elog_of t1" { assumption }; rewrite [e, q2] } }
  { intro; unfold [tlog_def]; exists "t" "t"; conjs
    { simp } { assumption }
    { have e "tnext (Mach x0 x1 x2 x3 x4 x5 x6) R W t s1 t <=> s1 = go (fetch x4 x3) R W x0 x1 x2 x3 x4 x5 x6 /\ t = t" { apply tnext_nosvc; assumption }
      rewrite [se, e]; split { rewrite [h5, se, step_def, fe] } { simp } } }
qed

theorem tlift_in: !f R W s u k. reaches_in f R W s u k ==> (!v j. reaches_in f R W s v j /\ j < k ==> fixed_at f v) ==>
  !G e0. G (elog_of e0) ==> ends (tlog R W) G k (\s1 e1. s1 = u /\ e1 = elog_of e0) s (elog_of e0)
proof
  apply reaches_in_induct
  { intro; apply ends_rule1; simp }
  { intro
    have ok "!v j. reaches_in f R W s v j /\ j < k + 1 ==> fixed_at f v" { assumption }
    have ps "fixed_at f s" { apply ok "s" "0" >> { apply reaches_in_rule1 | arith } }
    have q "!s1 e1. tlog R W s (elog_of e0) s1 e1 <=> s1 = step s f R W /\ e1 = elog_of e0" { intro; apply tlog_fixed; assumption }
    apply ends_rule2 >> { assumption
      | { unfold [canstep_def]; exists "step s f R W" "elog_of e0"; rewrite [q]; simp }
      | { intro; have tn "tlog R W s (elog_of e0) s1 t1" { assumption }
          unfold_at tn [q]
          have q1 "s1 = step s f R W" { assumption }
          have q2 "t1 = elog_of e0" { assumption }
          rewrite [q1, q2]
          apply h1 >> { assumption | { intro; apply ok "v" "j + 1" >> { { apply reaches_in_rule2; assumption } | arith } } } } } }
qed

theorem tlift: !k f R W s u G t. took k f R W s u ==> (!v j. reaches_in f R W s v j /\ j < k ==> fixed_at f v) ==> G (elog_of t) ==>
  ends (tlog R W) G k (\s1 e1. s1 = u /\ e1 = elog_of t) s (elog_of t)
proof
  intro; have a "took k f R W s u" { assumption }; unfold_at a [took_def]
  apply tlift_in "f" "R" "W" "s" "u" "k" >> assumption
qed

define sys_conv lo hi (m0:num -> num) = conv
  (\s q. mpc s = q /\ fine (regs s) (memory s) /\ (!x. lo <= x /\ x < hi ==> memory s x = m0 x))
  (\s u. mpc u = regs s 30 /\ abi (regs u) (regs s))
  regs
  (\u. regs u 0)
  memory
  (\R W s n. stack R W (regs s) n /\ untouched W lo hi)
  (\s n p. regs s 31 <= p + n /\ p < regs s 31);

theorem sys_conv_parts [simp]: !lo hi m0.
  c_enter (sys_conv lo hi m0) = (\s q. mpc s = q /\ fine (regs s) (memory s) /\ (!x. lo <= x /\ x < hi ==> memory s x = m0 x)) /\
  c_leave (sys_conv lo hi m0) = (\s u. mpc u = regs s 30 /\ abi (regs u) (regs s)) /\
  c_args (sys_conv lo hi m0) = regs /\
  c_result (sys_conv lo hi m0) = (\u. regs u 0) /\
  c_mem (sys_conv lo hi m0) = memory /\
  c_room (sys_conv lo hi m0) = (\R W s n. stack R W (regs s) n /\ untouched W lo hi) /\
  c_own (sys_conv lo hi m0) = (\s n p. regs s 31 <= p + n /\ p < regs s 31)
proof intro; unfold [sys_conv_def]; simp qed
