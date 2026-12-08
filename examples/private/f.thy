define pel_f_code = Cons (Mov 15 30) (Cons (Mov 10 0) (Cons (Adr 14 20) (Cons (Blr 14) (Cons (Mov 0 9) (Cons (Mov 30 15) (Cons Ret Nil))))));

theorem pel_f_contract: !f q n. (!p. tame (f p)) /\ installed pel_f_code f q /\ q + pel_f_size < WORD /\
  meets2_any (arm f) (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) n pel_g_writes quiet (lift_z pel_g_spec) (q + pel_f_size) ==> meets f q (n + 96) pel_f_writes pel_f_spec
proof
  intro
  have ins "installed pel_f_code f q" { assumption }
  have i0 "f q = Mov 15 30" { unfold_at ins [pel_f_code_def, installed_def]; assumption }
  have i1 "f (q + 4) = Mov 10 0" { unfold_at ins [pel_f_code_def, installed_def]; assumption }
  have i2 "f (q + 4 + 4) = Adr 14 20" { unfold_at ins [pel_f_code_def, installed_def]; assumption }
  have i3 "f (q + 4 + 4 + 4) = Blr 14" { unfold_at ins [pel_f_code_def, installed_def]; assumption }
  have i4 "f (q + 4 + 4 + 4 + 4) = Mov 0 9" { unfold_at ins [pel_f_code_def, installed_def]; assumption }
  have i5 "f (q + 4 + 4 + 4 + 4 + 4) = Mov 30 15" { unfold_at ins [pel_f_code_def, installed_def]; assumption }
  have i6 "f (q + 4 + 4 + 4 + 4 + 4 + 4) = Ret" { unfold_at ins [pel_f_code_def, installed_def]; assumption }
  have e8 "q + 4 + 4 = q + 8" { arith }
  have e12 "q + 4 + 4 + 4 = q + 12" { arith }
  have e16 "q + 4 + 4 + 4 + 4 = q + 16" { arith }
  have e20 "q + 4 + 4 + 4 + 4 + 4 = q + 20" { arith }
  have e24 "q + 4 + 4 + 4 + 4 + 4 + 4 = q + 24" { arith }
  unfold_at i2 [e8]
  unfold_at i3 [e12]
  unfold_at i4 [e16]
  unfold_at i5 [e20]
  unfold_at i6 [e24]
  have j2 "f (q + 8) = Adr 14 20" { assumption }
  have j3 "f (q + 12) = Blr 14" { assumption }
  have j4 "f (q + 16) = Mov 0 9" { assumption }
  have j5 "f (q + 20) = Mov 30 15" { assumption }
  have j6 "f (q + 24) = Ret" { assumption }
  have sz "q + 28 < WORD" { have b "q + pel_f_size < WORD" { assumption }; unfold_at b [pel_f_size_def]; assumption }
  have mg "meets2_any (arm f) (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) n pel_g_writes quiet (lift_z pel_g_spec) (q + 28)"
    { have b "meets2_any (arm f) (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) n pel_g_writes quiet (lift_z pel_g_spec) (q + pel_f_size)" { assumption }; unfold_at b [pel_f_size_def]; assumption }
  have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
  have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small { arith } { arith } }
  have w3 "WADD (q + 8) 4 = q + 12" { apply wadd_small { arith } { arith } }
  have w3a "WADD (q + 8) 20 = q + 28" { apply wadd_small { arith } { arith } }
  have w4 "WADD (q + 12) 4 = q + 16" { apply wadd_small { arith } { arith } }
  have w5 "WADD (q + 16) 4 = q + 20" { apply wadd_small { arith } { arith } }
  have w6 "WADD (q + 20) 4 = q + 24" { apply wadd_small { arith } { arith } }
  have w21 "21 < WORD" { simp [WORD_def] }
  apply any_meets
  unfold [meets2_any_def, arm_std_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have fn "fine x0 x4" { have b "fine (regs s) (memory s)" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have wd "!y. (x0:num -> num) y < WORD" { unfold_at fn [fine_def]; assumption }
  have st "stack R W x0 (n + 96)" { have b "stack R W (regs s) (n + 96)" { assumption }; unfold_at b [se, regs_def]; assumption }
  have zz "lift_z pel_f_spec (\p. R p /\ ~(regs s 31 <= p + (n + 96) /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + (n + 96) /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
  have lo "x0 0 <= 20" { unfold_at zz [se, regs_def, lift_z_def, pel_f_spec_def, pel_f_call_def, contract_def, pel_f_requires_def]; assumption }
  have qf "!v. v = x0 0 + 1 /\ v < WORD ==> !h1. Q v h1 t" { unfold_at zz [se, regs_def, memory_def, lift_z_def, pel_f_spec_def, pel_f_call_def, contract_def, pel_f_ensures_def]; assumption }
  have u15 "UPDATE x0 15 (x0 30) 0 = x0 0" { apply update_same; arith }
  have s1 "step (Mach x0 x1 x2 q x4 x5 x6) f R W = Mach (UPDATE x0 15 (x0 30)) x1 x2 (q + 4) x4 x5 x6" { rewrite [step_def, i0, go_def, w1] }
  have s2 "step (Mach (UPDATE x0 15 (x0 30)) x1 x2 (q + 4) x4 x5 x6) f R W = Mach (UPDATE (UPDATE x0 15 (x0 30)) 10 (x0 0)) x1 x2 (q + 8) x4 x5 x6" { rewrite [step_def, i1, go_def, w2, u15] }
  have s3 "step (Mach (UPDATE (UPDATE x0 15 (x0 30)) 10 (x0 0)) x1 x2 (q + 8) x4 x5 x6) f R W = Mach (UPDATE (UPDATE (UPDATE x0 15 (x0 30)) 10 (x0 0)) 14 (q + 28)) x1 x2 (q + 12) x4 x5 x6" { rewrite [step_def, j2, go_def, w3, w3a] }
  have s4 "step (Mach (UPDATE (UPDATE (UPDATE x0 15 (x0 30)) 10 (x0 0)) 14 (q + 28)) x1 x2 (q + 12) x4 x5 x6) f R W = Mach (UPDATE (UPDATE (UPDATE (UPDATE x0 15 (x0 30)) 10 (x0 0)) 14 (q + 28)) 30 (q + 16)) x1 x2 (q + 28) x4 x5 x6" { rewrite [step_def, j3, go_def, w4, update_at] }
  obtain "?ra. ra = UPDATE (UPDATE (UPDATE (UPDATE x0 15 (x0 30)) 10 (x0 0)) 14 (q + 28)) 30 (q + 16)" { exists "UPDATE (UPDATE (UPDATE (UPDATE x0 15 (x0 30)) 10 (x0 0)) 14 (q + 28)) 30 (q + 16)"; simp }
  have rae "ra = UPDATE (UPDATE (UPDATE (UPDATE x0 15 (x0 30)) 10 (x0 0)) 14 (q + 28)) 30 (q + 16)" { assumption }
  have ra_keep "!y. ~(y = 15) /\ ~(y = 10) /\ ~(y = 14) /\ ~(y = 30) ==> ra y = x0 y" { intro; rewrite [rae]; simp [UPDATE_def]; simp [h1] }
  have ra10 "ra 10 = x0 0" { rewrite [rae]; simp [UPDATE_def] }
  have ra15 "ra 15 = x0 30" { rewrite [rae]; simp [UPDATE_def] }
  have ra30 "ra 30 = q + 16" { rewrite [rae]; simp [UPDATE_def] }
  have ra31 "ra 31 = x0 31" { apply ra_keep; conjs >> arith }
  have rafine "fine ra x4" { rewrite [rae]; apply fine_update >> { arith | assumption | apply wd | { apply fine_update >> { arith | assumption | apply wd | { apply fine_update >> { arith | assumption | apply wd | { apply fine_update >> { assumption | apply wd } } } } } } } }
  have sq1 "MOD (x0 31) 16 = 0" { have b "stack R W x0 (n + 96)" { assumption }; unfold_at b [stack_def]; assumption }
  have sq2 "n + 96 <= x0 31" { have b "stack R W x0 (n + 96)" { assumption }; unfold_at b [stack_def]; assumption }
  have sq3 "!x. x0 31 <= x + (n + 96) /\ x < x0 31 ==> R x /\ W x" { have b "stack R W x0 (n + 96)" { assumption }; unfold_at b [stack_def]; assumption }
  have rast "stack R W ra n" { unfold [stack_def]; rewrite [ra31]; conjs >> { assumption | arith | { intro; apply sq3 >> arith } } }
  obtain "?kg. ends (arm f R W) (quiet (\i. ra (i + 10)) x4 t) kg (\u t1. (mpc u = ra 30 /\ (!y. ~(y = 9) ==> regs u y = ra y)) /\ (regs u 9 = x0 0 + 1 /\ t1 = t) /\ (!p. ~(ra 31 <= p + n /\ p < ra 31) /\ ~pel_g_writes (\i. ra (i + 10)) p ==> memory u p = x4 p)) (Mach ra x1 x2 (q + 28) x4 x5 x6) t"
    { have a "?k. ends (arm f R W) (quiet (c_args (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) (Mach ra x1 x2 (q + 28) x4 x5 x6)) (c_mem (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) (Mach ra x1 x2 (q + 28) x4 x5 x6)) t) k (\v t1. c_leave (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) (Mach ra x1 x2 (q + 28) x4 x5 x6) v /\ (c_result (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) v = x0 0 + 1 /\ t1 = t) /\ (!p. ~c_own (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) (Mach ra x1 x2 (q + 28) x4 x5 x6) n p /\ ~pel_g_writes (c_args (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) (Mach ra x1 x2 (q + 28) x4 x5 x6)) p ==> c_mem (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) v p = c_mem (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) (Mach ra x1 x2 (q + 28) x4 x5 x6) p)) (Mach ra x1 x2 (q + 28) x4 x5 x6) t"
        { apply meets2_any_at "arm f" "arm_conv (\i. i + 10) 9 (\y. ~(y = 9))" "n" "pel_g_writes" "quiet" "lift_z pel_g_spec" "q + 28" "R" "W" "Mach ra x1 x2 (q + 28) x4 x5 x6" "t" "\v h1 t1. v = x0 0 + 1 /\ t1 = t" >> { assumption | {
            unfold [arm_conv_parts, mpc_def, regs_def, memory_def, lift_z_def, pel_g_spec_def, pel_g_call_def, contract_def, pel_g_requires_def, pel_g_ensures_def, ra10]
            conjs >> { assumption | arith | { intro; intro; split >> { simp | arith } } | simp } } } }
      unfold_at a [arm_conv_parts, regs_def, memory_def]; exists "k"; assumption }
  rewrite [se, regs_def, memory_def, pq]
  exists "4 + (kg + 3)"
  apply ends_sum "arm f R W" "quiet x0 x4 t" "4" "kg + 3" "4 + (kg + 3)" "\s1 t1. s1 = Mach ra x1 x2 (q + 28) x4 x5 x6 /\ t1 = t"
  { apply ends_le "3 + 1" >> { arith | { apply arm_step >> { { unfold [quiet_def] } | { rewrite [s1]
    apply ends_le "2 + 1" >> { arith | { apply arm_step >> { { unfold [quiet_def] } | { rewrite [s2]
    apply ends_le "1 + 1" >> { arith | { apply arm_step >> { { unfold [quiet_def] } | { rewrite [s3]
    apply ends_le "0 + 1" >> { arith | { apply arm_step >> { { unfold [quiet_def] } | { rewrite [s4]
    apply ends_rule1; rewrite [rae]; simp } } } } } } } } } } } } } } } } }
  { intro_as "s1" "t1"; intro
    have ss "s1 = Mach ra x1 x2 (q + 28) x4 x5 x6" { assumption }
    have tt "t1 = t" { assumption }
    rewrite [ss, tt]
    apply ends_sum "arm f R W" "quiet x0 x4 t" "kg" "3" "kg + 3" "\u t1. (mpc u = ra 30 /\ (!y. ~(y = 9) ==> regs u y = ra y)) /\ (regs u 9 = x0 0 + 1 /\ t1 = t) /\ (!p. ~(ra 31 <= p + n /\ p < ra 31) /\ ~pel_g_writes (\i. ra (i + 10)) p ==> memory u p = x4 p)"
    { apply ends_weak "arm f R W" "quiet (\i. ra (i + 10)) x4 t" "quiet x0 x4 t" "\u t1. (mpc u = ra 30 /\ (!y. ~(y = 9) ==> regs u y = ra y)) /\ (regs u 9 = x0 0 + 1 /\ t1 = t) /\ (!p. ~(ra 31 <= p + n /\ p < ra 31) /\ ~pel_g_writes (\i. ra (i + 10)) p ==> memory u p = x4 p)" >> { { unfold [quiet_def]; intro; assumption } | { intro1; intro1; intro; conjs >> assumption } | assumption } }
    { intro_as "u" "t2"; intro
      use mach_cases "u"
      have ue "u = Mach x0' x1' x2' x3' x4' x5' x6'" { assumption }
      have pu "x3' = q + 16" { have b "mpc u = ra 30" { assumption }; unfold_at b [ue, mpc_def, ra30]; assumption }
      have keep "!y. ~(y = 9) ==> x0' y = ra y" { have b "!y. ~(y = 9) ==> regs u y = ra y" { assumption }; unfold_at b [ue, regs_def]; assumption }
      have r9 "x0' 9 = x0 0 + 1" { have b "regs u 9 = x0 0 + 1" { assumption }; unfold_at b [ue, regs_def]; assumption }
      have t2e "t2 = t" { assumption }
      have fr "!p. ~(ra 31 <= p + n /\ p < ra 31) /\ ~pel_g_writes (\i. ra (i + 10)) p ==> x4' p = x4 p" { have b "!p. ~(ra 31 <= p + n /\ p < ra 31) /\ ~pel_g_writes (\i. ra (i + 10)) p ==> memory u p = x4 p" { assumption }; unfold_at b [ue, memory_def]; assumption }
      have x1'5 "x0' 15 = x0 30" { have b "x0' 15 = ra 15" { apply keep; arith }; rewrite [b, ra15] }
      have v15 "UPDATE x0' 0 (x0' 9) 15 = x0 30" { have b "UPDATE x0' 0 (x0' 9) 15 = x0' 15" { apply update_same; arith }; rewrite [b, x1'5] }
      have t5 "step (Mach x0' x1' x2' (q + 16) x4' x5' x6') f R W = Mach (UPDATE x0' 0 (x0' 9)) x1' x2' (q + 20) x4' x5' x6'" { rewrite [step_def, j4, go_def, w5] }
      have t6 "step (Mach (UPDATE x0' 0 (x0' 9)) x1' x2' (q + 20) x4' x5' x6') f R W = Mach (UPDATE (UPDATE x0' 0 (x0' 9)) 30 (x0 30)) x1' x2' (q + 24) x4' x5' x6'" { rewrite [step_def, j5, go_def, w6, v15] }
      have t7 "step (Mach (UPDATE (UPDATE x0' 0 (x0' 9)) 30 (x0 30)) x1' x2' (q + 24) x4' x5' x6') f R W = Mach (UPDATE (UPDATE x0' 0 (x0' 9)) 30 (x0 30)) x1' x2' (x0 30) x4' x5' x6'" { rewrite [step_def, j6, go_def, update_at] }
      rewrite [ue, pu, t2e]
      apply ends_le "2 + 1" >> { arith | { apply arm_step >> { { unfold [quiet_def] } | { rewrite [t5]
      apply ends_le "1 + 1" >> { arith | { apply arm_step >> { { unfold [quiet_def] } | { rewrite [t6]
      apply ends_le "0 + 1" >> { arith | { apply arm_step >> { { unfold [quiet_def] } | { rewrite [t7]
      apply ends_rule1
      simp [mpc_def, regs_def, memory_def]
      conjs >> {
      { unfold [abi_def]; intro1; intro
        have big "16 <= y" { cases "192 <= y" { arith } { have d "16 <= y /\ y < 64 \/ 192 <= y" { assumption }; cases d { arith } { absurd } } }
        cases "y = 30"
        { have x3'0 "y = 30" { assumption }; rewrite [x3'0, update_at] }
        { have n30 "~(y = 30)" { assumption }
          have n0 "~(y = 0)" { arith }
          have n9 "~(y = 9)" { arith }
          have a1 "UPDATE (UPDATE x0' 0 (x0 0 + 1)) 30 (x0 30) y = UPDATE x0' 0 (x0 0 + 1) y" { apply update_same; assumption }
          have a2 "UPDATE x0' 0 (x0 0 + 1) y = x0' y" { apply update_same; assumption }
          rewrite [a1, a2]
          have b "x0' y = ra y" { apply keep; assumption }
          have c "ra y = x0 y" { apply ra_keep; conjs >> arith }
          rewrite [b, c] } } |
      { have a "UPDATE (UPDATE x0' 0 (x0 0 + 1)) 30 (x0 30) 0 = x0 0 + 1" { have b "UPDATE (UPDATE x0' 0 (x0 0 + 1)) 30 (x0 30) 0 = UPDATE x0' 0 (x0 0 + 1) 0" { apply update_same; arith }; rewrite [b, update_at] }
        rewrite [a]; apply qf >> { simp | arith } } |
      { intro1; intro
        have no "~(x0 31 <= p + (n + 96) /\ p < x0 31)" { assumption }
        apply fr
        { rewrite [ra31]; intro; have yes "x0 31 <= p + (n + 96) /\ p < x0 31" { split >> arith }; absurd }
        { apply pel_g_reads_only } } } } } } } } } } } } } } } }
    { arith } }
  { arith }
qed
