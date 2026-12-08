define pel_g_code = Cons (Addi 9 10 1) (Cons Ret Nil);

theorem pel_g_contract: !f q n. installed pel_g_code f q /\ q + pel_g_size < WORD ==>
  meets2_any (arm f) (arm_conv (\i. i + 10) 9 (\y. ~(y = 9))) n pel_g_writes quiet (lift_z pel_g_spec) q
proof
  intro
  have ins "installed pel_g_code f q" { assumption }
  have i0 "f q = Addi 9 10 1" { unfold_at ins [pel_g_code_def, installed_def]; assumption }
  have i1 "f (q + 4) = Ret" { unfold_at ins [pel_g_code_def, installed_def]; assumption }
  have sz "q + 8 < WORD" { have b "q + pel_g_size < WORD" { assumption }; unfold_at b [pel_g_size_def]; assumption }
  unfold [meets2_any_def, arm_conv_parts]; intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have b "mpc s = q" { assumption }; unfold_at b [se, mpc_def]; assumption }
  have fn "fine x0 x4" { have b "fine (regs s) (memory s)" { assumption }; unfold_at b [se, regs_def, memory_def]; assumption }
  have wd "!y. (x0:num -> num) y < WORD" { unfold_at fn [fine_def]; assumption }
  have zz "lift_z pel_g_spec (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\i. regs s (i + 10)) (memory s) t Q" { assumption }
  have lo "x0 10 <= 20" { unfold_at zz [se, regs_def, lift_z_def, pel_g_spec_def, pel_g_call_def, contract_def, pel_g_requires_def]; assumption }
  have qq "!v. v = x0 10 + 1 /\ v < WORD ==> !h1. Q v h1 t" { unfold_at zz [se, regs_def, lift_z_def, pel_g_spec_def, pel_g_call_def, contract_def, pel_g_ensures_def]; assumption }
  have w4 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
  have w21 "21 < WORD" { simp [WORD_def] }
  have wv "WADD (x0 10) 1 = x0 10 + 1" { apply wadd_small { simp } { arith } }
  rewrite [se, regs_def, memory_def, pq]
  exists "0 + 1 + 1"
  apply arm_step >> { { unfold [quiet_def] } | {
    rewrite [step_def, i0, go_def, w4]
    apply ends_le "0 + 1" >> { arith | { apply arm_step >> { { unfold [quiet_def] } | {
      rewrite [step_def, i1, go_def]
      apply ends_rule1
      simp [mpc_def, regs_def, memory_def, UPDATE_def, wv]
      conjs >> { simp | { apply qq >> { simp | arith } } } } } } } } }
qed
