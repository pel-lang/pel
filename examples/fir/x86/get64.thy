define xget64_bytes = Byte 72 (Byte 139 (Byte 4 (Byte 23 (Byte 195 End))));

theorem pel_get64_x86: !q n. q + 5 < WORD ==>
  meets2 xm (x86_conv xget64_bytes) n pel_get64_writes quiet (lift_z pel_get64_spec) q
proof
  intro
  unfold [meets2_def, x86_conv_def]
  simp []
  intro
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { simp_at h2 [se, mpc_def]; assumption }
  have fi "fine x0 x4" { simp_at h3 [se, regs_def, memory_def]; assumption }
  have ld "loaded xget64_bytes x4 q" { simp_at h4 [se, memory_def]; assumption }
  have sp1 "x0 4 + 8 < WORD" { simp_at h6 [se, regs_def]; assumption }
  have rr "!p. x0 4 <= p + n /\ p < x0 4 + 8 ==> R p" { simp_at h7 [se, regs_def]; assumption }
  have zz "lift_z pel_get64_spec (\p. R p /\ ~(x0 4 <= p + n /\ p < x0 4 + 8)) (\p. W p /\ ~(x0 4 <= p + n /\ p < x0 4 + 8)) (\i. x0 (xarg i)) x4 t Q" { simp_at h10 [se, regs_def, memory_def]; assumption }
  unfold_at zz [lift_z_def, pel_get64_spec_def, pel_get64_call_def, contract_def, pel_get64_requires_def, pel_get64_ensures_def, reads_def]
  have a0 "xarg 0 = 7" { simp [xarg_def] }
  have a1 "xarg 1 = 6" { simp [xarg_def] }
  have a2 "xarg 2 = 2" { simp [xarg_def] }
  have len "sq_len s_b = x0 6" { simp_at h12 [a1]; assumption }
  have top "x0 7 + x0 6 < WORD" { simp_at h13 [a0, a1]; assumption }
  have rd "!i. i < x0 6 ==> (R (x0 7 + i) /\ ~(x0 4 <= x0 7 + i + n /\ x0 7 + i < x0 4 + 8)) /\ x4 (x0 7 + i) = sq_at s_b i" { simp_at h14 [a0, a1]; assumption }
  have inb "x0 2 + 8 <= x0 6" { simp_at h16 [a2, len]; assumption }
  have post "!v. v = spec_bits64 s_b (x0 2) /\ v < WORD ==> (!h1. Q v h1 t)" { intro; have g "v = spec_bits64 s_b (x0 (xarg 2)) /\ v < WORD" { rewrite [a2]; split >> assumption }; note w h17 "v"; have w2 "!h1. Q v h1 t" { apply w >> { { rewrite [a2]; assumption } | assumption } }; apply w2 }
  unfold_at ld [xget64_bytes_def, loaded_def]
  have b0 "x4 q = 72" { assumption }
  have b1 "x4 (q + 1) = 139" { assumption }
  have b2 "x4 (q + 2) = 4" { have e "q + 2 = q + 1 + 1" { arith }; rewrite [e]; assumption }
  have b3 "x4 (q + 3) = 23" { have e "q + 3 = q + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have b4 "x4 (q + 4) = 195" { have e "q + 4 = q + 1 + 1 + 1 + 1" { arith }; rewrite [e]; assumption }
  have f0 "xfetch x4 q = XLoadq 0 7 2" { unfold [xfetch_def, xdecode_def]; rewrite [b0, b1, b2, b3]; simp }
  have f1 "xfetch x4 (q + 4) = XRet" { unfold [xfetch_def, xdecode_def]; rewrite [b4]; simp }
  have w4 "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have wa "WADD (x0 7) (x0 2) = x0 7 + x0 2" { apply wadd_small >> arith }
  have rdj "!j. j < 8 ==> R (x0 7 + x0 2 + j) /\ x4 (x0 7 + x0 2 + j) = sq_at s_b (x0 2 + j)" {
    intro
    have k "x0 2 + j < x0 6" { arith }
    note t rd "x0 2 + j"
    have u "(R (x0 7 + (x0 2 + j)) /\ ~(x0 4 <= x0 7 + (x0 2 + j) + n /\ x0 7 + (x0 2 + j) < x0 4 + 8)) /\ x4 (x0 7 + (x0 2 + j)) = sq_at s_b (x0 2 + j)" { apply t; assumption }
    have e "x0 7 + x0 2 + j = x0 7 + (x0 2 + j)" { arith }
    rewrite [e]; cases u; cases h18; split >> assumption }
  have c1 "x0 7 + x0 2 + 8 < WORD /\ (!j. j < 8 ==> R (x0 7 + x0 2 + j))" { split { arith } { intro; note t rdj "j"; have u "R (x0 7 + x0 2 + j) /\ x4 (x0 7 + x0 2 + j) = sq_at s_b (x0 2 + j)" { apply t; assumption }; cases u; assumption } }
  have c2 "x0 4 + 8 < WORD /\ (!j. j < 8 ==> R (x0 4 + j))" { split { assumption } { intro; apply rr; arith } }
  rewrite [se, pq]
  apply xm_step { unfold [quiet_def] }
  simp [xstep_def, f0, xgo_def, wa, c1, w4]
  apply xm_step { unfold [quiet_def] }
  simp [xstep_def, f1, xgo_def, UPDATE_def, c2]
  apply evs_rule1
  simp [mpc_def, regs_def, memory_def, UPDATE_def]
  have val "load 8 x4 (x0 7 + x0 2) = spec_bits64 s_b (x0 2)" {
    note j0 rdj "0"; note j1 rdj "1"; note j2 rdj "2"; note j3 rdj "3"; note j4 rdj "4"; note j5 rdj "5"; note j6 rdj "6"; note j7 rdj "7"
    have k0 "x4 (x0 7 + x0 2) = sq_at s_b (x0 2)" { have u "R (x0 7 + x0 2 + 0) /\ x4 (x0 7 + x0 2 + 0) = sq_at s_b (x0 2 + 0)" { apply j0; arith }; simp_at u []; assumption }
    have k1 "x4 (x0 7 + x0 2 + 1) = sq_at s_b (x0 2 + 1)" { have u "R (x0 7 + x0 2 + 1) /\ x4 (x0 7 + x0 2 + 1) = sq_at s_b (x0 2 + 1)" { apply j1; arith }; cases u; assumption }
    have k2 "x4 (x0 7 + x0 2 + 2) = sq_at s_b (x0 2 + 2)" { have u "R (x0 7 + x0 2 + 2) /\ x4 (x0 7 + x0 2 + 2) = sq_at s_b (x0 2 + 2)" { apply j2; arith }; cases u; assumption }
    have k3 "x4 (x0 7 + x0 2 + 3) = sq_at s_b (x0 2 + 3)" { have u "R (x0 7 + x0 2 + 3) /\ x4 (x0 7 + x0 2 + 3) = sq_at s_b (x0 2 + 3)" { apply j3; arith }; cases u; assumption }
    have k4 "x4 (x0 7 + x0 2 + 4) = sq_at s_b (x0 2 + 4)" { have u "R (x0 7 + x0 2 + 4) /\ x4 (x0 7 + x0 2 + 4) = sq_at s_b (x0 2 + 4)" { apply j4; arith }; cases u; assumption }
    have k5 "x4 (x0 7 + x0 2 + 5) = sq_at s_b (x0 2 + 5)" { have u "R (x0 7 + x0 2 + 5) /\ x4 (x0 7 + x0 2 + 5) = sq_at s_b (x0 2 + 5)" { apply j5; arith }; cases u; assumption }
    have k6 "x4 (x0 7 + x0 2 + 6) = sq_at s_b (x0 2 + 6)" { have u "R (x0 7 + x0 2 + 6) /\ x4 (x0 7 + x0 2 + 6) = sq_at s_b (x0 2 + 6)" { apply j6; arith }; cases u; assumption }
    have k7 "x4 (x0 7 + x0 2 + 7) = sq_at s_b (x0 2 + 7)" { have u "R (x0 7 + x0 2 + 7) /\ x4 (x0 7 + x0 2 + 7) = sq_at s_b (x0 2 + 7)" { apply j7; arith }; cases u; assumption }
    rewrite [load8, k0, k1, k2, k3, k4, k5, k6, k7, spec_bits64_def]
    arith }
  have byt "!p. x4 p < 256" { unfold_at fi [fine_def]; assumption }
  have small "load 8 x4 (x0 7 + x0 2) < WORD" {
    rewrite [load8]
    note y0 byt "x0 7 + x0 2"; note y1 byt "x0 7 + x0 2 + 1"; note y2 byt "x0 7 + x0 2 + 2"; note y3 byt "x0 7 + x0 2 + 3"; note y4 byt "x0 7 + x0 2 + 4"; note y5 byt "x0 7 + x0 2 + 5"; note y6 byt "x0 7 + x0 2 + 6"; note y7 byt "x0 7 + x0 2 + 7"
    unfold [WORD_def]; arith }
  have pre "load 8 x4 (x0 7 + x0 2) = spec_bits64 s_b (x0 2) /\ load 8 x4 (x0 7 + x0 2) < WORD" { split >> assumption }
  have fin "!h1. Q (load 8 x4 (x0 7 + x0 2)) h1 t" { use post "load 8 x4 (x0 7 + x0 2)"; assumption }
  conjs >> { { intro1; intro1; apply xkept_upd; assumption } | { apply fin } }
qed
