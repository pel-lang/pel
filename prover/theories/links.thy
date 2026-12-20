define pick2 (Z:(num -> bool) -> (num -> bool) -> (num -> num) -> (num -> num) -> elog -> (num -> (num -> num) -> elog -> bool) -> bool) Y U V (a:num -> num) h t Q =
  (a 7 = 0 /\ Z U V a h t Q) \/ (~(a 7 = 0) /\ Y U V (UPDATE a 7 (DIFF (a 7) 1)) h t Q);

define pickA (A1:(num -> num) -> (num -> num) -> elog -> elog -> bool) A2 (a:num -> num) h t t1 =
  (a 7 = 0 /\ A1 a h t t1) \/ (~(a 7 = 0) /\ A2 (UPDATE a 7 (DIFF (a 7) 1)) h t t1);

define refl_ok (A:(num -> num) -> (num -> num) -> elog -> elog -> bool) = !a h t. A a h t t;

theorem quiet_refl: refl_ok quiet
proof unfold [refl_ok_def, quiet_def]; intro; simp qed

theorem pickA_quiet: pickA quiet quiet = quiet
proof
  ext; ext; ext; ext; unfold [pickA_def, quiet_def]
  cases "x 7 = 0" >> simp
qed

theorem pick2_lift: !Z Y. pick2 (lift_z Z) (lift_z Y) = lift_z (pick Z Y)
proof
  intro; ext; ext; ext; ext; ext; ext; unfold [pick2_def, lift_z_def, pick_def]
qed

theorem abi_link: !k s r. abi k s /\ abi s r ==> abi k r
proof
  intro; unfold [abi_def]; intro1; intro
  have a "abi k s" { assumption }
  have b "abi s r" { assumption }
  unfold_at a [abi_def]; unfold_at b [abi_def]
  have x "k y = s y" { apply h4; assumption }
  have z "s y = r y" { apply h5; assumption }
  rewrite [x, z]
qed

theorem abi_upd: !r d v. d < 16 ==> abi (UPDATE r d v) r
proof
  intro; unfold [abi_def]; intro1; intro
  have ne "~(y = d)" { intro; cases h2 >> arith }
  apply update_same; assumption
qed

theorem pick2_any: !f q s n M1 M2 A1 A2 Z Y.
  selector s f q /\ q + 12 + s < WORD /\ refl_ok A1 /\ refl_ok A2 /\
  meets2_any (arm f) arm_std n M1 A1 Z (q + 12) /\ meets2_any (arm f) arm_std n M2 A2 Y (q + 12 + s) ==>
  meets2_any (arm f) arm_std n (pickm M1 M2) (pickA A1 A2) (pick2 Z Y) q
proof
  intro
  have code "selector s f q" { assumption }
  unfold_at code [selector_def, installed_def]
  have i1 "f q = Cbz 7 12" { assumption }
  have e2 "q + 4 + 4 = q + 8" { arith }
  have i2 "f (q + 4) = Subi 7 7 1" { assumption }
  have i3a "f (q + 4 + 4) = Branch (4 + s)" { assumption }
  unfold_at i3a [e2]
  have i3 "f (q + 8) = Branch (4 + s)" { assumption }
  have r1 "!a h t. A1 a h t t" { have x "refl_ok A1" { assumption }; unfold_at x [refl_ok_def]; assumption }
  have r2 "!a h t. A2 a h t t" { have x "refl_ok A2" { assumption }; unfold_at x [refl_ok_def]; assumption }
  have mz "meets2_any (arm f) arm_std n M1 A1 Z (q + 12)" { assumption }
  have my "meets2_any (arm f) arm_std n M2 A2 Y (q + 12 + s)" { assumption }
  unfold [meets2_any_def, arm_std_parts]; intro
  use mach_cases "s'"
  have se "s' = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have a "mpc s' = q" { assumption }; unfold_at a [se, mpc_def]; assumption }
  have fn "fine x0 x4" { have a "fine (regs s') (memory s')" { assumption }; unfold_at a [se, regs_def, memory_def]; assumption }
  have st "stack R W x0 n" { have a "stack R W (regs s') n" { assumption }; unfold_at a [se, regs_def]; assumption }
  have pk "pick2 Z Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q"
    { have a "pick2 Z Y (\p. R p /\ ~(regs s' 31 <= p + n /\ p < regs s' 31)) (\p. W p /\ ~(regs s' 31 <= p + n /\ p < regs s' 31)) (regs s') (memory s') t Q" { assumption }
      unfold_at a [se, regs_def, memory_def]; assumption }
  unfold_at pk [pick2_def]
  have either "(x0 7 = 0 /\ Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q) \/ (~(x0 7 = 0) /\ Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 7 (DIFF (x0 7) 1)) x4 t Q)" { assumption }
  have words "!y. (x0:num -> num) y < WORD" { unfold_at fn [fine_def]; assumption }
  rewrite [se, regs_def, memory_def, pq]
  cases "x0 7 = 0"
  { have zero "x0 7 = 0" { assumption }
    have zz "Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q" { cases either { assumption } { absurd } }
    have w "WADD q 12 = q + 12" { apply wadd_small { simp } { arith } }
    have s1 "step (Mach x0 x1 x2 q x4 x5 x6) f R W = Mach x0 x1 x2 (q + 12) x4 x5 x6" { rewrite [step_def, i1, go_def, zero, w]; simp }
    obtain "?k. ends (arm f R W) (A1 x0 x4 t) k (\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M1 x0 p ==> memory u p = x4 p)) (Mach x0 x1 x2 (q + 12) x4 x5 x6) t"
      { have a "?k. ends (arm f R W) (A1 (c_args arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6)) (c_mem arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6)) t) k (\v t1. c_leave arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6) v /\ Q (c_result arm_std v) (c_mem arm_std v) t1 /\ (!p. ~c_own arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6) n p /\ ~M1 (c_args arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6)) p ==> c_mem arm_std v p = c_mem arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6) p)) (Mach x0 x1 x2 (q + 12) x4 x5 x6) t"
          { apply meets2_any_at "arm f" "arm_std" "n" "M1" "A1" "Z" "q + 12" >> { assumption | { simp [arm_std_parts, mpc_def, regs_def, memory_def]; conjs >> assumption } } }
        simp_at a [arm_std_parts, regs_def, memory_def]; exists "k"; assumption }
    exists "k + 1"
    apply ends_det "arm f R W" "\s. step s f R W" >> { apply arm_det | { unfold [pickA_def]; left; split { assumption } { apply r1 } } | {
      simp [s1]
      apply ends_weak "arm f R W" "A1 x0 x4 t" "pickA A1 A2 x0 x4 t" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M1 x0 p ==> memory u p = x4 p)"
        { intro; unfold [pickA_def]; left; split >> assumption }
           { intro_as "v" "t1"; take "post"; unfold_at post []
               have fr "!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M1 x0 p ==> memory v p = x4 p" { assumption }
               conjs >> { assumption | { intro1; intro; apply fr { assumption } { intro; have no "~pickm M1 M2 x0 p" { assumption }; simp_at no [pickm_def, zero] } } } }
           { assumption } } }
  }
  { have nf "~(x0 7 = 0)" { assumption }
    have yy "Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 7 (DIFF (x0 7) 1)) x4 t Q" { cases either { absurd } { assumption } }
    have one "1 <= x0 7" { note zo zero_or_more "x0 7"; cases zo { absurd } { assumption } }
    note dd diff_spec "x0 7" "1"
    note r7 words "7"
    have sub "WSUB (x0 7) 1 = DIFF (x0 7) 1" { apply wsub_small { arith } { assumption } }
    have dl "DIFF (x0 7) 1 < WORD" { arith }
    clear dd
    obtain "?u. u = UPDATE x0 7 (DIFF (x0 7) 1)" { exists "UPDATE x0 7 (DIFF (x0 7) 1)"; simp }
    have ud "u = UPDATE x0 7 (DIFF (x0 7) 1)" { assumption }
    have back "UPDATE x0 7 (DIFF (x0 7) 1) = u" { rewrite [ud] }
    unfold_at yy [back]
    have uo "!y. ~(y = 7) ==> u y = x0 y" { intro; rewrite [ud]; apply update_same; assumption }
    have u31 "u 31 = x0 31" { apply uo; simp }
    have u30 "u 30 = x0 30" { apply uo; simp }
    have fu "fine u x4"
      { unfold_at fn [fine_def]; unfold [fine_def]; split
        { intro; cases "y = 7"
          { have e "y = 7" { assumption }; rewrite [e, ud, update_at]; assumption }
          { note e uo "y"; rewrite [e]; apply words } }
        { assumption } }
    have su "stack R W u n" { unfold_at st [stack_def]; unfold [stack_def, u31]; conjs >> assumption }
    have abu "abi u x0" { rewrite [ud]; apply abi_upd; arith }
    clear ud
    have w1 "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
    have w2 "WADD (q + 4) 4 = q + 8" { apply wadd_small { arith } { arith } }
    have w3 "WADD (q + 8) (4 + s) = q + 12 + s" { apply wadd_small { arith } { assumption } }
    have no "x0 7 = 0 <=> F" { split { intro; absurd } { intro; absurd } }
    have s1 "step (Mach x0 x1 x2 q x4 x5 x6) f R W = Mach x0 x1 x2 (q + 4) x4 x5 x6" { rewrite [step_def, i1, go_def, no, cond_false, w1] }
    have s2 "step (Mach x0 x1 x2 (q + 4) x4 x5 x6) f R W = Mach u x1 x2 (q + 8) x4 x5 x6" { rewrite [step_def, i2, go_def, sub, back, w2] }
    have s3 "step (Mach u x1 x2 (q + 8) x4 x5 x6) f R W = Mach u x1 x2 (q + 12 + s) x4 x5 x6" { rewrite [step_def, i3, go_def, w3] }
    obtain "?k. ends (arm f R W) (A2 u x4 t) k (\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ Q (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory v p = x4 p)) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) t"
      { have a "?k. ends (arm f R W) (A2 (c_args arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) (c_mem arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) t) k (\v t1. c_leave arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6) v /\ Q (c_result arm_std v) (c_mem arm_std v) t1 /\ (!p. ~c_own arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6) n p /\ ~M2 (c_args arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) p ==> c_mem arm_std v p = c_mem arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6) p)) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) t"
          { apply meets2_any_at "arm f" "arm_std" "n" "M2" "A2" "Y" "q + 12 + s" >> { assumption | { rewrite [arm_std_parts, mpc_def, regs_def, memory_def, u31]; conjs >> { assumption | arith } } } }
        unfold_at a [arm_std_parts, regs_def, memory_def]; exists "k"; assumption }
    have gt "pickA A1 A2 x0 x4 t t" { unfold [pickA_def]; right; split { assumption } { rewrite [back]; apply r2 } }
    exists "k + 1 + 1 + 1"
    apply ends_det "arm f R W" "\s. step s f R W" >> { apply arm_det | assumption | {
      rewrite [s1]
      apply ends_det "arm f R W" "\s. step s f R W" >> { apply arm_det | assumption | {
        rewrite [s2]
        apply ends_det "arm f R W" "\s. step s f R W" >> { apply arm_det | assumption | {
          rewrite [s3]
          apply ends_weak "arm f R W" "A2 u x4 t" "pickA A1 A2 x0 x4 t" "\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ Q (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory v p = x4 p)"
            { intro; unfold [pickA_def]; right; split { assumption } { rewrite [back]; assumption } }
               { intro_as "v" "t1"; take "post"; unfold_at post []
                   have pc "mpc v = u 30" { assumption }
                   have fr "!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory v p = x4 p" { assumption }
                   conjs
                   { rewrite [pc, u30] }
                   { apply abi_link "regs v" "u" "x0" >> assumption }
                   { assumption }
                   { intro1; intro; apply fr { rewrite [u31]; assumption } { intro; have np "~pickm M1 M2 x0 p" { assumption }; have yes "pickm M1 M2 x0 p" { unfold [pickm_def]; right; split { assumption } { rewrite [back]; assumption } }; absurd } } }
               { assumption } } } } } } }
  }
qed

theorem pick2_lifted_any: !f q s n M1 M2 Z Y.
  selector s f q /\ q + 12 + s < WORD /\
  meets2_any (arm f) arm_std n M1 quiet (lift_z Z) (q + 12) /\ meets2_any (arm f) arm_std n M2 quiet (lift_z Y) (q + 12 + s) ==>
  meets2_any (arm f) arm_std n (pickm M1 M2) quiet (lift_z (pick Z Y)) q
proof
  intro
  have u "meets2_any (arm f) arm_std n (pickm M1 M2) (pickA quiet quiet) (pick2 (lift_z Z) (lift_z Y)) q"
    { apply pick2_any "f" "q" "s" >> { assumption | apply quiet_refl } }
  unfold_at u [pick2_lift, pickA_quiet]; assumption
qed

theorem stub_any: !f q n M A Z C. installed (Cons (Branch 4) Nil) f q /\ q + 4 < WORD /\ pcmove C /\ refl_ok A /\
  meets2_any (arm f) C n M A Z (q + 4) ==> meets2_any (arm f) C n M A Z q
proof
  intro
  have ins "installed (Cons (Branch 4) Nil) f q" { assumption }
  unfold_at ins [installed_def]
  have pm "pcmove C" { assumption }
  unfold_at pm [pcmove_def]
  have pm2 "!s q p. c_enter C s q /\ p < WORD ==> c_enter C (setpc s p) p /\ c_args C (setpc s p) = c_args C s /\ c_mem C (setpc s p) = c_mem C s /\ c_own C (setpc s p) = c_own C s /\ (!R W n. c_room C R W (setpc s p) n <=> c_room C R W s n) /\ (!u. c_leave C (setpc s p) u <=> c_leave C s u)" { assumption }
  have pm1 "!s q. c_enter C s q ==> mpc s = q" { assumption }
  have r1 "!a h t. A a h t t" { have x "refl_ok A" { assumption }; unfold_at x [refl_ok_def]; assumption }
  have m "meets2_any (arm f) C n M A Z (q + 4)" { assumption }
  unfold [meets2_any_def]; intro
  have en "c_enter C s q" { assumption }
  have w "WADD q 4 = q + 4" { apply wadd_small { simp } { arith } }
  have mv "c_enter C (setpc s (q + 4)) (q + 4) /\ c_args C (setpc s (q + 4)) = c_args C s /\ c_mem C (setpc s (q + 4)) = c_mem C s /\ c_own C (setpc s (q + 4)) = c_own C s /\ (!R W n. c_room C R W (setpc s (q + 4)) n <=> c_room C R W s n) /\ (!u. c_leave C (setpc s (q + 4)) u <=> c_leave C s u)"
    { apply pm2 "s" "q" "q + 4" >> { assumption | arith } }
  unfold_at mv []
  have ea "c_args C (setpc s (q + 4)) = c_args C s" { assumption }
  have em "c_mem C (setpc s (q + 4)) = c_mem C s" { assumption }
  have eo "c_own C (setpc s (q + 4)) = c_own C s" { assumption }
  have er "!R W n. c_room C R W (setpc s (q + 4)) n <=> c_room C R W s n" { assumption }
  have el "!u. c_leave C (setpc s (q + 4)) u <=> c_leave C s u" { assumption }
  have pcq "mpc s = q" { apply pm1; assumption }
  obtain "?k. ends (arm f R W) (A (c_args C s) (c_mem C s) t) k (\u t1. c_leave C s u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C s n p /\ ~M (c_args C s) p ==> c_mem C u p = c_mem C s p)) (setpc s (q + 4)) t"
    { have a "?k. ends (arm f R W) (A (c_args C (setpc s (q + 4))) (c_mem C (setpc s (q + 4))) t) k (\u t1. c_leave C (setpc s (q + 4)) u /\ Q (c_result C u) (c_mem C u) t1 /\ (!p. ~c_own C (setpc s (q + 4)) n p /\ ~M (c_args C (setpc s (q + 4))) p ==> c_mem C u p = c_mem C (setpc s (q + 4)) p)) (setpc s (q + 4)) t"
        { apply meets2_any_at "arm f" "C" "n" "M" "A" "Z" "q + 4" >> { assumption | { rewrite [ea, em, eo, er]; assumption } } }
      unfold_at a [ea, em, eo, el]; exists "k"; assumption }
  exists "k + 1"
  apply ends_det "arm f R W" "\s. step s f R W" >> { apply arm_det | apply r1 | {
    have st "step s f R W = setpc s (q + 4)" { use mach_cases "s"; have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }; have e "x3 = q" { have a "mpc s = q" { assumption }; unfold_at a [se, mpc_def]; assumption }; rewrite [se, step_def, setpc_def, e, h6, go_def, w] }
    simp [st]; assumption } }
qed

theorem arm_step: !f R W (G:'t -> bool) k P s (t:'t). G t ==> ends (arm f R W) G k P (step s f R W) t ==> ends (arm f R W) G (k + 1) P s t
proof
  intro; apply ends_det "arm f R W" "\s:mach. step s f R W" >> { apply arm_det | assumption | { simp []; assumption } }
qed

theorem to_any: !f C n M (A:(num -> num) -> (num -> num) -> 't -> 't -> bool) Z q.
  meets2 (arm f) C n M A Z q ==> meets2_any (arm f) C n M A Z q
proof intro; apply det_any "arm f" "\R W s. step s f R W" >> { { intro; apply det_arm } | assumption } qed

theorem lift2: !f q n M Z. meets f q n M Z ==> meets2 (arm f) arm_std n M quiet (lift_z Z) q
proof intro; apply any_meets2; apply meets_any; assumption qed

theorem low2: !f q n M Z. meets2 (arm f) arm_std n M quiet (lift_z Z) q ==> meets f q n M Z
proof intro; apply any_meets; apply to_any; assumption qed

theorem pick2_meets2: !f q s n M1 M2 A1 A2 Z Y.
  selector s f q /\ q + 12 + s < WORD /\ refl_ok A1 /\ refl_ok A2 /\
  meets2 (arm f) arm_std n M1 A1 Z (q + 12) /\ meets2 (arm f) arm_std n M2 A2 Y (q + 12 + s) ==>
  meets2 (arm f) arm_std n (pickm M1 M2) (pickA A1 A2) (pick2 Z Y) q
proof
  intro; apply any_meets2; apply pick2_any "f" "q" "s" >> { assumption | { apply to_any; assumption } }
qed

theorem pick2_lifted: !f q s n M1 M2 Z Y.
  selector s f q /\ q + 12 + s < WORD /\
  meets2 (arm f) arm_std n M1 quiet (lift_z Z) (q + 12) /\ meets2 (arm f) arm_std n M2 quiet (lift_z Y) (q + 12 + s) ==>
  meets2 (arm f) arm_std n (pickm M1 M2) quiet (lift_z (pick Z Y)) q
proof
  intro; apply any_meets2; apply pick2_lifted_any "f" "q" "s" >> { assumption | { apply to_any; assumption } }
qed

theorem stub2: !f q n M A Z C. installed (Cons (Branch 4) Nil) f q /\ q + 4 < WORD /\ pcmove C /\ refl_ok A /\
  meets2 (arm f) C n M A Z (q + 4) ==> meets2 (arm f) C n M A Z q
proof
  intro; apply any_meets2; apply stub_any >> { assumption | { apply to_any; assumption } }
qed

theorem deeper2: !f q n m M Z. meets2 (arm f) arm_std n M quiet (lift_z Z) q /\ n <= m /\ grows Z ==>
  meets2 (arm f) arm_std m M quiet (lift_z Z) q
proof
  intro; apply lift2; apply meets_deeper "f" "q" "n" >> { { apply low2; assumption } | assumption }
qed

theorem none2: !f q. meets2 (arm f) arm_std 0 none_writes quiet (lift_z none_spec) q
proof intro; apply lift2; apply meets_none qed

theorem pick8_lifted: !f q s n M1 M2 Z Y.
  selector8 s f q /\ q + 12 + s < WORD /\
  meets2 (arm f) arm_std n M1 quiet (lift_z Z) (q + 12) /\ meets2 (arm f) arm_std n M2 quiet (lift_z Y) (q + 12 + s) ==>
  meets2 (arm f) arm_std n (pickm8 M1 M2) quiet (lift_z (pick8 Z Y)) q
proof
  intro; apply lift2; apply pick8_meets "f" "q" "s" >> { assumption | { apply low2; assumption } }
qed
