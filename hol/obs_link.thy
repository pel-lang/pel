theorem far_o: !f q k n M Z (L:(num -> num) -> seq -> seq). installed (Cons (Branch k) Nil) f q /\ q + k < WORD /\
  meets2 (oarm f) arm_std n M obs_any (obs_z Z L) (q + k) ==> meets2 (oarm f) arm_std n M obs_any (obs_z Z (\a o. L a (SCons q o))) q
proof
  intro
  have ins "installed (Cons (Branch k) Nil) f q" { assumption }
  unfold_at ins [installed_def]
  have i1 "f q = Branch k" { assumption }
  have m "meets2 (oarm f) arm_std n M obs_any (obs_z Z L) (q + k)" { assumption }
  unfold [meets2_def, arm_std_parts]; intro
  have en "mpc s = q" { assumption }
  have fn "fine (regs s) (memory s)" { assumption }
  have rm "stack R W (regs s) n" { assumption }
  have zz "obs_z Z (\a o. L a (SCons q o)) (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
  use mach_cases "s"
  have se "s = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have xq "x3 = q" { unfold_at en [se, mpc_def]; assumption }
  have w "WADD q k = q + k" { apply wadd_small { simp } { assumption } }
  have st "step s f R W = Mach x0 x1 x2 (q + k) x4 x5 x6" { rewrite [se, step_def, xq, i1, go_def, w] }
  have rs "regs s = x0" { rewrite [se, regs_def] }
  have ms "memory s = x4" { rewrite [se, memory_def] }
  have run "evs (oarm f R W) (obs_any (c_args arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6)) (c_mem arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6)) (SCons q t)) (\u t1. c_leave arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6) u /\ Q (c_result arm_std u) (c_mem arm_std u) t1 /\ (!p. ~c_own arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6) n p /\ ~M (c_args arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6)) p ==> c_mem arm_std u p = c_mem arm_std (Mach x0 x1 x2 (q + k) x4 x5 x6) p)) (Mach x0 x1 x2 (q + k) x4 x5 x6) (SCons q t)"
    { apply meets2_at "oarm f" "arm_std" "n" "M" "obs_any" "obs_z Z L" "q + k" "R" "W" "Mach x0 x1 x2 (q + k) x4 x5 x6" "SCons q t" "Q" >> { assumption
      | { rewrite [arm_std_parts, mpc_def, regs_def, memory_def]; simp []; unfold_at fn [rs, ms]; assumption }
      | { rewrite [arm_std_parts, regs_def]; unfold_at rm [rs]; assumption }
      | { rewrite [arm_std_parts, regs_def, memory_def]; unfold_at zz [rs, ms, obs_z_def]; unfold [obs_z_def]; assumption } } }
  simp_at run [arm_std_parts, regs_def, memory_def]
  apply evs_rule2; conjs >> { { simp [obs_any_def] } | { unfold [canstep_def, oarm_def]; exists "step s f R W" "lk (f (mpc s)) (regs s) (mpc s) t"; simp } | {
    intro; have a "oarm f R W s t s1 t1" { assumption }; unfold_at a [oarm_def]
    have es1 "s1 = step s f R W" { assumption }
    have et0 "t1 = lk (f (mpc s)) (regs s) (mpc s) t" { assumption }
    have et1 "t1 = SCons q t" { rewrite [et0, en, i1, lk_def, la_def] }
    rewrite [es1, et1, st, rs, ms]
    apply evs_weak "oarm f R W" "obs_any x0 x4 (SCons q t)" "obs_any x0 x4 t" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M x0 p ==> memory u p = x4 p)" >> { { intro; simp [obs_any_def] } | assumption | { intro; conjs >> assumption } } } }
qed

theorem evs_ostep: !f R W (G:seq -> bool) (P:mach -> seq -> bool) s t. G t ==>
  evs (oarm f R W) G P (step s f R W) (lk (f (mpc s)) (regs s) (mpc s) t) ==> evs (oarm f R W) G P s t
proof
  intro
  apply evs_rule2; conjs >> { assumption | { unfold [canstep_def, oarm_def]; exists "step s f R W" "lk (f (mpc s)) (regs s) (mpc s) t"; simp } | {
    intro; have a "oarm f R W s t s1 t1" { assumption }; unfold_at a [oarm_def]
    have es1 "s1 = step s f R W" { assumption }
    have et1 "t1 = lk (f (mpc s)) (regs s) (mpc s) t" { assumption }
    rewrite [es1, et1]; assumption } }
qed

theorem deeper_o: !f q n m M Z (L:(num -> num) -> seq -> seq). meets2 (oarm f) arm_std n M obs_any (obs_z Z L) q /\ n <= m /\ grows Z ==>
  meets2 (oarm f) arm_std m M obs_any (obs_z Z L) q
proof
  intro
  have mt "meets2 (oarm f) arm_std n M obs_any (obs_z Z L) q" { assumption }
  have le "n <= m" { assumption }
  have gr "grows Z" { assumption }
  unfold_at gr [grows_def]
  have g2 "!U V U1 V1 r h Q. Z U V r h Q /\ (!q. U q ==> U1 q) /\ (!q. V q ==> V1 q) ==> Z U1 V1 r h Q" { assumption }
  unfold [meets2_def, arm_std_parts]; intro
  have sk "stack R W (regs s) m" { assumption }
  unfold_at sk [stack_def]
  have al "MOD (regs s 31) 16 = 0" { assumption }
  have lm "m <= regs s 31" { assumption }
  have rs "!q. regs s 31 <= q + m /\ q < regs s 31 ==> R q /\ W q" { assumption }
  have zz "obs_z Z L (\p. R p /\ ~(regs s 31 <= p + m /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + m /\ p < regs s 31)) (regs s) (memory s) t Q" { assumption }
  unfold_at zz [obs_z_def]
  have z2 "Z (\p. R p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (\p. W p /\ ~(regs s 31 <= p + n /\ p < regs s 31)) (regs s) (memory s) (\v h1. Q v h1 (L (regs s) t))"
    { apply g2 "\p. R p /\ ~(regs s 31 <= p + m /\ p < regs s 31)" "\p. W p /\ ~(regs s 31 <= p + m /\ p < regs s 31)"; conjs >> { assumption | { intro; simp []; intro; have y "regs s 31 <= q' + m /\ q' < regs s 31" { split >> arith }; absurd } } }
  have run "evs (oarm f R W) (obs_any (c_args arm_std s) (c_mem arm_std s) t) (\u t1. c_leave arm_std s u /\ Q (c_result arm_std u) (c_mem arm_std u) t1 /\ (!p. ~c_own arm_std s n p /\ ~M (c_args arm_std s) p ==> c_mem arm_std u p = c_mem arm_std s p)) s t"
    { apply meets2_at "oarm f" "arm_std" "n" "M" "obs_any" "obs_z Z L" "q" "R" "W" "s" "t" "Q" >> { assumption
      | { simp [arm_std_parts]; conjs >> assumption }
      | { simp [arm_std_parts]; unfold [stack_def]; conjs >> { assumption | arith | { intro; apply rs; arith } } }
      | { simp [arm_std_parts]; unfold [obs_z_def]; assumption } } }
  simp_at run [arm_std_parts]
  apply evs_weak "oarm f R W" "obs_any (regs s) (memory s) t" "obs_any (regs s) (memory s) t" "\u t1. (mpc u = regs s 30 /\ abi (regs u) (regs s)) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~(regs s 31 <= p + n /\ p < regs s 31) /\ ~M (regs s) p ==> memory u p = memory s p)" >> { { intro; assumption } | assumption | {
    intro
    have fr "!p. ~(regs s 31 <= p + n /\ p < regs s 31) /\ ~M (regs s) p ==> memory s' p = memory s p" { assumption }
    conjs >> { assumption | { intro1; intro; apply fr { intro; have y "regs s 31 <= p + m /\ p < regs s 31" { split >> arith }; absurd } { assumption } } } } }
qed

theorem pick_o: !f q s n M1 M2 Z Y (L1:(num -> num) -> seq -> seq) (L2:(num -> num) -> seq -> seq).
  selector s f q /\ q + 12 + s < WORD /\
  meets2 (oarm f) arm_std n M1 obs_any (obs_z Z L1) (q + 12) /\ meets2 (oarm f) arm_std n M2 obs_any (obs_z Y L2) (q + 12 + s) ==>
  meets2 (oarm f) arm_std n (pickm M1 M2) obs_any (obs_z (pick Z Y) (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))))) q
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
  have mz "meets2 (oarm f) arm_std n M1 obs_any (obs_z Z L1) (q + 12)" { assumption }
  have my "meets2 (oarm f) arm_std n M2 obs_any (obs_z Y L2) (q + 12 + s)" { assumption }
  unfold [meets2_def, arm_std_parts]; intro
  use mach_cases "s'"
  have se "s' = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
  have pq "x3 = q" { have a "mpc s' = q" { assumption }; unfold_at a [se, mpc_def]; assumption }
  have fn "fine x0 x4" { have a "fine (regs s') (memory s')" { assumption }; unfold_at a [se, regs_def, memory_def]; assumption }
  have st "stack R W x0 n" { have a "stack R W (regs s') n" { assumption }; unfold_at a [se, regs_def]; assumption }
  have pk "obs_z (pick Z Y) (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o))))) (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 t Q"
    { have a "obs_z (pick Z Y) (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o))))) (\p. R p /\ ~(regs s' 31 <= p + n /\ p < regs s' 31)) (\p. W p /\ ~(regs s' 31 <= p + n /\ p < regs s' 31)) (regs s') (memory s') t Q" { assumption }
      unfold_at a [se, regs_def, memory_def]; assumption }
  unfold_at pk [obs_z_def, pick_def]
  have pk2 "(x0 7 = 0 /\ Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 (\v h1. Q v h1 (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t))) \/ (~(x0 7 = 0) /\ Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 7 (DIFF (x0 7) 1)) x4 (\v h1. Q v h1 (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t)))" { assumption }
  have words "!y. (x0:num -> num) y < WORD" { unfold_at fn [fine_def]; assumption }
  rewrite [se, regs_def, memory_def, pq]
  cases "x0 7 = 0"
  { have zero "x0 7 = 0" { assumption }
    have pz "pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t = L1 x0 (SCons q t)" { simp [pickl_def, zero] }
    have zz0 "Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 (\v h1. Q v h1 (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t))" { cases pk2 { assumption } { absurd } }
    unfold_at zz0 [pz]
    have zz "Z (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) x0 x4 (\v h1. Q v h1 (L1 x0 (SCons q t)))" { assumption }
    have w "WADD q 12 = q + 12" { apply wadd_small { simp } { arith } }
    have s1 "step (Mach x0 x1 x2 q x4 x5 x6) f R W = Mach x0 x1 x2 (q + 12) x4 x5 x6" { rewrite [step_def, i1, go_def, zero, w]; simp }
    have l1 "lk (f q) x0 q t = SCons q t" { rewrite [i1, lk_def, la_def] }
    have run "evs (oarm f R W) (obs_any (c_args arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6)) (c_mem arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6)) (SCons q t)) (\u t1. c_leave arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6) u /\ Q (c_result arm_std u) (c_mem arm_std u) t1 /\ (!p. ~c_own arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6) n p /\ ~M1 (c_args arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6)) p ==> c_mem arm_std u p = c_mem arm_std (Mach x0 x1 x2 (q + 12) x4 x5 x6) p)) (Mach x0 x1 x2 (q + 12) x4 x5 x6) (SCons q t)"
      { apply meets2_at "oarm f" "arm_std" "n" "M1" "obs_any" "obs_z Z L1" "q + 12" "R" "W" "Mach x0 x1 x2 (q + 12) x4 x5 x6" "SCons q t" "Q" >> { assumption
        | { simp [arm_std_parts, mpc_def, regs_def, memory_def]; assumption }
        | { simp [arm_std_parts, regs_def]; assumption }
        | { simp [arm_std_parts, regs_def, memory_def, obs_z_def]; assumption } } }
    simp_at run [arm_std_parts, regs_def, memory_def]
    apply evs_ostep >> { { simp [obs_any_def] } | {
      rewrite [mpc_def, regs_def, s1, l1]
      apply evs_weak "oarm f R W" "obs_any x0 x4 (SCons q t)" "obs_any x0 x4 t" "\u t1. (mpc u = x0 30 /\ abi (regs u) x0) /\ Q (regs u 0) (memory u) t1 /\ (!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M1 x0 p ==> memory u p = x4 p)" >> { { intro; simp [obs_any_def] } | assumption | {
        intro
        have fr "!p. ~(x0 31 <= p + n /\ p < x0 31) /\ ~M1 x0 p ==> memory s'' p = x4 p" { assumption }
        conjs >> { assumption | { intro1; intro; apply fr { assumption } { intro; have no "~pickm M1 M2 x0 p" { assumption }; simp_at no [pickm_def, zero] } } } } } } }
  }
  { have nf "~(x0 7 = 0)" { assumption }
    have one "1 <= x0 7" { note zo zero_or_more "x0 7"; cases zo { absurd } { assumption } }
    note dd diff_spec "x0 7" "1"
    note r7 words "7"
    have sub "WSUB (x0 7) 1 = DIFF (x0 7) 1" { apply wsub_small { arith } { assumption } }
    have dl "DIFF (x0 7) 1 < WORD" { arith }
    clear dd
    have pz "pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t = L2 (UPDATE x0 7 (DIFF (x0 7) 1)) (SCons (q + 8) (SCons (q + 4) (SCons q t)))" { simp [pickl_def, nf] }
    have yy0 "Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 7 (DIFF (x0 7) 1)) x4 (\v h1. Q v h1 (pickl (\a o. L1 a (SCons q o)) (\a o. L2 a (SCons (q + 8) (SCons (q + 4) (SCons q o)))) x0 t))" { cases pk2 { absurd } { assumption } }
    unfold_at yy0 [pz]
    have yy "Y (\p. R p /\ ~(x0 31 <= p + n /\ p < x0 31)) (\p. W p /\ ~(x0 31 <= p + n /\ p < x0 31)) (UPDATE x0 7 (DIFF (x0 7) 1)) x4 (\v h1. Q v h1 (L2 (UPDATE x0 7 (DIFF (x0 7) 1)) (SCons (q + 8) (SCons (q + 4) (SCons q t)))))" { assumption }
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
    have l1 "lk (f q) x0 q t = SCons q t" { rewrite [i1, lk_def, la_def] }
    have l2 "lk (f (q + 4)) x0 (q + 4) (SCons q t) = SCons (q + 4) (SCons q t)" { rewrite [i2, lk_def, la_def] }
    have l3 "lk (f (q + 8)) u (q + 8) (SCons (q + 4) (SCons q t)) = SCons (q + 8) (SCons (q + 4) (SCons q t))" { rewrite [i3, lk_def, la_def] }
    have run "evs (oarm f R W) (obs_any (c_args arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) (c_mem arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) (SCons (q + 8) (SCons (q + 4) (SCons q t)))) (\v t1. c_leave arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6) v /\ Q (c_result arm_std v) (c_mem arm_std v) t1 /\ (!p. ~c_own arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6) n p /\ ~M2 (c_args arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6)) p ==> c_mem arm_std v p = c_mem arm_std (Mach u x1 x2 (q + 12 + s) x4 x5 x6) p)) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) (SCons (q + 8) (SCons (q + 4) (SCons q t)))"
      { apply meets2_at "oarm f" "arm_std" "n" "M2" "obs_any" "obs_z Y L2" "q + 12 + s" "R" "W" "Mach u x1 x2 (q + 12 + s) x4 x5 x6" "SCons (q + 8) (SCons (q + 4) (SCons q t))" "Q" >> { assumption
        | { rewrite [arm_std_parts, mpc_def, regs_def, memory_def]; conjs >> { assumption | arith } }
        | { rewrite [arm_std_parts, regs_def]; assumption }
        | { rewrite [arm_std_parts, regs_def, memory_def, obs_z_def, u31]; assumption } } }
    unfold_at run [arm_std_parts, regs_def, memory_def]
    have run2 "evs (oarm f R W) (obs_any u x4 (SCons (q + 8) (SCons (q + 4) (SCons q t)))) (\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ Q (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory v p = x4 p)) (Mach u x1 x2 (q + 12 + s) x4 x5 x6) (SCons (q + 8) (SCons (q + 4) (SCons q t)))" { assumption }
    apply evs_ostep >> { { simp [obs_any_def] } | {
      rewrite [mpc_def, regs_def, s1, l1]
      apply evs_ostep >> { { simp [obs_any_def] } | {
        rewrite [mpc_def, regs_def, s2, l2]
        apply evs_ostep >> { { simp [obs_any_def] } | {
          rewrite [mpc_def, regs_def, s3, l3]
          apply evs_weak "oarm f R W" "obs_any u x4 (SCons (q + 8) (SCons (q + 4) (SCons q t)))" "obs_any x0 x4 t" "\v t1. (mpc v = u 30 /\ abi (regs v) u) /\ Q (regs v 0) (memory v) t1 /\ (!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory v p = x4 p)" >> { { intro; simp [obs_any_def] } | assumption | {
            intro
            have pc "mpc s'' = u 30" { assumption }
            have fr "!p. ~(u 31 <= p + n /\ p < u 31) /\ ~M2 u p ==> memory s'' p = x4 p" { assumption }
            conjs
            { rewrite [pc, u30] }
            { apply abi_link "regs s''" "u" "x0" >> assumption }
            { assumption }
            { intro1; intro; apply fr { rewrite [u31]; assumption } { intro; have np "~pickm M1 M2 x0 p" { assumption }; have yes "pickm M1 M2 x0 p" { unfold [pickm_def]; right; split { assumption } { rewrite [back]; assumption } }; absurd } } } } } } } } } }
  }
qed

theorem obs_depth: !n m N C M A Z q. meets2 N C n M A Z q ==> n = m ==> meets2 N C m M A Z q
proof
  intro
  have e "m = n" { simp [h2] }
  rewrite [e]; assumption
qed
