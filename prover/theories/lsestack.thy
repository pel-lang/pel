define lse_push h sp (r:num -> num) =
  store 8 (store 8 (store 8 (store 8 (store 8 h sp (r 0)) (sp + 8) (r 1))
    (sp + 16) (r 2)) (sp + 24) (r 30)) (sp + 32) (r 8);

define lse_callee p sp (r:num -> num) k =
  (k 31 = sp /\ k 30 = p + 40 /\ k 0 = r 8 /\ k 1 = r 1 /\ k 2 = r 2 /\ abi (UPDATE k 30 (r 30)) (UPDATE r 31 sp));

theorem lse_enter: !f R W p r z c h nf vf sp.
  installed lse_save f (p + 4) /\ p + 92 < WORD /\ r 31 = sp + 48 /\ sp + 48 < WORD /\
  MOD sp 16 = 0 /\ (!q. sp <= q /\ q < sp + 48 ==> W q) ==>
  ?u. reaches f R W (Mach r z c (p + 4) h nf vf) u /\
    at u (\k z1 c1 q g. q = p + 92 /\ g = lse_push h sp r /\ lse_callee p sp r k)
proof
  intro
  have inst "installed lse_save f (p + 4)" { assumption }
  unfold_at inst [lse_save_def, installed_def, add_assoc]
  have sub "WSUB (sp + 48) 48 = sp" { apply wsub_small >> assumption | simp }
  run_to "p + 92" [] >> {
    at_state {
      words []; apply reach_here; simp [at_def, lse_push_def, lse_callee_def, update_at, update_same]
      unfold [abi_def]; intro
      have keep "16 <= y /\ y < 64 \/ 192 <= y" { assumption }
      have n0 "~(y = 0)" { intro; cases keep >> arith }
      have n9 "~(y = 9)" { intro; cases keep >> arith }
      unfold [UPDATE_def]; cases "y = 30" >> simp
    }
  }
qed

define lse_slots h sp (r:num -> num) =
  (load 8 h sp = r 0 /\ load 8 h (sp + 8) = r 1 /\ load 8 h (sp + 16) = r 2 /\
   load 8 h (sp + 24) = r 30 /\ load 8 h (sp + 32) = r 8);

theorem lse_peel: !h a v p x. p + 8 <= a ==> load 8 h p = x ==> load 8 (store 8 h a v) p = x
proof
  intro; have e "load 8 (store 8 h a v) p = load 8 h p" { apply storeq_away; left; assumption }
  rewrite [e]; assumption
qed

theorem lse_gap: !lo p hi. ~(lo <= p /\ p < hi) ==> p < lo \/ hi <= p
proof
  intro; cases "p < lo" { left; assumption }
  { cases "p < hi" { contradiction; apply h1 >> arith } { right; arith } }
qed

theorem lse_outside: !h a v p x. ~(a <= p /\ p < a + 8) ==> h p = x ==> store 8 h a v p = x
proof
  intro; have e "store 8 h a v p = h p"
    { apply store_outside; apply lse_gap; assumption }
  rewrite [e]; assumption
qed

theorem lse_load: !g p x h. load 8 h p = x ==> (!q. p <= q /\ q < p + 8 ==> g q = h q) ==> load 8 g p = x
proof
  intro; have e "load 8 g p = load 8 h p" { apply load_same; assumption }
  rewrite [e]; assumption
qed

theorem lse_stack: !h sp r. fine r h ==>
  lse_slots (lse_push h sp r) sp r /\
  (!q. ~(sp <= q /\ q < sp + 48) ==> lse_push h sp r q = h q)
proof
  intro; unfold_at h1 [fine_def]; unfold [lse_slots_def, lse_push_def]
  split
  { conjs >> { repeat { apply lse_peel { arith } }; apply storeq_hit; apply h1 } }
  { intro; use lse_gap "sp" "q" "sp + 48"; repeat { apply lse_outside { intro; cases h4 >> arith } }; simp }
qed

theorem lse_slots_kept: !h g sp r.
  lse_slots h sp r /\ (!q. sp <= q /\ q < sp + 48 ==> g q = h q) ==> lse_slots g sp r
proof
  intro; unfold_at h1 [lse_slots_def]; unfold [lse_slots_def]
  conjs >> { apply_some lse_load { assumption } { intro; apply h2 >> arith } }
qed

theorem lse_preserved: !k r y. abi k r ==> 16 <= y /\ y < 64 \/ 192 <= y ==> k y = r y
proof intro; unfold_at h1 [abi_def]; apply h1; assumption qed

theorem lse_fix_regs: !k j r sp.
  abi k j /\ abi (UPDATE j 30 (r 30)) (UPDATE r 31 sp) ==>
  abi (UPDATE (UPDATE k 30 (r 30)) 31 (r 31)) r
proof
  intro; unfold_at h1 [abi_def]; unfold_at h2 [abi_def]; unfold [abi_def]; intro
  use h1 "y"; use h2 "y"
  unfold [UPDATE_def]; unfold_at h5 [UPDATE_def]
  cases "y = 31" { simp } { cases "y = 30" { simp } { simp_at h5 []; simp } }
qed

define lse_prepared (r:num -> num) v (k:num -> num) =
  (k 0 = r 0 /\ k 1 = r 1 /\ k 2 = r 2 /\ k 8 = r 8 /\ k 9 = v /\ k 10 = r 8 /\ abi k r);

theorem lse_pop: !f R W p k z c h nf vf sp j r.
  installed lse_restore f (p + 40) /\ p + 92 < WORD /\
  r 31 = sp + 48 /\ sp + 48 < WORD /\ MOD sp 16 = 0 /\
  (!q. sp <= q /\ q < sp + 48 ==> R q) /\
  lse_callee p sp r j /\ abi k j /\ lse_slots h sp r ==>
  ?u. reaches f R W (Mach k z c (p + 40) h nf vf) u /\
    at u (\b z1 c1 q g. q = p + 72 /\ g = h /\ lse_prepared r (k 0) b)
proof
  intro
  have inst "installed lse_restore f (p + 40)" { assumption }
  unfold_at inst [lse_restore_def, installed_def, add_assoc]
  unfold_at h7 [lse_callee_def]; unfold_at h9 [lse_slots_def]
  have top "k 31 = sp" { unfold_at h8 [abi_def]; have s "k 31 = j 31" { apply h8; left; simp }; simp }
  have add "WADD sp 48 = sp + 48" { apply wadd_plus; assumption }
  run_to "p + 72" [] >> {
    at_state {
      words []; apply reach_here; simp [at_def, lse_prepared_def, update_at, update_same]
      apply abi_low { simp }
      unfold [abi_def]; intro
      have keep "16 <= y /\ y < 64 \/ 192 <= y" { assumption }
      have fixed "UPDATE (UPDATE k 30 (r 30)) 31 (r 31) y = r y"
        { apply lse_preserved { apply lse_fix_regs "k" "j" "r" "sp" >> assumption } { assumption } }
      have low "!d. d < 16 ==> ~(y = d)" { intro; cases keep >> arith }
      have n0 "~(y = 0)" { apply low; simp }
      have n1 "~(y = 1)" { apply low; simp }
      have n2 "~(y = 2)" { apply low; simp }
      have n8 "~(y = 8)" { apply low; simp }
      have n9 "~(y = 9)" { apply low; simp }
      unfold_at fixed [UPDATE_def, h3]; simp [UPDATE_def]
    }
  }
qed

theorem lse_finish: !f R W p k z c h nf vf.
  installed lse_return f (p + 76) /\ p + 92 < WORD /\ k 10 = k 8 ==>
  ?u. reaches f R W (Mach k z c (p + 76) h nf vf) u /\
    at u (\b z1 c1 q g. q = k 30 /\ g = h /\ b = UPDATE k 0 (k 10))
proof
  intro
  unfold_at h1 [lse_return_def, installed_def, add_assoc]
  run_to "k 30" [] >> {
    at_state {
      apply reach_here; simp [at_def]
    }
  }
qed

theorem lse_restart: !f R W p k z c h nf vf.
  installed lse_return f (p + 76) /\ p + 92 < WORD /\ ~(k 10 = k 8) ==>
  ?u. reaches f R W (Mach k z c (p + 76) h nf vf) u /\
    at u (\b z1 c1 q g. q = p /\ g = h /\ b = k)
proof
  intro
  unfold_at h1 [lse_return_def, installed_def, add_assoc]
  have back "WADD (p + 80) 18446744073709551536 = p"
    { have eq "WADD (p + 80) 18446744073709551536 = p + 0"
        { apply wadd_bwd "p" "80" "0" "18446744073709551536" "80" >> { simp [WORD_def] | arith } }
      simp_at eq []; assumption }
  run_to "p" [] >> { at_state { apply reach_here; simp [at_def] } }
qed
