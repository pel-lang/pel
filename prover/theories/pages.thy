define vm_code =
  Cons (Mov 9 0) (Cons (Mov 10 1) (Cons (Mov 11 2) (Cons (Cbz 2 28) (Cons (Cmp 1 2)
  (Cons (Bhs 84) (Cons (Cbz 1 28) (Cons (Movz 3 1) (Cons (Movz 8 216) (Cons (Branch 44)
  (Cons (Cbz 1 64) (Cons (Movz 8 215) (Cons (Branch 32) (Cons (Mov 1 2) (Cons (Movz 2 3)
  (Cons (Movz 3 34) (Cons (Movz 4 0) (Cons (Subi 4 4 1) (Cons (Movz 5 0) (Cons (Movz 8 222)
  (Cons Undefined (Cons (Movz 6 0) (Cons (Subi 6 6 4095) (Cons (Cmp 0 6) (Cons (Bhs 12)
  (Cons (Mov 1 11) (Cons Ret (Cons (Mov 0 9) (Cons (Mov 1 10) (Cons Ret Nil)))))))))))))))))))))))))))));

define vm_idle n m = (m <= n /\ (m = 0 ==> n = 0));

define vm_saved (j:num -> num) (r:num -> num) = !i. 12 <= i ==> j i = r i;

theorem vm_saved_abi: !j r. vm_saved j r ==> abi j r
proof intro; unfold_at h1 [vm_saved_def]; unfold [abi_def]; intro; apply h1; cases h2 >> arith qed

theorem vm_saved_low: !j r i v. i < 12 ==> vm_saved j r ==> vm_saved (UPDATE j i v) r
proof
  intro; unfold_at h2 [vm_saved_def]; unfold [vm_saved_def]; intro
  have ne "~(i' = i)" { arith }; simp [UPDATE_def, ne]; apply h2; assumption
qed

theorem vm_saved_self: !r. vm_saved r r
proof intro; unfold [vm_saved_def]; simp qed

theorem vm_saved_trans: !j k r. vm_saved j k /\ vm_saved k r ==> vm_saved j r
proof
  intro; unfold_at h1 [vm_saved_def]; unfold_at h2 [vm_saved_def]; unfold [vm_saved_def]
  intro; have e "j i = k i" { apply h1; assumption }; rewrite [e]; apply h2; assumption
qed

define vm_ready p (r:num -> num) (k:num -> num) pc =
  (vm_saved k r /\
   ((pc = p + 104 /\ vm_idle (r 1) (r 2) /\ k 0 = r 0 /\ k 1 = r 1) \/
    (pc = p + 80 /\ ~vm_idle (r 1) (r 2) /\ k 9 = r 0 /\ k 10 = r 1 /\ k 11 = r 2 /\ vm_request k (r 0) (r 1) (r 2))));

theorem vm_prepare: !f R W p (r:num -> num) z c h nf vf.
  installed vm_code f p /\ p + 120 < WORD ==>
  ?u. reaches f R W (Mach r z c p h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ vm_ready p r k p1))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have inst "installed vm_code f p" { assumption }
  unfold_at inst [vm_code_def, installed_def, add_assoc]
  have minus "WSUB 0 1 = 18446744073709551615" { simp [WSUB_def, WORD_def] }
  run_to "p + 80" "p + 104" [] >> {
    { at_pc "p + 80"; at_state {
      words []; apply reach_here; simp [at_def, vm_ready_def, vm_request_def, vm_want_def, vm_idle_def, update_at, update_same, minus]
      conjs >> { { repeat { apply vm_saved_low { arith } }; apply vm_saved_self } | arith }
    } } |
    { at_pc "p + 104"; at_state {
      words []; apply reach_here; simp [at_def, vm_ready_def, vm_idle_def, update_at, update_same]
      conjs >> { { repeat { apply vm_saved_low { arith } }; apply vm_saved_self } | arith }
    } }
  }
qed

define vm_returned p (k:num -> num) (j:num -> num) pc =
  (vm_saved j k /\
   ((pc = p + 104 /\ k 0 + 4095 < WORD /\ j 0 = k 0 /\ j 1 = k 11) \/
    (pc = p + 116 /\ WORD <= k 0 + 4095 /\ j 0 = k 9 /\ j 1 = k 10)));

theorem vm_finish: !f R W p (k:num -> num) z c h nf vf.
  installed vm_code f p /\ p + 120 < WORD ==>
  ?u. reaches f R W (Mach k z c (p + 84) h nf vf) u /\ (at u (\j z1 c1 p1 h1. h1 = h /\ vm_returned p k j p1))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have inst "installed vm_code f p" { assumption }
  unfold_at inst [vm_code_def, installed_def, add_assoc]
  have limit "WSUB 0 4095 = 18446744073709547521" { simp [WSUB_def, WORD_def] }
  run_to "p + 104" "p + 116" [] >> {
    at_state {
      words []; apply reach_here; simp [at_def, vm_returned_def, update_at, update_same, limit]
      conjs >> { { repeat { apply vm_saved_low { arith } }; apply vm_saved_self } | arith [WORD_def, limit] }
    }
  }
qed

theorem placed_fetch: !c h p. placed c h p ==> installed c (fetch h) p
proof
  apply code_induct
  { intro; simp [installed_def] }
  { intro
    unfold_at h2 [placed_def]; unfold [installed_def]
    split
    { cases "x0 = Undefined"
      { simp_at h2 [h4]; rewrite [h4]; apply svc_fetch; assumption }
      { simp_at h2 [h4]; assumption } }
    { apply h1; assumption } }
qed

define vm_text (R:num -> bool) (W:num -> bool) h p =
  (p + 120 < WORD /\ placed vm_code h p /\ (!q. p <= q /\ q < p + 120 ==> R q /\ ~W q));

theorem vm_at: !R W h p. vm_text R W h p ==>
  installed vm_code (within p (p + 120) (fetch h)) p /\ p + 120 < WORD /\
  svc h (p + 80) /\ fetch h (p + 104) = Ret /\ fetch h (p + 116) = Ret
proof
  intro; unfold_at h1 [vm_text_def]
  have pl "placed vm_code h p" { assumption }
  have ins "installed vm_code (fetch h) p" { apply placed_fetch; assumption }
  conjs
  { apply installed_within >> { assumption | arith | { simp [vm_code_def, size_def]; arith } } }
  { assumption }
  { simp_at pl [vm_code_def, placed_def, add_assoc]; assumption }
  { unfold_at ins [vm_code_def, installed_def, add_assoc]; assumption }
  { unfold_at ins [vm_code_def, installed_def, add_assoc]; assumption }
qed

theorem vm_text_same: !R W p h g. vm_text R W h p /\ (!q. R q ==> g q = h q) ==> vm_text R W g p
proof
  intro; unfold_at h1 [vm_text_def]; unfold [vm_text_def]
  have old "!q. p <= q /\ q < p + 120 ==> R q /\ ~W q" { assumption }
  conjs >> { assumption |
    { apply placed_same "vm_code" "h" "g" "p" "p + 120" "p" >> { assumption | arith |
        { simp [vm_code_def, size_def]; arith } |
        { intro; apply h2; have bit "R x /\ ~W x" { apply old >> assumption }; cases bit; assumption } } } }
qed

theorem vm_run: !R W a n t p e r z c pc h nf vf P out (A:(num -> num) -> num -> bool).
  (!q. p <= q /\ q < e ==> R q /\ ~W q) /\ vm_live R W a n /\ fine r h /\
  (?u. reaches (within p e (fetch h)) (vm_access R a n) (vm_access W a n) (Mach r z c pc h nf vf) u /\
       at u (\k z1 c1 p1 h1. h1 = out /\ A k p1)) /\
  (!k z1 c1 p1 nf1 vf1. fine k out /\ A k p1 ==> vm_ends R W (Mach k z1 c1 p1 out nf1 vf1) (Mapping a n t) P) ==>
  vm_ends R W (Mach r z c pc h nf vf) (Mapping a n t) P
proof
  intro
  obtain "?j w y q g i b. reaches (within p e (fetch h)) (vm_access R a n) (vm_access W a n) (Mach r z c pc h nf vf) (Mach j w y q g i b) /\ g = out /\ A j q"
    { apply at_reach "within p e (fetch h)" "vm_access R a n" "vm_access W a n" "Mach r z c pc h nf vf" "u" >> assumption }
  have live "vm_live R W a n" { assumption }; unfold_at live [vm_live_def]
  have ut "untouched (vm_access W a n) p e"
    { unfold [untouched_def, vm_access_def]; intro
      have zone "!q. vm_range a n q ==> ~R q /\ ~W q" { assumption }
      have rw "!q. p <= q /\ q < e ==> R q /\ ~W q" { assumption }
      have bit "R q' /\ ~W q'" { apply rw >> assumption }
      cases bit; cases "vm_range a n q'"
      { have lost "~R q' /\ ~W q'" { apply zone; assumption }; auto }
      { auto } }
  have gg "g = out" { assumption }
  have rr "runs (vm_access R a n) (vm_access W a n) (Mach r z c pc h nf vf) (Mach j w y q out i b)"
    { have run "reaches (within p e (fetch h)) (vm_access R a n) (vm_access W a n) (Mach r z c pc h nf vf) (Mach j w y q g i b)" { assumption }
      unfold_at run [gg]; apply start_conv "vm_access R a n" "vm_access W a n" "p" "e" "h" >> { assumption | { simp [memory_def] } } }
  have ok "fines (Mach j w y q out i b)" { apply runs_fine "vm_access R a n" "vm_access W a n" "Mach r z c pc h nf vf" >> { assumption | { rewrite [fines_def]; assumption } } }
  unfold_at ok [fines_def]
  apply vm_continue "R" "W" "a" "n" "t" "P" "Mach r z c pc h nf vf" "Mach j w y q out i b" >> { assumption | { apply h6 >> assumption } }
qed

theorem vm_part: !R W a n t p r z c pc h nf vf P (A:(num -> num) -> num -> bool).
  vm_text R W h p /\ vm_live R W a n /\ fine r h /\
  (?u. reaches (within p (p + 120) (fetch h)) (vm_access R a n) (vm_access W a n) (Mach r z c pc h nf vf) u /\
       at u (\k z1 c1 p1 h1. h1 = h /\ A k p1)) /\
  (!k z1 c1 p1 nf1 vf1. fine k h /\ A k p1 ==> vm_ends R W (Mach k z1 c1 p1 h nf1 vf1) (Mapping a n t) P) ==>
  vm_ends R W (Mach r z c pc h nf vf) (Mapping a n t) P
proof
  intro; unfold_at h1 [vm_text_def]
  apply vm_run "R" "W" "a" "n" "t" "p" "p + 120" "r" "z" "c" "pc" "h" "nf" "vf" "P" "h" "A" >> { assumption | { exists "u"; split >> assumption } }
qed

define vm_outcome R W a n m t h b l y g =
  (vm_live R W b l /\
   ((vm_idle n m /\ b = a /\ l = n /\ y = t /\ g = h) \/
    (~vm_idle n m /\
     ((?v. vm_error v /\ b = a /\ l = n /\ y = VmCall a n m v t /\ g = h) \/
      (vm_reply R W a n m b /\ l = m /\ y = VmCall a n m b t /\ g = vm_fill a n b m h)))));

define vm_post R W t (r:num -> num) h s d =
  (fines s /\ mpc s = r 30 /\ vm_saved (regs s) r /\
   (?y. d = Mapping (regs s 0) (regs s 1) y /\
     vm_outcome R W (r 0) (r 1) (r 2) t h (regs s 0) (regs s 1) y (memory s)));

theorem vm_ret: !R W p r h t j z c q g nf vf y.
  vm_text R W g p /\ (q = p + 104 \/ q = p + 116) /\ fine j g /\ vm_saved j r /\
  vm_outcome R W (r 0) (r 1) (r 2) t h (j 0) (j 1) y g ==>
  vm_ends R W (Mach j z c q g nf vf) (Mapping (j 0) (j 1) y) (vm_post R W t r h)
proof
  intro
  have code "fetch g q = Ret"
    { use vm_at "R" "W" "g" "p"; cases h2 >> { rewrite [h2]; assumption } }
  have link "j 30 = r 30" { have a "vm_saved j r" { assumption }; unfold_at a [vm_saved_def]; apply h6; arith }
  apply vm_instruction; rewrite [dstep_def, code, go_def]
  apply vm_done; unfold [vm_post_def, fines_def, mpc_def, regs_def, memory_def]
  conjs >> { assumption | { exists "y"; split >> { simp | assumption } } }
qed

theorem vm_answer: !R W a n t m h v g d.
  vm_live R W a n /\ ~vm_idle n m /\ vm_kernel R W a n t m h v g d ==>
  v < WORD /\ (!q. R q ==> g q = h q) /\ ((!q. h q < 256) ==> !q. g q < 256) /\
  (?b l y. d = Mapping b l y /\ vm_outcome R W a n m t h b l y g /\
    (v + 4095 < WORD ==> b = v /\ l = m) /\ (WORD <= v + 4095 ==> b = a /\ l = n))
proof
  intro; unfold_at h3 [vm_kernel_def]
  cases h3
  { have err "vm_error v" { assumption }; unfold_at err [vm_error_def]
    have eq "g = h" { assumption }
    conjs >> { assumption | { rewrite [eq]; simp } |
      { exists "a" "n" "VmCall a n m v t"
        conjs >> { assumption | arith |
          { unfold [vm_outcome_def]; split { assumption } { right; split { assumption } { left; exists "v"; conjs >> { assumption | simp } } } } } } } }
  { have rep "vm_reply R W a n m v" { assumption }; unfold_at rep [vm_reply_def]
    have eq "g = vm_fill a n v m h" { assumption }
    conjs >> { arith |
      { intro; rewrite [eq]; apply vm_ambient "R" "W" >> { assumption | { left; assumption } } } |
      { rewrite [eq]; apply vm_fill_bytes } |
      { exists "v" "m" "VmCall a n m v t"
        conjs >> { assumption | arith |
          { unfold [vm_outcome_def]; split { assumption } { right; split { assumption } { right; conjs >> { assumption | simp } } } } } } } }
qed

theorem vm_after: !R W p (r:num -> num) h t k v g d z c nf vf.
  vm_text R W h p /\ vm_live R W (r 0) (r 1) /\ ~vm_idle (r 1) (r 2) /\ fine k h /\ vm_saved k r /\
  k 9 = r 0 /\ k 10 = r 1 /\ k 11 = r 2 /\ vm_kernel R W (r 0) (r 1) t (r 2) h v g d ==>
  vm_ends R W (Mach (UPDATE k 0 v) z c (p + 84) g nf vf) d (vm_post R W t r h)
proof
  intro
  use vm_answer "R" "W" "r 0" "r 1" "t" "r 2" "h" "v" "g" "d"
  have out "vm_outcome R W (r 0) (r 1) (r 2) t h b l y g" { assumption }
  have live "vm_live R W b l" { unfold_at out [vm_outcome_def]; assumption }
  have text "vm_text R W g p" { apply vm_text_same "R" "W" "p" "h" >> assumption }
  have kd "d = Mapping b l y" { assumption }
  have good "fine (UPDATE k 0 v) g"
    { unfold_at h4 [fine_def]; unfold [fine_def]; split { apply upd_small >> assumption }
      { have ok "(!q. h q < 256) ==> !q. g q < 256" { assumption }; apply ok; assumption } }
  have yes "v + 4095 < WORD ==> b = v /\ l = r 2" { assumption }
  have no "WORD <= v + 4095 ==> b = r 0 /\ l = r 1" { assumption }
  rewrite [kd]
  apply vm_part "R" "W" "b" "l" "y" "p" "UPDATE k 0 v" "z" "c" "p + 84" "g" "nf" "vf" "vm_post R W t r h" "vm_returned p (UPDATE k 0 v)" >> { assumption |
    { use vm_at "R" "W" "g" "p"; apply vm_finish >> assumption } |
    { intro_as "j" "z1" "c1" "q" "nf1" "vf1"; intro
      have rt "vm_returned p (UPDATE k 0 v) j q" { assumption }
      simp_at rt [vm_returned_def, update_at, update_same]
      have ab "vm_saved j r" { apply vm_saved_trans "j" "UPDATE k 0 v" "r" { assumption } { apply vm_saved_low >> { assumption | arith } } }
      have which "(q = p + 104 /\ v + 4095 < WORD /\ j 0 = v /\ j 1 = r 2) \/ (q = p + 116 /\ WORD <= v + 4095 /\ j 0 = r 0 /\ j 1 = r 1)" { assumption }
      have eq "b = j 0 /\ l = j 1 /\ (q = p + 104 \/ q = p + 116)"
        { cases which
          { have vals "b = v /\ l = r 2" { apply yes; assumption }; cases vals; conjs >> arith }
          { have vals "b = r 0 /\ l = r 1" { apply no; assumption }; cases vals; conjs >> arith } }
      cases eq
      have ba "b = j 0" { assumption }
      have ln "l = j 1" { assumption }
      rewrite [ba, ln]; unfold_at out [ba, ln]; apply vm_ret "R" "W" "p" >> assumption } }
qed

theorem vm_allocator: !R W p r z c h nf vf t.
  vm_text R W h p /\ fine r h /\ vm_live R W (r 0) (r 1) /\ vm_size (r 2) ==>
  vm_ends R W (Mach r z c p h nf vf) (Mapping (r 0) (r 1) t) (vm_post R W t r h)
proof
  intro; use vm_at "R" "W" "h" "p"
  apply vm_part "R" "W" "r 0" "r 1" "t" "p" "r" "z" "c" "p" "h" "nf" "vf" "vm_post R W t r h" "vm_ready p r" >> { assumption |
    { apply vm_prepare >> assumption } |
    { intro_as "k" "z1" "c1" "q" "nf1" "vf1"; intro
      have ready "vm_ready p r k q" { assumption }; unfold_at ready [vm_ready_def]
      cases h13
      { have a "r 0 = k 0" { arith }
        have b "r 1 = k 1" { arith }
        rewrite [a, b]; apply vm_ret "R" "W" "p" >> { assumption | { left; assumption } |
          { unfold [vm_outcome_def]; split
            { have a1 "k 0 = r 0" { assumption }; have b1 "k 1 = r 1" { assumption }; rewrite [a1, b1]; assumption }
            { left; conjs >> { assumption | simp } } } } }
      { have trap "q = p + 80" { assumption }
        rewrite [trap]
        apply vm_trap "R" "W" "r 0" "r 1" "t" "r 2" >> { assumption |
          { intro; have pc "p + 80 + 4 = p + 84" { arith }
            rewrite [pc]; apply vm_after >> assumption } } } } }
qed

compute vm_machine = lay vm_code [vm_code_def, split_word_def];

theorem vm_placed: !h p. aligned p /\ loaded vm_machine h p ==> placed vm_code h p
proof
  unfold [vm_machine_def, vm_code_def]
  repeat { apply place_word { compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] } { simp } }
  apply place_svc
  repeat { apply place_word { compute [understood_def, names18_def, names18_in_def, names18_at_def, decode_def, reg_def, sext_def, word_def] } { simp } }
  intro; apply place_nil >> assumption
qed

theorem vm_machine_code: !R W p r z c h nf vf t.
  aligned p /\ loaded vm_machine h p /\ p + 120 < WORD /\ (!q. p <= q /\ q < p + 120 ==> R q /\ ~W q) /\
  fine r h /\ vm_live R W (r 0) (r 1) /\ vm_size (r 2) ==>
  vm_ends R W (Mach r z c p h nf vf) (Mapping (r 0) (r 1) t) (vm_post R W t r h)
proof
  intro; apply vm_allocator >> { assumption | { unfold [vm_text_def]; conjs >> { assumption | { apply vm_placed >> assumption } } } }
qed
