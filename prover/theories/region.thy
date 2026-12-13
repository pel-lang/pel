define region_code =
  Cons (Movz 5 256) (Cons (Mul 5 5 5) (Cons (Mul 6 5 5) (Cons (Mul 6 5 6) (Cons (Cmp 1 6)
  (Cons (Bhs 84) (Cons (Mov 12 30) (Cons (Mov 13 2) (Cons (Mov 14 0) (Cons (Mov 15 1)
  (Cons (Movz 6 65535) (Cons (Add 6 1 6) (Cons (Udiv 6 6 5) (Cons (Mul 2 5 6) (Cons (Movz 5 0)
  (Cons (Movz 6 1) (Cons (Ldrq 0 14 5) (Cons (Ldrq 1 14 6) (Cons (Adr 9 84) (Cons (Blr 9)
  (Cons (Mov 30 12) (Cons (Cmp 1 15) (Cons (Blo 16) (Cons (Cbz 15 8) (Cons (Branch 20)
  (Cons (Cbz 1 16) (Cons (Movz 0 0) (Cons (Subi 0 0 1) (Cons Ret (Cons (Movz 5 0)
  (Cons (Movz 6 1) (Cons (Ldrq 2 14 6) (Cons (Strq 0 14 5) (Cons (Strq 1 14 6) (Cons (Cbz 1 16)
  (Cons (Mov 3 15) (Cons (Mov 4 13) (Cons (Branch 128) (Cons Ret Nil))))))))))))))))))))))))))))))))))))));

define region_limit = 281474976710656;

define region_capacity m = 65536 * DIV (m + 65535) 65536;

theorem region_round: !m. m < region_limit ==>
  m <= region_capacity m /\ region_capacity m < m + 65536 /\
  region_capacity m <= region_limit /\ vm_size (region_capacity m) /\ (region_capacity m = 0 <=> m = 0)
proof
  intro
  have dm "m + 65535 = 65536 * DIV (m + 65535) 65536 + MOD (m + 65535) 65536 /\ MOD (m + 65535) 65536 < 65536"
    { apply div_mod; arith }
  cases dm; unfold [region_capacity_def]
  have bd "DIV (m + 65535) 65536 < 4294967297" { arith [region_limit_def] }
  conjs >> { arith [region_limit_def] | { split >> intro >> arith } |
    { unfold [vm_size_def]; split { arith [WORD_def] } { exists "DIV (m + 65535) 65536"; simp } } }
qed

theorem region_fits: !n m. vm_size n /\ m < region_limit ==> (region_capacity m <= n <=> m <= n)
proof
  intro; use region_round "m"; unfold_at h1 [vm_size_def]
  unfold_at h6 [vm_size_def]; split { intro; arith } { intro; cases "k' <= k" >> arith }
qed

define region_gate p (r:num -> num) (k:num -> num) q =
  (abi k r /\
   ((q = p + 104 /\ region_limit <= r 1) \/
    (q = p + 64 /\ r 1 < region_limit /\ k 12 = r 30 /\ k 13 = r 2 /\ k 14 = r 0 /\ k 15 = r 1 /\
     k 2 = region_capacity (r 1) /\ k 5 = 0 /\ k 6 = 1)));

theorem region_begin: !f R W p (r:num -> num) z c h nf vf.
  installed region_code f p /\ p + 276 < WORD ==>
  ?u. reaches f R W (Mach r z c p h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ region_gate p r k p1))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have inst "installed region_code f p" { assumption }
  unfold_at inst [region_code_def, installed_def, add_assoc]
  run_to "p + 64" "p + 104" [] >> {
    at_state {
      words []; apply reach_here; simp [at_def, region_gate_def, update_at, update_same, region_capacity_def, region_limit_def]
      conjs >> { { repeat { apply abi_low { arith } }; apply abi_same } | arith [WORD_def] }
    }
  }
qed

define region_slot (U:num -> bool) d =
  (d + 16 < WORD /\ (!i. i < 16 ==> U (d + i)));

define region_link p (r:num -> num) h (k:num -> num) q =
  (q = p + 156 /\ k 30 = p + 80 /\ abi (UPDATE k 30 (r 12)) r /\
   k 0 = load 8 h (r 14) /\ k 1 = load 8 h (r 14 + 8) /\ k 2 = r 2 /\
   k 12 = r 12 /\ k 13 = r 13 /\ k 14 = r 14 /\ k 15 = r 15);

theorem region_restore: !k r x. abi k r ==> abi (UPDATE (UPDATE k 30 x) 30 (r 30)) r
proof
  intro; unfold_at h1 [abi_def]; unfold [abi_def]; intro
  cases "y = 30" { simp [h3, update_at] } { simp [UPDATE_def, h3]; apply h1; assumption }
qed

theorem region_load: !f R W p (r:num -> num) z c h nf vf.
  installed region_code f p /\ p + 276 < WORD /\ r 5 = 0 /\ r 6 = 1 /\ r 12 = r 30 /\
  r 14 + 16 < WORD /\ (!i. i < 16 ==> R (r 14 + i)) ==>
  ?u. reaches f R W (Mach r z c (p + 64) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ region_link p r h k p1))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have inst "installed region_code f p" { assumption }
  unfold_at inst [region_code_def, installed_def, add_assoc]
  run_to "p + 156" [] >> {
    at_state {
      words []; apply reach_here; simp [at_def, region_link_def, update_at, update_same]
      apply region_restore; repeat { apply abi_low { arith } }; apply abi_same
    }
  }
qed

define region_ok l m = (m <= l /\ (m = 0 ==> l = 0));

define region_chosen p (r:num -> num) (k:num -> num) q =
  (k = UPDATE r 30 (r 12) /\
   ((q = p + 104 /\ ~region_ok (r 1) (r 15)) \/ (q = p + 116 /\ region_ok (r 1) (r 15))));

theorem region_choose: !f R W p (r:num -> num) z c h nf vf.
  installed region_code f p /\ p + 276 < WORD ==>
  ?u. reaches f R W (Mach r z c (p + 80) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ region_chosen p r k p1))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have inst "installed region_code f p" { assumption }
  unfold_at inst [region_code_def, installed_def, add_assoc]
  run_to "p + 104" "p + 116" [] >> {
    at_state {
      words []; apply reach_here; simp [at_def, region_chosen_def, region_ok_def, update_at, update_same]; arith
    }
  }
qed

theorem region_error: !f R W p (r:num -> num) z c h nf vf.
  installed region_code f p /\ p + 276 < WORD ==>
  ?u. reaches f R W (Mach r z c (p + 104) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = h /\ p1 = p + 112 /\ k 0 = 18446744073709551615 /\ abi k r))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have inst "installed region_code f p" { assumption }
  unfold_at inst [region_code_def, installed_def, add_assoc]
  run_to "p + 112" [] >> {
    at_state {
      words []; apply reach_here; simp [at_def, update_at, update_same, WSUB_def, WORD_def]
      repeat { apply abi_low { arith } }; apply abi_same
    }
  }
qed

define region_put h d a n = store 8 (store 8 h d a) (d + 8) n;

define region_sent p (r:num -> num) h (k:num -> num) q =
  (abi k r /\ k 0 = r 0 /\ k 1 = r 1 /\
   ((q = p + 152 /\ r 1 = 0) \/
    (q = p + 276 /\ 0 < r 1 /\ k 2 = load 8 h (r 14 + 8) /\ k 3 = r 15 /\ k 4 = r 13)));

theorem region_commit: !f R W p (r:num -> num) z c h nf vf.
  installed region_code f p /\ p + 276 < WORD /\ r 14 + 16 < WORD /\
  (!i. i < 16 ==> R (r 14 + i)) /\ (!i. i < 16 ==> W (r 14 + i)) ==>
  ?u. reaches f R W (Mach r z c (p + 116) h nf vf) u /\ (at u (\k z1 c1 p1 h1. h1 = region_put h (r 14) (r 0) (r 1) /\ region_sent p r h k p1))
proof
  intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1
  intro_role pre
  have inst "installed region_code f p" { assumption }
  unfold_at inst [region_code_def, installed_def, add_assoc]
  run_to "p + 152" "p + 276" [] >> {
    at_state {
      words []; apply reach_here; simp [at_def, region_put_def, region_sent_def, update_at, update_same]
      conjs >> { { repeat { apply abi_low { arith } }; apply abi_same } | arith }
    }
  }
qed

define region_text (R:num -> bool) (W:num -> bool) h p =
  (p + 276 < WORD /\ placed region_code h p /\ vm_text R W h (p + 156) /\
   (!q. p <= q /\ q < p + 156 ==> R q /\ ~W q));

theorem region_text_same: !R W p h g. region_text R W h p /\ (!q. R q ==> g q = h q) ==> region_text R W g p
proof
  intro; unfold_at h1 [region_text_def]; unfold [region_text_def]
  have old "!q. p <= q /\ q < p + 156 ==> R q /\ ~W q" { assumption }
  conjs >> { assumption |
    { apply vm_text_same "R" "W" "p + 156" "h" >> assumption } |
    { apply placed_same "region_code" "h" "g" "p" "p + 156" "p" >> { assumption | arith |
        { simp [region_code_def, size_def]; arith } |
        { intro; apply h2; have bit "R x /\ ~W x" { apply old >> assumption }; cases bit; assumption } } } }
qed

theorem region_at: !R W h p. region_text R W h p ==>
  installed region_code (within p (p + 156) (fetch h)) p /\ p + 276 < WORD /\
  fetch h (p + 112) = Ret /\ fetch h (p + 152) = Ret
proof
  intro; unfold_at h1 [region_text_def]
  have ins "installed region_code (fetch h) p" { apply placed_fetch; assumption }
  conjs
  { apply installed_within >> { assumption | arith | { simp [region_code_def, size_def]; arith } } }
  { assumption }
  { unfold_at ins [region_code_def, installed_def, add_assoc]; assumption }
  { unfold_at ins [region_code_def, installed_def, add_assoc]; assumption }
qed

theorem region_run: !R W a n t p r z c pc h nf vf P out (A:(num -> num) -> num -> bool).
  region_text R W h p /\ vm_live R W a n /\ fine r h /\
  (?u. reaches (within p (p + 156) (fetch h)) (vm_access R a n) (vm_access W a n) (Mach r z c pc h nf vf) u /\
       at u (\k z1 c1 p1 h1. h1 = out /\ A k p1)) /\
  (!k z1 c1 p1 nf1 vf1. fine k out /\ A k p1 ==> vm_ends R W (Mach k z1 c1 p1 out nf1 vf1) (Mapping a n t) P) ==>
  vm_ends R W (Mach r z c pc h nf vf) (Mapping a n t) P
proof
  intro; unfold_at h1 [region_text_def]
  apply vm_run "R" "W" "a" "n" "t" "p" "p + 156" "r" "z" "c" "pc" "h" "nf" "vf" "P" "out" "A" >> { assumption | { exists "u"; split >> assumption } }
qed

define region_slot_at h d a n = (load 8 h d = a /\ load 8 h (d + 8) = n);

define region_stack sp need q = (sp <= q + need /\ q < sp);

define region_owner R W d sp need h a n =
  (region_slot R d /\ region_slot W d /\ (!q. vm_range d 16 q ==> ~region_stack sp need q) /\
   region_slot_at h d a n /\ n <= region_limit /\ vm_live R W a n);

define region_callback (E:seq -> num -> num -> num -> seq -> num -> bool) (r:num -> num) need n (g:num -> num) b l (u:num -> num) v =
  (0 < l /\ v < 18446744073709551615 /\
   E (sq_of l (\i. g (b + i))) n (r 1) (r 2) (sq_of l (\i. u (b + i))) v /\
   (!q. ~region_stack (r 31) need q /\ ~vm_range b l q ==> u q = region_put g (r 0) b l q));

define region_failed a n m t y =
  ((region_limit <= m /\ y = t) \/
   (m < region_limit /\ ~vm_idle n (region_capacity m) /\
    (?v. vm_error v /\ y = VmCall a n (region_capacity m) v t)));

define region_post R W need E (r:num -> num) h a n t s d =
  (fines s /\ abi (regs s) r /\ mpc s = r 30 /\
   (?b l y. d = Mapping b l y /\ region_owner R W (r 0) (r 31) need (memory s) b l /\
    ((region_failed a n (r 1) t y /\ b = a /\ l = n /\ memory s = h /\ regs s 0 = 18446744073709551615) \/
     (r 1 < region_limit /\ region_ok l (r 1) /\
      (?g. vm_outcome R W a n (region_capacity (r 1)) t h b l y g /\
       ((l = 0 /\ regs s 0 = 0 /\ memory s = region_put g (r 0) b l) \/
        region_callback E r need n g b l (memory s) (regs s 0)))))));

theorem region_idle: !n m. vm_size n /\ m < region_limit ==> (vm_idle n (region_capacity m) <=> region_ok n m)
proof
  intro
  have fit "region_capacity m <= n <=> m <= n" { apply region_fits >> assumption }
  use region_round "m"
  have z "region_capacity m = 0 <=> m = 0" { assumption }
  unfold [vm_idle_def, region_ok_def]; rewrite [fit, z]
qed

theorem region_out: !R W a n t m h b l y g. vm_live R W a n /\ n <= region_limit /\ m < region_limit /\
  vm_outcome R W a n (region_capacity m) t h b l y g ==>
  vm_live R W b l /\ (!q. R q ==> g q = h q) /\ l <= region_limit /\
  (0 < l ==> n <= l) /\ (~region_ok l m ==> region_failed a n m t y /\ b = a /\ l = n /\ g = h)
proof
  intro; use region_round "m"
  have ok "region_ok (region_capacity m) m" { unfold [region_ok_def]; split { assumption } { intro; rewrite [h9]; assumption } }
  have size "vm_size n" { unfold_at h1 [vm_live_def]; assumption }
  have iff "vm_idle n (region_capacity m) <=> region_ok n m" { apply region_idle >> assumption }
  unfold_at h4 [vm_outcome_def]; split { assumption }
  cases h10
  { have lg "l = n" { assumption }
    have gh "g = h" { assumption }
    rewrite [lg, gh]; split { simp } { conjs >> { assumption | arith | auto } } }
  { cases h11
    { have lg "l = n" { assumption }
      have gh "g = h" { assumption }
      rewrite [lg, gh]; split { simp } { conjs >> { assumption | arith |
        { intro; conjs >> { assumption | simp |
          { unfold [region_failed_def]; right; conjs >> { assumption | { exists "v"; split >> assumption } } } } } } } }
    { have lg "l = region_capacity m" { assumption }
      have gh "g = vm_fill a n b (region_capacity m) h" { assumption }
      rewrite [lg, gh]; split
      { intro; apply vm_ambient "R" "W" >> { assumption | { left; assumption } | { unfold_at h4 [lg]; assumption } } }
      { have no "~vm_idle n (region_capacity m)" { assumption }; unfold_at no [vm_idle_def]
        conjs >> { assumption | arith | auto } } } }
qed

theorem region_slot_range: !U d. region_slot U d ==> !q. vm_range d 16 q ==> U q
proof
  intro; unfold_at h1 [region_slot_def]; unfold_at h2 [vm_range_def]
  have shift "q = d + DIFF q d" { apply diff_spec; assumption }
  have rev "d + DIFF q d = q" { arith }
  have bit "U (d + DIFF q d)" { apply h3; arith }; unfold_at bit [rev]; assumption
qed

theorem region_slot_same: !U d h a n g.
  region_slot U d /\ region_slot_at h d a n /\ (!q. U q ==> g q = h q) ==> region_slot_at g d a n
proof
  intro; unfold_at h2 [region_slot_at_def]; unfold [region_slot_at_def]
  have val "load 8 g d = load 8 h d"
    { apply load_same; intro; apply h3; apply region_slot_range "U" "d" { assumption } { unfold [vm_range_def]; arith } }
  have len "load 8 g (d + 8) = load 8 h (d + 8)"
    { apply load_same; intro; apply h3; apply region_slot_range "U" "d" { assumption } { unfold [vm_range_def]; arith } }
  rewrite [val, len]; split >> assumption
qed

theorem region_set: !h d a n. a + n < WORD ==> region_slot_at (region_put h d a n) d a n
proof
  intro; unfold [region_slot_at_def, region_put_def]; split
  { have e "load 8 (store 8 (store 8 h d a) (d + 8) n) d = load 8 (store 8 h d a) d"
      { apply storeq_away; left; arith }
    rewrite [e]; apply storeq_hit; arith }
  { apply storeq_hit; arith }
qed

theorem region_outside: !h d a n q. ~vm_range d 16 q ==> region_put h d a n q = h q
proof
  intro; unfold_at h1 [vm_range_def]
  have range "q < d \/ d + 16 <= q"
    { cases "q < d" { left; assumption }
      { right; cases "q < d + 16"
        { have dom "d <= q /\ q < d + 16" { split >> arith }; absurd }
        { arith } } }
  have aa "store 8 h d a q = h q" { apply store_outside; cases range >> arith }
  have nn "store 8 (store 8 h d a) (d + 8) n q = store 8 h d a q" { apply store_outside; cases range >> arith }
  unfold [region_put_def]; rewrite [nn, aa]
qed

theorem region_disjoint: !R W d a n. region_slot R d /\ vm_live R W a n ==>
  !q. vm_range d 16 q ==> ~vm_range a n q
proof
  intro
  have rd "R q" { apply region_slot_range "R" "d" >> assumption }
  unfold_at h2 [vm_live_def]
  have sep "!q. vm_range a n q ==> ~R q /\ ~W q" { assumption }
  intro; have fail "~R q /\ ~W q" { apply sep; assumption }; auto
qed

theorem region_owner_put: !R W d sp need h a n g b l.
  region_owner R W d sp need h a n /\ vm_live R W b l /\ l <= region_limit ==>
  region_owner R W d sp need (region_put g d b l) b l
proof
  intro; have live "vm_live R W b l" { assumption }; unfold_at live [vm_live_def]
  unfold_at h1 [region_owner_def]; unfold [region_owner_def]
  conjs >> { assumption | { apply region_set; assumption } }
qed

define region_body R W p need E (h:num -> num) =
  (!j z c g nf vf. (!q. R q /\ ~W q ==> g q = h q) /\ fine j g /\ stack R W j need /\
   vm_live R W (j 0) (j 1) /\ j 1 <= region_limit /\ 0 < j 1 /\ j 2 <= j 1 /\ 0 < j 3 /\ j 3 <= j 1 ==>
   (?k w x u i f. runs (vm_access R (j 0) (j 1)) (vm_access W (j 0) (j 1))
       (Mach j z c (p + 276) g nf vf) (Mach k w x (j 30) u i f) /\
    abi k j /\ k 0 < 18446744073709551615 /\
    E (sq_of (j 1) (\i. g (j 0 + i))) (j 2) (j 3) (j 4) (sq_of (j 1) (\i. u (j 0 + i))) (k 0) /\
    (!q. ~region_stack (j 31) need q /\ ~vm_range (j 0) (j 1) q ==> u q = g q)));

define region_plan R W p need E (r:num -> num) h a n =
  (region_text R W h p /\ region_body R W p need E h /\
   region_owner R W (r 0) (r 31) need h a n /\ stack R W r need);

theorem region_stack_copy: !R W j r need. stack R W r need /\ abi j r ==> stack R W j need
proof
  intro; unfold_at h1 [stack_def]; unfold_at h2 [abi_def]
  have sp "j 31 = r 31" { apply h2; left; split >> arith }
  unfold [stack_def]; rewrite [sp]; conjs >> assumption
qed

theorem region_owner_same: !R W d sp need h a n g.
  region_owner R W d sp need h a n /\
  (!q. ~region_stack sp need q /\ ~vm_range a n q ==> g q = h q) ==>
  region_owner R W d sp need g a n
proof
  intro; unfold_at h1 [region_owner_def]; unfold [region_owner_def]
  have slot "region_slot R d" { assumption }
  have block "!q. vm_range d 16 q ==> ~region_stack sp need q" { assumption }
  have old "region_slot_at h d a n" { assumption }
  conjs >> { assumption |
    { apply region_slot_same "\q. vm_range d 16 q" "d" "h" >> { assumption |
      { unfold_at slot [region_slot_def]; unfold [region_slot_def]; split { assumption } { unfold [vm_range_def]; intro; split >> arith } } |
      { intro; apply h2 { apply block; assumption } { apply region_disjoint "R" "W" "d" >> assumption } } } } }
qed

theorem region_data: !R W d h b l. region_slot R d /\ vm_live R W b l ==>
  sq_of l (\i. region_put h d b l (b + i)) = sq_of l (\i. h (b + i))
proof
  intro; apply sq_of_cong; intro; apply region_outside; intro
  have deny "~vm_range b l (b + i)" { apply region_disjoint "R" "W" "d" >> assumption }
  have bit "vm_range b l (b + i)" { unfold [vm_range_def]; split >> arith }
  absurd
qed

theorem region_protected: !R W d h h0 b l. region_slot W d /\ (!q. R q ==> h q = h0 q) ==>
  !q. R q /\ ~W q ==> region_put h d b l q = h0 q
proof
  intro; have no "~vm_range d 16 q" { intro; have x "W q" { apply region_slot_range "W" "d" >> assumption }; absurd }
  have eq "region_put h d b l q = h q" { apply region_outside; assumption }; rewrite [eq]; apply h2; assumption
qed

theorem region_control: !j r. abi j r ==> j 30 = r 30 /\ j 31 = r 31
proof
  intro; unfold_at h1 [abi_def]; split >> { apply h1; left; split >> arith }
qed

theorem region_execute: !R W p need E r h a n t b l y g j z c nf vf.
  region_plan R W p need E r h a n /\ r 1 < region_limit /\ region_ok l (r 1) /\
  vm_outcome R W a n (region_capacity (r 1)) t h b l y g /\ 0 < l /\
  fine j (region_put g (r 0) b l) /\ abi j r /\ j 0 = b /\ j 1 = l /\ j 2 = n /\ j 3 = r 1 /\ j 4 = r 2 ==>
  vm_ends R W (Mach j z c (p + 276) (region_put g (r 0) b l) nf vf) (Mapping b l y) (region_post R W need E r h a n t)
proof
  intro
  have plan "region_plan R W p need E r h a n" { assumption }; unfold_at plan [region_plan_def]
  have owner "region_owner R W (r 0) (r 31) need h a n" { assumption }; unfold_at owner [region_owner_def]
  use region_out "R" "W" "a" "n" "t" "r 1" "h" "b" "l" "y" "g"
  have cap "n <= l" { apply h26; assumption }
  have ok "region_ok l (r 1)" { assumption }; unfold_at ok [region_ok_def]
  have pos "0 < r 1" { cases "r 1 = 0" { have empty "l = 0" { apply h29; assumption }; arith } { arith } }
  have same "!q. R q /\ ~W q ==> region_put g (r 0) b l q = h q" { apply region_protected >> assumption }
  have args "stack R W j need" { apply region_stack_copy "R" "W" "j" "r" >> assumption }
  have body "region_body R W p need E h" { assumption }; unfold_at body [region_body_def]
  obtain "?k w x u i f. runs (vm_access R b l) (vm_access W b l) (Mach j z c (p + 276) (region_put g (r 0) b l) nf vf) (Mach k w x (j 30) u i f) /\ abi k j /\ k 0 < 18446744073709551615 /\ E (sq_of l (\i. region_put g (r 0) b l (b + i))) n (r 1) (r 2) (sq_of l (\i. u (b + i))) (k 0) /\ (!q. ~region_stack (j 31) need q /\ ~vm_range b l q ==> u q = region_put g (r 0) b l q)"
    { note invoke h30 "j" "z" "c" "region_put g (r 0) b l" "nf" "vf"
      unfold_at invoke [h8, h9, h10, h11, h12]; apply h31 >> assumption }
  have inp "sq_of l (\i. region_put g (r 0) b l (b + i)) = sq_of l (\i. g (b + i))" { apply region_data "R" "W" >> assumption }
  unfold_at h34 [inp]
  use region_control "j" "r"
  have lr "j 30 = r 30" { assumption }
  have sp "j 31 = r 31" { assumption }
  have ab "abi k r" { apply abi_link "k" "j" "r" >> assumption }
  have fr "!q. ~region_stack (r 31) need q /\ ~vm_range b l q ==> u q = region_put g (r 0) b l q" { have frame "!q. ~region_stack (j 31) need q /\ ~vm_range b l q ==> u q = region_put g (r 0) b l q" { assumption }; unfold_at frame [sp]; assumption }
  have owns "region_owner R W (r 0) (r 31) need u b l"
    { apply region_owner_same "R" "W" "r 0" "r 31" "need" "region_put g (r 0) b l" >> { assumption |
       { apply region_owner_put "R" "W" "r 0" "r 31" "need" "h" "a" "n" >> assumption } } }
  apply vm_continue "R" "W" "b" "l" "y" "region_post R W need E r h a n t" "Mach j z c (p + 276) (region_put g (r 0) b l) nf vf" "Mach k w x (j 30) u i f"
  { assumption }
  { apply vm_done; unfold [region_post_def, regs_def, mpc_def, memory_def]
    conjs >> { assumption |
      { apply runs_fine "vm_access R b l" "vm_access W b l" "Mach j z c (p + 276) (region_put g (r 0) b l) nf vf" >> { assumption | { rewrite [fines_def]; assumption } } } |
      { exists "b" "l" "y"; conjs >> { assumption | simp |
        { right; conjs >> { assumption | { exists "g"; split { assumption } { right; unfold [region_callback_def]; conjs >> assumption } } } } } } } }
qed

theorem region_release: !R W p need E r h a n t b l y g j z c nf vf.
  region_plan R W p need E r h a n /\ r 1 < region_limit /\ region_ok l (r 1) /\
  vm_outcome R W a n (region_capacity (r 1)) t h b l y g /\ l = 0 /\
  fine j (region_put g (r 0) b l) /\ abi j r /\ j 0 = b /\ fetch (region_put g (r 0) b l) (p + 152) = Ret ==>
  vm_ends R W (Mach j z c (p + 152) (region_put g (r 0) b l) nf vf) (Mapping b l y) (region_post R W need E r h a n t)
proof
  intro; use region_control "j" "r"
  have plan "region_plan R W p need E r h a n" { assumption }; unfold_at plan [region_plan_def]
  have own "region_owner R W (r 0) (r 31) need h a n" { assumption }; unfold_at own [region_owner_def]
  use region_out "R" "W" "a" "n" "t" "r 1" "h" "b" "l" "y" "g"
  have live "vm_live R W b l" { assumption }; unfold_at live [vm_live_def]
  have base "b = 0" { have zero "l = 0 ==> b = 0" { assumption }; apply zero; assumption }
  have own1 "region_owner R W (r 0) (r 31) need (region_put g (r 0) b l) b l"
    { apply region_owner_put "R" "W" "r 0" "r 31" "need" "h" "a" "n" >> assumption }
  apply vm_instruction; rewrite [dstep_def, h9, go_def]; apply vm_done
  unfold [region_post_def, fines_def, mpc_def, regs_def, memory_def]
  conjs >> { assumption |
    { exists "b" "l" "y"; conjs >> { assumption | simp |
      { right; conjs >> { assumption | { exists "g"; split { assumption } { left; conjs >> { assumption | simp | arith } } } } } } } }
qed

theorem region_reject: !R W p need E r h a n t y j z c nf vf.
  region_plan R W p need E r h a n /\ region_failed a n (r 1) t y /\ fine j h /\ abi j r ==>
  vm_ends R W (Mach j z c (p + 104) h nf vf) (Mapping a n y) (region_post R W need E r h a n t)
proof
  intro; unfold_at h1 [region_plan_def]
  have own "region_owner R W (r 0) (r 31) need h a n" { assumption }; unfold_at own [region_owner_def]
  use region_at "R" "W" "h" "p"
  apply region_run "R" "W" "a" "n" "y" "p" "j" "z" "c" "p + 104" "h" "nf" "vf" "region_post R W need E r h a n t" "h" "\k q. q = p + 112 /\ k 0 = 18446744073709551615 /\ abi k j" >> { assumption |
    { apply region_error >> assumption } |
    { intro_as "k" "z1" "c1" "q" "nf1" "vf1"; intro
      have pc "q = p + 112" { assumption }
      have ret "fetch h (p + 112) = Ret" { assumption }
      have ab "abi k r" { apply abi_link "k" "j" "r" >> assumption }
      use region_control "k" "r"
      apply vm_instruction; rewrite [dstep_def, pc, ret, go_def]; apply vm_done
      unfold [region_post_def, fines_def, mpc_def, regs_def, memory_def]
      conjs >> { assumption |
        { exists "a" "n" "y"; conjs >> { assumption | simp | { left; conjs >> { assumption | simp } } } } } } }
qed

theorem region_tail: !R W p h d b l. region_text R W h p /\ region_slot W d ==>
  fetch (region_put h d b l) (p + 152) = Ret
proof
  intro; unfold_at h1 [region_text_def]
  have pl "placed region_code (region_put h d b l) p"
    { apply placed_same "region_code" "h" "region_put h d b l" "p" "p + 156" "p" >> { assumption | arith |
      { simp [region_code_def, size_def]; arith } |
      { intro; apply region_outside; intro
        have bad "W x" { apply region_slot_range "W" "d" >> assumption }
        have rw "!q. p <= q /\ q < p + 156 ==> R q /\ ~W q" { assumption }
        have ok "R x /\ ~W x" { apply rw >> assumption }; cases ok; absurd } } }
  have inst "installed region_code (fetch (region_put h d b l)) p" { apply placed_fetch; assumption }
  unfold_at inst [region_code_def, installed_def, add_assoc]; assumption
qed

theorem region_access: !U d b l. region_slot U d ==> !i. i < 16 ==> vm_access U b l (d + i)
proof
  intro; unfold_at h1 [region_slot_def]; unfold [vm_access_def]; left; apply h3; assumption
qed

theorem region_success: !R W p need E r h a n t b l y g j z c nf vf.
  region_plan R W p need E r h a n /\ r 1 < region_limit /\ region_ok l (r 1) /\
  vm_outcome R W a n (region_capacity (r 1)) t h b l y g /\
  fine j g /\ abi j r /\ j 0 = b /\ j 1 = l /\ j 13 = r 2 /\ j 14 = r 0 /\ j 15 = r 1 ==>
  vm_ends R W (Mach j z c (p + 116) g nf vf) (Mapping b l y) (region_post R W need E r h a n t)
proof
  intro
  have plan "region_plan R W p need E r h a n" { assumption }; unfold_at plan [region_plan_def]
  have own "region_owner R W (r 0) (r 31) need h a n" { assumption }; unfold_at own [region_owner_def]
  use region_out "R" "W" "a" "n" "t" "r 1" "h" "b" "l" "y" "g"
  have text "region_text R W g p" { apply region_text_same "R" "W" "p" "h" >> assumption }
  use region_at "R" "W" "g" "p"
  have at "region_slot_at g (r 0) a n" { apply region_slot_same "R" "r 0" "h" >> assumption }
  unfold_at at [region_slot_at_def]
  have old "load 8 g (r 0 + 8) = n" { assumption }
  have span "r 0 + 16 < WORD"
    { have slot "region_slot R (r 0)" { assumption }; unfold_at slot [region_slot_def]; assumption }
  apply region_run "R" "W" "b" "l" "y" "p" "j" "z" "c" "p + 116" "g" "nf" "vf" "region_post R W need E r h a n t" "region_put g (j 14) (j 0) (j 1)" "region_sent p j g" >> { assumption |
    { apply region_commit >> { assumption | { rewrite [h10]; assumption } | { rewrite [h10]; apply region_access; assumption } } } |
    { intro_as "k" "z1" "c1" "q" "nf1" "vf1"; intro
      have ok "fine k (region_put g (j 14) (j 0) (j 1))" { assumption }
      have sent "region_sent p j g k q" { assumption }
      unfold_at sent [region_sent_def, h7, h8, h9, h10, h11, old]
      have ab "abi k r" { apply abi_link "k" "j" "r" >> assumption }
      unfold_at ok [h10, h7, h8]; rewrite [h10, h7, h8]
      have next "(q = p + 152 /\ l = 0) \/ (q = p + 276 /\ 0 < l /\ k 2 = n /\ k 3 = r 1 /\ k 4 = r 2)" { assumption }
      cases next
      { have pc "q = p + 152" { assumption }; rewrite [pc]
        apply region_release >> { assumption | { apply region_tail "R" "W" >> assumption } } }
      { have pc "q = p + 276" { assumption }; rewrite [pc]; apply region_execute >> assumption } } }
qed

theorem region_decide: !R W p need E r h a n t b l y g j z c nf vf.
  region_plan R W p need E r h a n /\ r 1 < region_limit /\
  vm_outcome R W a n (region_capacity (r 1)) t h b l y g /\
  fine j g /\ abi (UPDATE j 30 (j 12)) r /\ j 0 = b /\ j 1 = l /\ j 13 = r 2 /\ j 14 = r 0 /\ j 15 = r 1 ==>
  vm_ends R W (Mach j z c (p + 80) g nf vf) (Mapping b l y) (region_post R W need E r h a n t)
proof
  intro
  have plan "region_plan R W p need E r h a n" { assumption }; unfold_at plan [region_plan_def]
  have own "region_owner R W (r 0) (r 31) need h a n" { assumption }; unfold_at own [region_owner_def]
  use region_out "R" "W" "a" "n" "t" "r 1" "h" "b" "l" "y" "g"
  have lose "~region_ok l (r 1) ==> region_failed a n (r 1) t y /\ b = a /\ l = n /\ g = h" { assumption }
  have text "region_text R W g p" { apply region_text_same "R" "W" "p" "h" >> assumption }
  use region_at "R" "W" "g" "p"
  apply region_run "R" "W" "b" "l" "y" "p" "j" "z" "c" "p + 80" "g" "nf" "vf" "region_post R W need E r h a n t" "g" "region_chosen p j" >> { assumption |
    { apply region_choose >> assumption } |
    { intro_as "k" "z1" "c1" "q" "nf1" "vf1"; intro
      have choice "region_chosen p j k q" { assumption }
      unfold_at choice [region_chosen_def, h7, h10]
      have eq "k = UPDATE j 30 (j 12)" { assumption }
      have ab "abi k r" { rewrite [eq]; assumption }
      have next "(q = p + 104 /\ ~region_ok l (r 1)) \/ (q = p + 116 /\ region_ok l (r 1))" { assumption }
      cases next
      { have pc "q = p + 104" { assumption }
        have bad "region_failed a n (r 1) t y /\ b = a /\ l = n /\ g = h" { apply lose; assumption }
        cases bad
        have base "b = a" { assumption }
        have len "l = n" { assumption }
        have gh "g = h" { assumption }
        have f "fine k g" { assumption }; unfold_at f [gh]
        rewrite [pc, base, len, gh]; apply region_reject >> assumption }
      { have pc "q = p + 116" { assumption }
        rewrite [pc]; apply region_success >> { assumption | { simp [eq, update_at, update_same] } } } } }
qed

theorem region_resume: !j k r. vm_saved j k /\ abi (UPDATE k 30 (k 12)) r ==>
  abi (UPDATE j 30 (j 12)) r /\ j 13 = k 13 /\ j 14 = k 14 /\ j 15 = k 15
proof
  intro; unfold_at h1 [vm_saved_def]
  conjs >> { { apply h1; arith } |
    { unfold_at h2 [abi_def]; unfold [abi_def]; intro
      have link "j 12 = k 12" { apply h1; arith }
      have v "j y = k y" { apply h1; cases h3 >> arith }
      have e "UPDATE k 30 (k 12) y = r y" { apply h2; assumption }
      unfold_at e [UPDATE_def]; unfold [UPDATE_def]; rewrite [link, v]; assumption } }
qed

theorem region_reserve: !R W p need E r h a n t k z c nf vf.
  region_plan R W p need E r h a n /\ r 1 < region_limit /\
  fine k h /\ abi (UPDATE k 30 (k 12)) r /\ k 0 = a /\ k 1 = n /\ k 2 = region_capacity (r 1) /\
  k 30 = p + 80 /\ k 13 = r 2 /\ k 14 = r 0 /\ k 15 = r 1 ==>
  vm_ends R W (Mach k z c (p + 156) h nf vf) (Mapping a n t) (region_post R W need E r h a n t)
proof
  intro
  have plan "region_plan R W p need E r h a n" { assumption }; unfold_at plan [region_plan_def]
  have text "region_text R W h p" { assumption }; unfold_at text [region_text_def]
  have own "region_owner R W (r 0) (r 31) need h a n" { assumption }; unfold_at own [region_owner_def]
  use region_round "r 1"
  have alloc "vm_ends R W (Mach k z c (p + 156) h nf vf) (Mapping (k 0) (k 1) t) (vm_post R W t k h)"
    { apply vm_allocator >> { assumption | { rewrite [h5, h6]; assumption } | { rewrite [h7]; assumption } } }
  unfold_at alloc [h5, h6]
  apply vm_then "R" "W" "Mach k z c (p + 156) h nf vf" "Mapping a n t" "vm_post R W t k h"
  { assumption }
  { intro; use mach_cases "u"
    have eq "u = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
    have post "vm_post R W t k h u e" { assumption }
    unfold_at post [eq, vm_post_def, fines_def, regs_def, mpc_def, memory_def, h5, h6, h7, h8]
    have d "e = Mapping (x0 0) (x0 1) y" { assumption }
    have pc "x3 = p + 80" { assumption }
    use region_resume "x0" "k" "r"
    rewrite [eq, pc, d]; apply region_decide >> { assumption | simp | arith } }
qed

theorem region_fetch: !R W p need E r h a n t j z c nf vf.
  region_plan R W p need E r h a n /\ r 1 < region_limit /\
  fine j h /\ abi j r /\ j 12 = r 30 /\ j 13 = r 2 /\ j 14 = r 0 /\ j 15 = r 1 /\
  j 2 = region_capacity (r 1) /\ j 5 = 0 /\ j 6 = 1 ==>
  vm_ends R W (Mach j z c (p + 64) h nf vf) (Mapping a n t) (region_post R W need E r h a n t)
proof
  intro
  have plan "region_plan R W p need E r h a n" { assumption }; unfold_at plan [region_plan_def]
  have own "region_owner R W (r 0) (r 31) need h a n" { assumption }; unfold_at own [region_owner_def]
  have at "region_slot_at h (r 0) a n" { assumption }; unfold_at at [region_slot_at_def]
  have span "r 0 + 16 < WORD"
    { have slot "region_slot R (r 0)" { assumption }; unfold_at slot [region_slot_def]; assumption }
  use region_control "j" "r"
  use region_at "R" "W" "h" "p"
  apply region_run "R" "W" "a" "n" "t" "p" "j" "z" "c" "p + 64" "h" "nf" "vf" "region_post R W need E r h a n t" "h" "region_link p j h" >> { assumption |
    { apply region_load >> { assumption | arith | { rewrite [h7]; apply region_access; assumption } } } |
    { intro_as "k" "z1" "c1" "q" "nf1" "vf1"; intro
      have link "region_link p j h k q" { assumption }; unfold_at link [region_link_def, h7, h8, h6, h9]
      have pc "q = p + 156" { assumption }
      have lr "k 12 = j 12" { assumption }
      have ab "abi (UPDATE k 30 (k 12)) r" { rewrite [lr]; apply abi_link "UPDATE k 30 (j 12)" "j" "r" >> assumption }
      rewrite [pc]; apply region_reserve >> { assumption | arith } } }
qed

theorem region_start: !R W p need E r z c h nf vf a n t.
  region_plan R W p need E r h a n /\ fine r h ==>
  vm_ends R W (Mach r z c p h nf vf) (Mapping a n t) (region_post R W need E r h a n t)
proof
  intro
  have plan "region_plan R W p need E r h a n" { assumption }; unfold_at plan [region_plan_def]
  have own "region_owner R W (r 0) (r 31) need h a n" { assumption }; unfold_at own [region_owner_def]
  use region_at "R" "W" "h" "p"
  apply region_run "R" "W" "a" "n" "t" "p" "r" "z" "c" "p" "h" "nf" "vf" "region_post R W need E r h a n t" "h" "region_gate p r" >> { assumption |
    { apply region_begin >> assumption } |
    { intro_as "k" "z1" "c1" "q" "nf1" "vf1"; intro
      have gate "region_gate p r k q" { assumption }; unfold_at gate [region_gate_def]
      cases h20
      { have pc "q = p + 104" { assumption }; rewrite [pc]
        apply region_reject >> { assumption | { unfold [region_failed_def]; left; split >> { assumption | simp } } } }
      { have pc "q = p + 64" { assumption }; rewrite [pc]; apply region_fetch >> assumption } } }
qed
