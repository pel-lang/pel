define scope_code =
  Cons (Subsp 32) (Cons (Strx 30 0) (Cons (Strx 0 8)
  (Cons (Adr 9 56) (Cons (Blr 9) (Cons (Addi 10 0 1)
  (Cons (Movz 1 0) (Cons (Cbz 10 28) (Cons (Strx 0 16)
  (Cons (Ldrx 0 8) (Cons (Adr 9 28) (Cons (Blr 9)
  (Cons (Mov 1 0) (Cons (Ldrx 0 16) (Cons (Ldrx 30 0)
  (Cons (Addsp 32) (Cons Ret Nil))))))))))))))));

evaluate scope_stub scope_compiled = assemble scope_code
  [scope_code_def, assemble_def, encode_def, split_word_def];

theorem scope_installed: !h p. aligned p /\ loaded scope_stub h p ==>
  installed scope_code (fetch h) p
proof
  rewrite [scope_stub_def, scope_code_def]
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_subsp >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_strx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_strx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_adr >> simp [sext_def] } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_blr >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_addi >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_movz >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_cbz >> simp [sext_def] } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_strx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_ldrx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_adr >> simp [sext_def] } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_blr >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_mov >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_ldrx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_ldrx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_addsp >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { simp [names18_def, names18_in_def, names18_at_def, encode_def, vencode_def] } { apply trip_ret } }
  intro; apply load_nil >> assumption
qed

theorem scope_bytes: blen scope_stub = 68
proof simp [scope_stub_def, blen_def] qed

theorem scope_loaded: !b h g p. loaded b h p /\ (!q. p <= q /\ q < p + blen b ==> g q = h q) ==>
  loaded b g p
proof
  apply bytes_induct
  { intro; simp [loaded_def] }
  { intro; unfold_at h2 [loaded_def]; unfold_at h3 [blen_def]
    have eq "g p = h p" { apply h3 >> arith }
    unfold [loaded_def]; split { rewrite [eq]; assumption }
    { apply h1 "h" { assumption } { intro; apply h3 >> arith } } }
qed

theorem scope_align: !s. MOD (s + 32) 16 = 0 ==> MOD s 16 = 0
proof
  intro
  have pos "0 < 16" { simp }
  note d div_mod "s + 32" "16"
  have two "2 <= DIV (s + 32) 16" { arith }
  note e diff_spec "DIV (s + 32) 16" "2"
  apply arith_mod "s" "16" "DIFF (DIV (s + 32) 16) 2" "0" { arith } { simp }
qed

theorem scope_run: !p R W h r z w q nf vf t.
  loaded scope_stub h p /\ aligned p /\ untouched W p (p + 68) /\
  (!f. installed scope_code f p ==> reaches f R W (Mach r z w q h nf vf) t) ==>
  runs R W (Mach r z w q h nf vf) t
proof
  intro
  have path "reaches (within p (p + 68) (fetch h)) R W (Mach r z w q h nf vf) t"
    { apply h4
      apply installed_within { apply scope_installed >> assumption } { arith }
        { simp [scope_code_def, size_def]; arith } }
  note dyn reaches_runs "within p (p + 68) (fetch h)" "R" "W" "Mach r z w q h nf vf" "t"
  apply dyn "h"
  { intro; simp }
  { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption }
qed

define scope_saved (r:num -> num) h s = store 8 (store 8 h s (r 30)) (s + 8) (r 0);

define scope_args (r:num -> num) p s = UPDATE (UPDATE (UPDATE r 31 s) 9 (p + 68)) 30 (p + 20);

define scope_checked (k:num -> num) = UPDATE (UPDATE k 10 (WADD (k 0) 1)) 1 0;

define scope_close (k:num -> num) (r:num -> num) p =
  UPDATE (UPDATE (UPDATE (scope_checked k) 0 (r 0)) 9 (p + 68)) 30 (p + 48);

define scope_pair (k:num -> num) x = UPDATE (UPDATE k 1 (k 0)) 0 x;

define scope_out (k:num -> num) (r:num -> num) = UPDATE (UPDATE k 30 (r 30)) 31 (r 31);

theorem scope_begin: !R W h p r s z w nf vf.
  loaded scope_stub h p /\ aligned p /\ untouched W p (p + 68) /\ p + 68 < WORD /\
  r 31 = s + 32 /\ r 31 < WORD /\ MOD s 16 = 0 /\ (!x. s <= x /\ x < s + 32 ==> W x) ==>
  runs R W (Mach r z w p h nf vf)
    (Mach (scope_args r p s) z w (p + 68) (scope_saved r h s) nf vf)
proof
  intro
  apply scope_run "p" { assumption } { assumption } { assumption }
  intro
  unfold_at h9 [scope_code_def, installed_def, add_assoc]
  have i0 "f p = Subsp 32" { assumption }
  have w0 "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have i1 "f (p + 4) = Strx 30 0" { assumption }
  have w1 "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have i2 "f (p + 8) = Strx 0 8" { assumption }
  have w2 "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have i3 "f (p + 12) = Adr 9 56" { assumption }
  have w3 "WADD (p + 12) 4 = p + 16" { apply wadd_small >> arith }
  have i4 "f (p + 16) = Blr 9" { assumption }
  have w4 "WADD (p + 16) 4 = p + 20" { apply wadd_small >> arith }
  have down "WSUB (r 31) 32 = s" { apply wsub_small >> assumption }
  have save0 "(MOD s 16 = 0 /\ s + 0 + 8 < WORD /\ (!j. j < 8 ==> W (s + 0 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have save1 "(MOD s 16 = 0 /\ s + 8 + 8 < WORD /\ (!j. j < 8 ==> W (s + 8 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have enter "WADD (p + 12) 56 = p + 68" { apply wadd_small >> arith }
  apply reaches_rule2; rewrite [step_def, i0, go_def, w0, down]
  apply reaches_rule2; rewrite [step_def, i1, go_def, w1, update_at, save0]; simp []
  apply reaches_rule2; rewrite [step_def, i2, go_def, w2, update_at, save1]; simp []
  apply reaches_rule2; rewrite [step_def, i3, go_def, w3, enter]
  apply reaches_rule2; rewrite [step_def, i4, go_def, w4]
  simp [scope_args_def, scope_saved_def, UPDATE_def]; apply reaches_rule1
qed

theorem scope_decide: !R W h p k z w nf vf.
  loaded scope_stub h p /\ aligned p /\ untouched W p (p + 68) /\ p + 68 < WORD ==>
  runs R W (Mach k z w (p + 20) h nf vf)
    (Mach (scope_checked k) z w (if WADD (k 0) 1 = 0 then p + 56 else p + 32) h nf vf)
proof
  intro
  apply scope_run "p" { assumption } { assumption } { assumption }
  intro
  unfold_at h5 [scope_code_def, installed_def, add_assoc]
  have i5 "f (p + 20) = Addi 10 0 1" { assumption }
  have w5 "WADD (p + 20) 4 = p + 24" { apply wadd_small >> arith }
  have i6 "f (p + 24) = Movz 1 0" { assumption }
  have w6 "WADD (p + 24) 4 = p + 28" { apply wadd_small >> arith }
  have i7 "f (p + 28) = Cbz 10 28" { assumption }
  have w7 "WADD (p + 28) 4 = p + 32" { apply wadd_small >> arith }
  have skip "WADD (p + 28) 28 = p + 56" { apply wadd_small >> arith }
  apply reaches_rule2; rewrite [step_def, i5, go_def, w5]
  apply reaches_rule2; rewrite [step_def, i6, go_def, w6]
  apply reaches_rule2; rewrite [step_def, i7, go_def, w7, skip]
  simp [scope_checked_def, UPDATE_def]; apply reaches_rule1
qed

theorem scope_release: !R W h p r s k z w nf vf.
  loaded scope_stub h p /\ aligned p /\ untouched W p (p + 68) /\ p + 68 < WORD /\
  s + 32 < WORD /\ MOD s 16 = 0 /\ (!x. s <= x /\ x < s + 32 ==> R x) /\
  (!x. s <= x /\ x < s + 32 ==> W x) /\ k 31 = s /\ load 8 h (s + 8) = r 0 ==>
  runs R W (Mach (scope_checked k) z w (p + 32) h nf vf)
    (Mach (scope_close k r p) z w (p + 68) (store 8 h (s + 16) (k 0)) nf vf)
proof
  intro
  apply scope_run "p" { assumption } { assumption } { assumption }
  intro
  unfold_at h11 [scope_code_def, installed_def, add_assoc]
  have i8 "f (p + 32) = Strx 0 16" { assumption }
  have w8 "WADD (p + 32) 4 = p + 36" { apply wadd_small >> arith }
  have i9 "f (p + 36) = Ldrx 0 8" { assumption }
  have w9 "WADD (p + 36) 4 = p + 40" { apply wadd_small >> arith }
  have i10 "f (p + 40) = Adr 9 28" { assumption }
  have w10 "WADD (p + 40) 4 = p + 44" { apply wadd_small >> arith }
  have i11 "f (p + 44) = Blr 9" { assumption }
  have w11 "WADD (p + 44) 4 = p + 48" { apply wadd_small >> arith }
  have keep "(MOD s 16 = 0 /\ s + 16 + 8 < WORD /\ (!j. j < 8 ==> W (s + 16 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have get "(MOD s 16 = 0 /\ s + 8 + 8 < WORD /\ (!j. j < 8 ==> R (s + 8 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h7 >> arith } } }
  have read "load 8 (store 8 h (s + 16) (k 0)) (s + 8) = r 0"
    { have away "load 8 (store 8 h (s + 16) (k 0)) (s + 8) = load 8 h (s + 8)" { apply storeq_away; left; arith }
      rewrite [away]; assumption }
  have sp "scope_checked k 31 = s" { simp [scope_checked_def, UPDATE_def, h9] }
  have val "scope_checked k 0 = k 0" { simp [scope_checked_def, UPDATE_def] }
  have enter "WADD (p + 40) 28 = p + 68" { apply wadd_small >> arith }
  apply reaches_rule2; rewrite [step_def, i8, go_def, w8, sp, keep, val]; simp []
  apply reaches_rule2; rewrite [step_def, i9, go_def, w9, sp, get, read]; simp []
  apply reaches_rule2; rewrite [step_def, i10, go_def, w10, enter]
  apply reaches_rule2; rewrite [step_def, i11, go_def, w11]
  simp [scope_close_def, UPDATE_def]; apply reaches_rule1
qed

theorem scope_restore: !R W h p s k x z w nf vf.
  loaded scope_stub h p /\ aligned p /\ untouched W p (p + 68) /\ p + 68 < WORD /\
  s + 32 < WORD /\ MOD s 16 = 0 /\ (!q. s <= q /\ q < s + 32 ==> R q) /\
  k 31 = s /\ load 8 h (s + 16) = x ==>
  runs R W (Mach k z w (p + 48) h nf vf)
    (Mach (scope_pair k x) z w (p + 56) h nf vf)
proof
  intro
  apply scope_run "p" { assumption } { assumption } { assumption }
  intro
  unfold_at h10 [scope_code_def, installed_def, add_assoc]
  have i12 "f (p + 48) = Mov 1 0" { assumption }
  have w12 "WADD (p + 48) 4 = p + 52" { apply wadd_small >> arith }
  have i13 "f (p + 52) = Ldrx 0 16" { assumption }
  have w13 "WADD (p + 52) 4 = p + 56" { apply wadd_small >> arith }
  have get "(MOD s 16 = 0 /\ s + 16 + 8 < WORD /\ (!j. j < 8 ==> R (s + 16 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h7 >> arith } } }
  have sp "UPDATE k 1 (k 0) 31 = s" { simp [UPDATE_def, h8] }
  apply reaches_rule2; rewrite [step_def, i12, go_def, w12]
  apply reaches_rule2; rewrite [step_def, i13, go_def, w13, sp, get, h9]; simp []
  simp [scope_pair_def, UPDATE_def]; apply reaches_rule1
qed

theorem scope_end: !R W h p r s k z w nf vf.
  loaded scope_stub h p /\ aligned p /\ untouched W p (p + 68) /\ p + 68 < WORD /\
  r 31 = s + 32 /\ r 31 < WORD /\ MOD s 16 = 0 /\ (!x. s <= x /\ x < s + 32 ==> R x) /\
  k 31 = s /\ load 8 h s = r 30 ==>
  runs R W (Mach k z w (p + 56) h nf vf)
    (Mach (scope_out k r) z w (r 30) h nf vf)
proof
  intro
  apply scope_run "p" { assumption } { assumption } { assumption }
  intro
  unfold_at h11 [scope_code_def, installed_def, add_assoc]
  have i14 "f (p + 56) = Ldrx 30 0" { assumption }
  have w14 "WADD (p + 56) 4 = p + 60" { apply wadd_small >> arith }
  have i15 "f (p + 60) = Addsp 32" { assumption }
  have w15 "WADD (p + 60) 4 = p + 64" { apply wadd_small >> arith }
  have i16 "f (p + 64) = Ret" { assumption }
  have access "(MOD s 16 = 0 /\ s + 0 + 8 < WORD /\ (!j. j < 8 ==> R (s + 0 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have up "WADD s 32 = r 31" { apply wadd_small >> arith }
  apply reaches_rule2; rewrite [step_def, i14, go_def, w14, h9, access]; simp []
  apply reaches_rule2; rewrite [step_def, i15, go_def, w15]
  apply reaches_rule2; rewrite [step_def, i16, go_def]
  simp [scope_out_def, UPDATE_def, h9, h10, up]; apply reaches_rule1
qed

define scope_kept R d sp need (h:num -> num) g =
  (!q. R q /\ ~vm_range d 16 q /\ ~region_stack sp need q ==> g q = h q);

theorem scope_stable: !R W need E r h a n t u v.
  region_owner R W (r 0) (r 31) need h a n /\
  region_post R W need E r h a n t u v ==>
  scope_kept R (r 0) (r 31) need h (memory u)
proof
  intro; unfold [scope_kept_def]; intro
  unfold_at h1 [region_owner_def]; unfold_at h2 [region_post_def]
  cases h15
  { have same "memory u = h" { assumption }; rewrite [same] }
  { have out "vm_outcome R W a n (region_capacity (r 1)) t h b l y g" { assumption }
    use region_out "R" "W" "a" "n" "t" "r 1" "h" "b" "l" "y" "g"
    have read "!x. R x ==> g x = h x" { assumption }
    have saved "g q = h q" { apply read; assumption }
    have away "region_put g (r 0) b l q = g q" { apply region_outside; assumption }
    cases h18
    { have eq "memory u = region_put g (r 0) b l" { assumption }; rewrite [eq, away, saved] }
    { have live "vm_live R W b l" { assumption }; unfold_at live [vm_live_def]
      have separate "!x. vm_range b l x ==> ~R x /\ ~W x" { assumption }
      have far "~vm_range b l q" { intro; use separate "q"; absurd }
      have callback "region_callback E r need n g b l (memory u) (regs u 0)" { assumption }
      unfold_at callback [region_callback_def]
      have rest "!x. ~region_stack (r 31) need x /\ ~vm_range b l x ==> memory u x = region_put g (r 0) b l x" { assumption }
      have after "memory u q = region_put g (r 0) b l q" { apply rest >> assumption }
      rewrite [after, away, saved] } }
qed

define scope_status a n h m b l g v =
  ((v = 18446744073709551615 /\ b = a /\ l = n /\ g = h) \/
   (v < 18446744073709551615 /\ (m = 0 ==> v = 0 /\ b = 0 /\ l = 0)));

theorem scope_reply: !R W need E r h a n t u v.
  region_owner R W (r 0) (r 31) need h a n /\
  region_post R W need E r h a n t u v ==>
  (?k z w g nf vf b l y.
    u = Mach k z w (r 30) g nf vf /\ v = Mapping b l y /\
    fine k g /\ abi k r /\ region_owner R W (r 0) (r 31) need g b l /\
    scope_kept R (r 0) (r 31) need h g /\ scope_status a n h (r 1) b l g (k 0))
proof
  intro
  have keep "scope_kept R (r 0) (r 31) need h (memory u)"
    { apply scope_stable "R" "W" "need" "E" "r" "h" "a" "n" "t" "u" "v" >> assumption }
  use mach_cases "u"
  unfold_at h2 [region_post_def, h3, fines_def, regs_def, memory_def, mpc_def]
  unfold_at keep [h3, memory_def]
  exists "x0" "x1" "x2" "x4" "x5" "x6" "b" "l" "y"
  conjs >> { assumption | { rewrite [h3, h5] } |
    { unfold [scope_status_def]
      cases h8
      { left; conjs >> assumption }
      { right; cases h12
        { have live "region_owner R W (r 0) (r 31) need x4 b l" { assumption }
          unfold_at live [region_owner_def, vm_live_def]
          have empty "l = 0 ==> b = 0" { assumption }
          split { arith } { intro; conjs >> { assumption | { apply empty; assumption } } } }
        { have body "region_callback E r need n g b l x4 (x0 0)" { assumption }
          unfold_at body [region_callback_def]
          have bound "region_ok l (r 1)" { assumption }
          unfold_at bound [region_ok_def]
          have zero "r 1 = 0 ==> l = 0" { assumption }
          split { assumption }
          { intro; have void "l = 0" { apply zero; assumption }; conjs >> arith } } } } }
qed

define scope_ro R W (h:num -> num) g = (!q. R q /\ ~W q ==> g q = h q);

define scope_space R W d s need =
  (s + 32 < WORD /\ MOD s 16 = 0 /\
   (!q. s <= q /\ q < s + 32 ==> R q /\ W q) /\
   (!r. r 31 = s ==> stack R W r need) /\
   region_slot R d /\ region_slot W d /\
   (!q. vm_range d 16 q ==> ~region_stack (s + 32) (need + 32) q));

theorem scope_room: !R W r d need h a n.
  fine r h /\ stack R W r (need + 32) /\ region_owner R W d (r 31) (need + 32) h a n ==>
  ?s. r 31 = s + 32 /\ scope_space R W d s need
proof
  intro; unfold_at h1 [fine_def]; unfold_at h2 [stack_def]; unfold_at h3 [region_owner_def]
  obtain "?s. r 31 = s + 32"
    { have least "32 <= r 31" { arith }; note part diff_spec "r 31" "32"; exists "DIFF (r 31) 32"; arith }
  have sp "r 31 = s + 32" { assumption }
  have high "r 31 < WORD" { apply h1 }
  have rev "s + 32 = r 31" { arith }
  have aligned0 "MOD s 16 = 0" { apply scope_align; rewrite [rev]; assumption }
  have access "!q. r 31 <= q + (need + 32) /\ q < r 31 ==> R q /\ W q" { assumption }
  exists "s"; split { assumption }
  unfold [scope_space_def]
  conjs
  { arith }
  { assumption }
  { intro; apply access >> arith }
  { intro; unfold [stack_def]; conjs >> { arith | { intro; apply access >> arith } | { rewrite [h15]; assumption } } }
  { assumption }
  { assumption }
  { rewrite [rev]; assumption }
qed

theorem scope_outside: !R W d s need q. scope_space R W d s need /\ s <= q /\ q < s + 32 ==>
  ~vm_range d 16 q
proof
  intro; unfold_at h1 [scope_space_def]; intro
  have far "!x. vm_range d 16 x ==> ~region_stack (s + 32) (need + 32) x" { assumption }
  have near "region_stack (s + 32) (need + 32) q" { unfold [region_stack_def]; split >> arith }
  use far "q"; absurd
qed

theorem scope_stack_hold: !R W d s need h g.
  scope_space R W d s need /\ scope_kept R d s need h g ==>
  (!q. s <= q /\ q < s + 32 ==> g q = h q)
proof
  intro
  have away "~vm_range d 16 q" { apply scope_outside "R" "W" "d" "s" "need" >> assumption }
  unfold_at h1 [scope_space_def]; unfold_at h2 [scope_kept_def]
  have access "!x. s <= x /\ x < s + 32 ==> R x /\ W x" { assumption }
  use access "q"
  apply h2 >> { assumption | { unfold [region_stack_def]; intro; arith } }
qed

theorem scope_ro_next: !R W d s need h g f.
  scope_space R W d s need /\ scope_ro R W h g /\ scope_kept R d s need g f ==>
  scope_ro R W h f
proof
  intro
  have writes "!q. vm_range d 16 q ==> W q"
    { unfold_at h1 [scope_space_def]; intro; apply region_slot_range "W" "d" >> assumption }
  have below "!q. region_stack s need q ==> W q"
    { unfold_at h1 [scope_space_def]
      have space "!k. k 31 = s ==> stack R W k need" { assumption }
      have room "stack R W (\i. s) need" { apply space; simp }
      unfold_at room [stack_def]
      have slot "!x. s <= x + need /\ x < s ==> R x /\ W x" { assumption }
      intro; have hit "region_stack s need q" { assumption }; unfold_at hit [region_stack_def]; use slot "q"; assumption }
  unfold_at h2 [scope_ro_def]; unfold_at h3 [scope_kept_def]; unfold [scope_ro_def]
  intro
  have away "~vm_range d 16 q" { intro; use writes "q"; absurd }
  have other "~region_stack s need q" { intro; use below "q"; absurd }
  have same "f q = g q" { apply h3 >> assumption }
  rewrite [same]; apply h2 >> assumption
qed

theorem scope_ro_write: !R W d s need h g f.
  scope_space R W d s need /\ scope_ro R W h g /\
  (!q. ~(s <= q /\ q < s + 32) ==> f q = g q) ==> scope_ro R W h f
proof
  intro; unfold_at h1 [scope_space_def]; unfold_at h2 [scope_ro_def]
  have access "!x. s <= x /\ x < s + 32 ==> R x /\ W x" { assumption }
  unfold [scope_ro_def]; intro
  have away "~(s <= q /\ q < s + 32)" { intro; use access "q"; absurd }
  have same "f q = g q" { apply h3; assumption }
  rewrite [same]; apply h2 >> assumption
qed

theorem scope_saved_away: !r h s q. ~(s <= q /\ q < s + 32) ==> scope_saved r h s q = h q
proof
  intro
  have far "~vm_range s 16 q" { intro; unfold_at h2 [vm_range_def]; have hit "s <= q /\ q < s + 32" { split >> arith }; absurd }
  have same "region_put h s (r 30) (r 0) q = h q" { apply region_outside; assumption }
  unfold_at same [region_put_def]; unfold [scope_saved_def]; assumption
qed

theorem scope_value_away: !h s x q. ~(s <= q /\ q < s + 32) ==> store 8 h (s + 16) x q = h q
proof
  intro; apply store_outside
  cases "q < s + 16" { left; assumption }
  right; cases "q < s + 16 + 8"
  { have hit "s <= q /\ q < s + 32" { split >> arith }; absurd }
  { arith }
qed

theorem scope_narrow: !R W d s need h a n g.
  scope_space R W d s need /\ region_owner R W d s need h a n /\
  (!q. ~(s <= q /\ q < s + 32) ==> g q = h q) ==> region_owner R W d s need g a n
proof
  intro; unfold_at h2 [region_owner_def]; unfold [region_owner_def]
  have slot "region_slot R d" { assumption }
  conjs >> { assumption |
    { apply region_slot_same "\q. vm_range d 16 q" "d" "h" >> { assumption |
      { unfold_at slot [region_slot_def]; unfold [region_slot_def]; split { assumption } { unfold [vm_range_def]; intro; split >> arith } } |
      { intro; apply h3; intro
        have away "~vm_range d 16 q" { apply scope_outside "R" "W" "d" "s" "need" >> assumption }
        absurd } } } }
qed

theorem scope_lower: !R W d s need h a n.
  region_owner R W d (s + 32) (need + 32) h a n ==> region_owner R W d s need h a n
proof
  intro; unfold_at h1 [region_owner_def]; unfold [region_owner_def]
  have avoid "!q. vm_range d 16 q ==> ~region_stack (s + 32) (need + 32) q" { assumption }
  conjs >> { assumption |
    { intro; have hit "region_stack s need q" { assumption }; unfold_at hit [region_stack_def]
      have over "region_stack (s + 32) (need + 32) q" { unfold [region_stack_def]; split >> arith }
      use avoid "q"; absurd } }
qed

theorem scope_raise: !R W d s need h a n.
  scope_space R W d s need /\ region_owner R W d s need h a n ==>
  region_owner R W d (s + 32) (need + 32) h a n
proof
  intro; unfold_at h1 [scope_space_def]; unfold_at h2 [region_owner_def]
  unfold [region_owner_def]; conjs >> assumption
qed

theorem scope_slots: !R W r s need h g.
  scope_space R W (r 0) s need /\ fine r h /\
  scope_kept R (r 0) s need (scope_saved r h s) g ==>
  load 8 g s = r 30 /\ load 8 g (s + 8) = r 0
proof
  intro; unfold_at h2 [fine_def]
  have eq "!q. s <= q /\ q < s + 32 ==> g q = scope_saved r h s q"
    { apply scope_stack_hold "R" "W" "r 0" "s" "need" >> assumption }
  have link "load 8 g s = load 8 (scope_saved r h s) s"
    { apply load_same; intro; apply eq >> arith }
  have desc "load 8 g (s + 8) = load 8 (scope_saved r h s) (s + 8)"
    { apply load_same; intro; apply eq >> arith }
  have away "load 8 (store 8 (store 8 h s (r 30)) (s + 8) (r 0)) s = load 8 (store 8 h s (r 30)) s"
    { apply storeq_away; left; arith }
  rewrite [link, desc]; unfold [scope_saved_def]; rewrite [away]
  split >> { apply storeq_hit; apply h2 }
qed

theorem scope_pair_slots: !R W d s need h g x y.
  scope_space R W d s need /\ x < WORD /\ load 8 h s = y /\
  scope_kept R d s need (store 8 h (s + 16) x) g ==>
  load 8 g s = y /\ load 8 g (s + 16) = x
proof
  intro
  have eq "!q. s <= q /\ q < s + 32 ==> g q = store 8 h (s + 16) x q"
    { apply scope_stack_hold "R" "W" "d" "s" "need" >> assumption }
  have link "load 8 g s = load 8 (store 8 h (s + 16) x) s" { apply load_same; intro; apply eq >> arith }
  have val "load 8 g (s + 16) = load 8 (store 8 h (s + 16) x) (s + 16)" { apply load_same; intro; apply eq >> arith }
  have away "load 8 (store 8 h (s + 16) x) s = load 8 h s" { apply storeq_away; left; arith }
  rewrite [link, val, away]; split { assumption } { apply storeq_hit; assumption }
qed

theorem scope_abi: !k r p s.
  abi k (scope_args r p s) ==> k 31 = s /\ abi (scope_out (scope_checked k) r) r
proof
  intro; unfold_at h1 [abi_def]
  split
  { have sp "k 31 = scope_args r p s 31" { apply h1; left; split >> simp }
    simp [sp, scope_args_def, UPDATE_def] }
  unfold [abi_def]; intro
  cases "y = 31" { simp [scope_out_def, UPDATE_def] }
  cases "y = 30" { simp [scope_out_def, UPDATE_def] }
  have eq "k y = scope_args r p s y" { apply h1; assumption }
  have low "~(y = 1) /\ ~(y = 10) /\ ~(y = 9)" { cases h2 >> { conjs >> arith } }
  simp [scope_out_def, scope_checked_def, scope_args_def, UPDATE_def, eq, low]
qed

theorem scope_close_abi: !k r p s j.
  abi k (scope_args r p s) /\ abi j (scope_close k r p) ==>
  j 31 = s /\ abi (scope_out (scope_pair j (k 0)) r) r
proof
  intro; unfold_at h1 [abi_def]; unfold_at h2 [abi_def]
  split
  { have sp "k 31 = scope_args r p s 31" { apply h1; left; split >> simp }
    have js "j 31 = scope_close k r p 31" { apply h2; left; split >> simp }
    simp [js, scope_close_def, scope_checked_def, sp, scope_args_def, UPDATE_def] }
  unfold [abi_def]; intro
  cases "y = 31" { simp [scope_out_def, UPDATE_def] }
  cases "y = 30" { simp [scope_out_def, UPDATE_def] }
  have equal "j y = scope_close k r p y" { apply h2; assumption }
  have eq "k y = scope_args r p s y" { apply h1; assumption }
  have low "~(y = 0) /\ ~(y = 1) /\ ~(y = 10) /\ ~(y = 9)" { cases h3 >> { conjs >> arith } }
  simp [scope_out_def, scope_pair_def, scope_close_def, scope_checked_def, scope_args_def, UPDATE_def, equal, eq, low]
qed

theorem scope_zero: !x. x = 18446744073709551615 ==> WADD x 1 = 0
proof intro; simp [h1, WADD_def, WORD_def] qed

theorem scope_nonzero: !x. x < 18446744073709551615 ==> ~(WADD x 1 = 0)
proof
  intro; have eq "WADD x 1 = x + 1" { apply wadd_small >> arith [WORD_def] }
  arith
qed

theorem scope_args_fine: !r h p s. fine r h /\ s + 32 < WORD /\ p + 68 < WORD ==>
  fine (scope_args r p s) (scope_saved r h s)
proof
  intro; unfold [scope_args_def, scope_saved_def]
  apply fine_store; apply fine_store
  apply fine_update { apply fine_update { apply fine_update >> { assumption | arith } } { arith } } { arith }
qed

theorem scope_check_fine: !k g. fine k g ==> fine (scope_checked k) g
proof
  intro; unfold [scope_checked_def]
  have low "WADD (k 0) 1 < WORD" { unfold [WADD_def]; have pos "0 < WORD" { simp [WORD_def] }; use div_mod "k 0 + 1" "WORD"; assumption }
  apply fine_update { apply fine_update >> assumption } { simp [WORD_def] }
qed

theorem scope_close_fine: !k g r h p s. fine k g /\ fine r h /\ p + 68 < WORD ==>
  fine (scope_close k r p) (store 8 g (s + 16) (k 0))
proof
  intro; unfold_at h2 [fine_def]; unfold [scope_close_def]; apply fine_store
  apply fine_update { apply fine_update { apply fine_update { apply scope_check_fine; assumption } { apply h2 } } { arith } } { arith }
qed

theorem scope_out_fine: !r h k g. fine r h /\ fine k g ==> fine (scope_out k r) g
proof
  intro; unfold_at h1 [fine_def]; unfold [scope_out_def]
  apply fine_update { apply fine_update >> { assumption | { apply h1 } } } { apply h1 }
qed

theorem scope_pair_fine: !k h x. fine k h /\ x < WORD ==> fine (scope_pair k x) h
proof
  intro; have ok "k 0 < WORD" { unfold_at h1 [fine_def]; apply h1 }
  unfold [scope_pair_def]
  apply fine_update { apply fine_update >> assumption } { assumption }
qed

define scope_text R W p h =
  (aligned p /\ p + 68 < WORD /\ loaded scope_stub h p /\ (!q. p <= q /\ q < p + 68 ==> R q /\ ~W q));

define scope_image R W p need E h =
  (!g. scope_ro R W h g ==>
    scope_text R W p g /\
    (!r z w nf vf a n t. fine r g /\ stack R W r need /\ region_owner R W (r 0) (r 31) need g a n ==>
      vm_ends R W (Mach r z w (p + 68) g nf vf) (Mapping a n t) (region_post R W need E r g a n t)));

theorem scope_text_live: !R W p h a n.
  scope_text R W p h /\ vm_live R W a n ==> untouched (vm_access W a n) p (p + 68)
proof
  intro; unfold_at h1 [scope_text_def]; unfold_at h2 [vm_live_def]
  have read "!q. p <= q /\ q < p + 68 ==> R q /\ ~W q" { assumption }
  have free "!q. vm_range a n q ==> ~R q /\ ~W q" { assumption }
  unfold [untouched_def]; intro; use read "q"
  unfold_at h12 [vm_access_def]
  have hit "W q \/ vm_range a n q" { assumption }
  cases hit { absurd } { use free "q"; absurd }
qed

theorem scope_access: !R W d s need a n. scope_space R W d s need ==>
  (!x. s <= x /\ x < s + 32 ==> vm_access R a n x) /\
  (!x. s <= x /\ x < s + 32 ==> vm_access W a n x)
proof
  intro; unfold_at h1 [scope_space_def]
  have rw "!x. s <= x /\ x < s + 32 ==> R x /\ W x" { assumption }
  split >> { intro; unfold [vm_access_def]; left; use rw "x"; assumption }
qed

theorem scope_tail: !R W p r h s d need a n t k z w nf vf P.
  scope_space R W d s need /\ scope_text R W p h /\ vm_live R W a n /\
  r 31 = s + 32 /\ k 31 = s /\ load 8 h s = r 30 /\
  P (Mach (scope_out k r) z w (r 30) h nf vf) (Mapping a n t) ==>
  vm_ends R W (Mach k z w (p + 56) h nf vf) (Mapping a n t) P
proof
  intro
  have protected "untouched (vm_access W a n) p (p + 68)" { apply scope_text_live "R" "W" "p" "h" >> assumption }
  use scope_access "R" "W" "d" "s" "need" "a" "n"
  unfold_at h1 [scope_space_def]; unfold_at h2 [scope_text_def]
  apply vm_continue "R" "W" "a" "n" "t" "P" "Mach k z w (p + 56) h nf vf" "Mach (scope_out k r) z w (r 30) h nf vf"
  { apply scope_end "vm_access R a n" "vm_access W a n" "h" "p" "r" "s" >> { assumption | arith } }
  { apply vm_done; assumption }
qed

define scope_result a n x c b l =
  ((x = 18446744073709551615 /\ c = 0 /\ b = a /\ l = n) \/
   (x < 18446744073709551615 /\ ((c = 0 /\ b = 0 /\ l = 0) \/ c = 18446744073709551615)));

define scope_trace R W p need E r h a n t s x c f d =
  (?u b l y.
    region_post R W need E (scope_args r p s) (scope_saved r h s) a n t u (Mapping b l y) /\
    x = regs u 0 /\
    ((x = 18446744073709551615 /\ c = 0 /\ f = memory u /\ d = Mapping b l y) \/
     (x < 18446744073709551615 /\
       (?v. region_post R W need E (scope_close (regs u) r p) (store 8 (memory u) (s + 16) x) b l y v d /\
        c = regs v 0 /\ f = memory v /\
        (c = 18446744073709551615 ==> f = store 8 (memory u) (s + 16) x /\ (?w. d = Mapping b l w))))));

define scope_post R W p need E r h a n t u d =
  (fines u /\ abi (regs u) r /\ mpc u = r 30 /\
   (?s b l y. r 31 = s + 32 /\ d = Mapping b l y /\
     region_owner R W (r 0) (r 31) (need + 32) (memory u) b l /\
     scope_result a n (regs u 0) (regs u 1) b l /\
     scope_trace R W p need E r h a n t s (regs u 0) (regs u 1) (memory u) d));

theorem scope_finish: !R W p need E r h a n t s k g b l y z w nf vf.
  scope_space R W (r 0) s need /\ scope_text R W p g /\ r 31 = s + 32 /\
  region_owner R W (r 0) s need g b l /\ fine r h /\ fine k g /\
  k 31 = s /\ load 8 g s = r 30 /\ abi (scope_out k r) r /\
  scope_result a n (k 0) (k 1) b l /\ scope_trace R W p need E r h a n t s (k 0) (k 1) g (Mapping b l y) ==>
  vm_ends R W (Mach k z w (p + 56) g nf vf) (Mapping b l y) (scope_post R W p need E r h a n t)
proof
  intro
  apply scope_tail "R" "W" "p" "r" "g" "s" "r 0" "need" >> { assumption |
    { unfold_at h4 [region_owner_def]; assumption } |
    { unfold [scope_post_def, regs_def, memory_def, mpc_def, fines_def]
      split { apply scope_out_fine "r" "h" "k" >> assumption }
      split { assumption }
      split { simp }
      exists "s" "b" "l" "y"
      have value "scope_out k r 0 = k 0" { simp [scope_out_def, UPDATE_def] }
      have code "scope_out k r 1 = k 1" { simp [scope_out_def, UPDATE_def] }
      rewrite [value, code]
      conjs >> { simp | assumption | { rewrite [h3]; apply scope_raise >> assumption } } } }
qed

theorem scope_two: !R W p need E r h a n t s u k g b l y v j f c m i.
  region_post R W need E (scope_args r p s) (scope_saved r h s) a n t u (Mapping b l y) /\
  regs u = k /\ memory u = g /\ k 0 < 18446744073709551615 /\
  region_post R W need E (scope_close k r p) (store 8 g (s + 16) (k 0)) b l y v (Mapping c m i) /\
  regs v = j /\ memory v = f /\
  scope_status b l (store 8 g (s + 16) (k 0)) 0 c m f (j 0) ==>
  scope_result a n (scope_pair j (k 0) 0) (scope_pair j (k 0) 1) c m /\
  scope_trace R W p need E r h a n t s (scope_pair j (k 0) 0) (scope_pair j (k 0) 1) f (Mapping c m i)
proof
  intro
  have val "scope_pair j (k 0) 0 = k 0" { simp [scope_pair_def, UPDATE_def] }
  have code "scope_pair j (k 0) 1 = j 0" { simp [scope_pair_def, UPDATE_def] }
  rewrite [val, code]; unfold_at h8 [scope_status_def]
  split
  { unfold [scope_result_def]; right; split { assumption }
    cases h8 { right; assumption } { left; apply h9; simp } }
  { unfold [scope_trace_def]; exists "u" "b" "l" "y"; rewrite [h2, h3]
    split { assumption }; split { simp }; right; split { assumption }
    exists "v"; split { assumption }; rewrite [h6, h7]
    split { simp }; split { simp }; intro
    cases h8 { split { assumption }; exists "i"; simp [h10, h11] } { arith } }
qed

theorem scope_after: !R W p need E r h a n t s u j f c m i v d.
  scope_space R W (r 0) s need /\ scope_image R W p need E h /\ r 31 = s + 32 /\ fine r h /\
  region_post R W need E (scope_args r p s) (scope_saved r h s) a n t u (Mapping c m i) /\
  regs u = j /\ memory u = f /\ j 0 < 18446744073709551615 /\
  abi j (scope_args r p s) /\ load 8 f s = r 30 /\
  scope_ro R W h (store 8 f (s + 16) (j 0)) /\
  region_owner R W (r 0) s need (store 8 f (s + 16) (j 0)) c m /\
  region_post R W need E (scope_close j r p) (store 8 f (s + 16) (j 0)) c m i v d ==>
  vm_ends R W v d (scope_post R W p need E r h a n t)
proof
  intro
  use scope_abi "j" "r" "p" "s"
  have arg "scope_close j r p 0 = r 0" { simp [scope_close_def, UPDATE_def] }
  have zero "scope_close j r p 1 = 0" { simp [scope_close_def, scope_checked_def, UPDATE_def] }
  have link "scope_close j r p 30 = p + 48" { simp [scope_close_def, UPDATE_def] }
  have sp "scope_close j r p 31 = s" { simp [scope_close_def, scope_checked_def, UPDATE_def, h14] }
  have own "region_owner R W (scope_close j r p 0) (scope_close j r p 31) need (store 8 f (s + 16) (j 0)) c m"
    { rewrite [arg, sp]; assumption }
  use scope_reply "R" "W" "need" "E" "scope_close j r p" "store 8 f (s + 16) (j 0)" "c" "m" "i" "v" "d"
  unfold_at h20 [arg, sp]; unfold_at h21 [arg, sp]; unfold_at h22 [zero]
  have vr "regs v = k" { simp [h16, regs_def] }
  have vg "memory v = g" { simp [h16, memory_def] }
  unfold_at h13 [h17]
  use scope_two "R" "W" "p" "need" "E" "r" "h" "a" "n" "t" "s" "u" "j" "f" "c" "m" "i" "v" "k" "g" "b" "l" "y"
  use scope_close_abi "j" "r" "p" "s" "k"
  have fit "j 0 < WORD" { arith [WORD_def] }
  use scope_pair_slots "R" "W" "r 0" "s" "need" "f" "g" "j 0" "r 30"
  have same "scope_ro R W h g" { apply scope_ro_next "R" "W" "r 0" "s" "need" "h" "store 8 f (s + 16) (j 0)" >> assumption }
  unfold_at h2 [scope_image_def]; use h2 "g"
  have live "vm_live R W b l" { unfold_at h20 [region_owner_def]; assumption }
  have protected "untouched (vm_access W b l) p (p + 68)" { apply scope_text_live "R" "W" "p" "g" >> assumption }
  use scope_access "R" "W" "r 0" "s" "need" "b" "l"
  rewrite [h16, h17, link]
  apply vm_continue "R" "W" "b" "l" "y" "scope_post R W p need E r h a n t" "Mach k z w (p + 48) g nf vf" "Mach (scope_pair k (j 0)) z w (p + 56) g nf vf"
  { unfold_at h1 [scope_space_def]; unfold_at h29 [scope_text_def]
    apply scope_restore "vm_access R b l" "vm_access W b l" "g" "p" "s" >> assumption }
  { apply scope_finish "R" "W" "p" "need" "E" "r" "h" "a" "n" "t" "s" >> { assumption |
      { apply scope_pair_fine >> assumption } | simp [scope_pair_def, UPDATE_def, h25] } }
qed

theorem scope_second: !R W p need E r h a n t s u j f c m i z w nf vf.
  scope_space R W (r 0) s need /\ scope_image R W p need E h /\ r 31 = s + 32 /\ fine r h /\
  region_post R W need E (scope_args r p s) (scope_saved r h s) a n t u (Mapping c m i) /\
  regs u = j /\ memory u = f /\ j 0 < 18446744073709551615 /\
  abi j (scope_args r p s) /\ load 8 f s = r 30 /\ scope_ro R W h f /\
  region_owner R W (r 0) s need f c m /\ fine j f /\ load 8 f (s + 8) = r 0 ==>
  vm_ends R W (Mach (scope_checked j) z w (p + 32) f nf vf) (Mapping c m i) (scope_post R W p need E r h a n t)
proof
  intro
  use scope_abi "j" "r" "p" "s"
  have arg "scope_close j r p 0 = r 0" { simp [scope_close_def, UPDATE_def] }
  have sp "scope_close j r p 31 = s" { simp [scope_close_def, scope_checked_def, UPDATE_def, h15] }
  have keep "!q. ~(s <= q /\ q < s + 32) ==> store 8 f (s + 16) (j 0) q = f q"
    { intro; apply scope_value_away; assumption }
  have same "scope_ro R W h (store 8 f (s + 16) (j 0))" { apply scope_ro_write "R" "W" "r 0" "s" "need" "h" "f" >> assumption }
  have own "region_owner R W (r 0) s need (store 8 f (s + 16) (j 0)) c m"
    { apply scope_narrow "R" "W" "r 0" "s" "need" "f" >> assumption }
  have text "scope_text R W p f" { unfold_at h2 [scope_image_def]; use h2 "f"; assumption }
  have live "vm_live R W c m" { unfold_at h12 [region_owner_def]; assumption }
  have protected "untouched (vm_access W c m) p (p + 68)" { apply scope_text_live "R" "W" "p" "f" >> assumption }
  use scope_access "R" "W" "r 0" "s" "need" "c" "m"
  apply vm_continue "R" "W" "c" "m" "i" "scope_post R W p need E r h a n t" "Mach (scope_checked j) z w (p + 32) f nf vf" "Mach (scope_close j r p) z w (p + 68) (store 8 f (s + 16) (j 0)) nf vf"
  { unfold_at h1 [scope_space_def]; unfold_at text [scope_text_def]
    apply scope_release "vm_access R c m" "vm_access W c m" "f" "p" "r" "s" >> assumption }
  { apply vm_then "R" "W" "Mach (scope_close j r p) z w (p + 68) (store 8 f (s + 16) (j 0)) nf vf" "Mapping c m i" "region_post R W need E (scope_close j r p) (store 8 f (s + 16) (j 0)) c m i"
    { unfold_at h2 [scope_image_def]; use h2 "store 8 f (s + 16) (j 0)"
      unfold_at h1 [scope_space_def]; unfold_at text [scope_text_def]
      apply h20 >> { { apply scope_close_fine "j" "f" "r" "h" >> assumption } |
        { apply h23; assumption } | { rewrite [arg, sp]; assumption } } }
    { intro; apply scope_after "R" "W" "p" "need" "E" "r" "h" "a" "n" "t" "s" "u" "j" "f" "c" "m" "i" >> assumption } }
qed

theorem scope_first: !R W p need E r h a n t s u d.
  scope_space R W (r 0) s need /\ scope_image R W p need E h /\ r 31 = s + 32 /\ fine r h /\
  region_post R W need E (scope_args r p s) (scope_saved r h s) a n t u d /\
  scope_ro R W h (scope_saved r h s) /\ region_owner R W (r 0) s need (scope_saved r h s) a n ==>
  vm_ends R W u d (scope_post R W p need E r h a n t)
proof
  intro
  have arg "scope_args r p s 0 = r 0" { simp [scope_args_def, UPDATE_def] }
  have link "scope_args r p s 30 = p + 20" { simp [scope_args_def, UPDATE_def] }
  have sp "scope_args r p s 31 = s" { simp [scope_args_def, UPDATE_def] }
  have own "region_owner R W (scope_args r p s 0) (scope_args r p s 31) need (scope_saved r h s) a n"
    { rewrite [arg, sp]; assumption }
  use scope_reply "R" "W" "need" "E" "scope_args r p s" "scope_saved r h s" "a" "n" "t" "u" "d"
  unfold_at h12 [arg, sp]; unfold_at h13 [arg, sp]; unfold_at h14 [scope_status_def]
  have ur "regs u = k" { simp [h8, regs_def] }
  have ug "memory u = g" { simp [h8, memory_def] }
  unfold_at h5 [h9]
  use scope_abi "k" "r" "p" "s"
  use scope_slots "R" "W" "r" "s" "need" "h" "g"
  have same "scope_ro R W h g" { apply scope_ro_next "R" "W" "r 0" "s" "need" "h" "scope_saved r h s" >> assumption }
  have text "scope_text R W p g" { unfold_at h2 [scope_image_def]; use h2 "g"; assumption }
  have live "vm_live R W b l" { unfold_at h12 [region_owner_def]; assumption }
  have protected "untouched (vm_access W b l) p (p + 68)" { apply scope_text_live "R" "W" "p" "g" >> assumption }
  rewrite [h8, h9, link]
  apply vm_continue "R" "W" "b" "l" "y" "scope_post R W p need E r h a n t" "Mach k z w (p + 20) g nf vf" "Mach (scope_checked k) z w (if WADD (k 0) 1 = 0 then p + 56 else p + 32) g nf vf"
  { unfold_at text [scope_text_def]; apply scope_decide >> assumption }
  { cases h14
    { have jump "WADD (k 0) 1 = 0" { apply scope_zero; assumption }
      have value "scope_checked k 0 = k 0" { simp [scope_checked_def, UPDATE_def] }
      have code "scope_checked k 1 = 0" { simp [scope_checked_def, UPDATE_def] }
      have result "scope_result a n (scope_checked k 0) (scope_checked k 1) b l"
        { rewrite [value, code]; unfold [scope_result_def]; left; conjs >> { simp | assumption } }
      have trace "scope_trace R W p need E r h a n t s (scope_checked k 0) (scope_checked k 1) g (Mapping b l y)"
        { unfold [scope_trace_def]; exists "u" "b" "l" "y"; rewrite [ur, ug, value, code]
          split { assumption }; split { simp }; left; conjs >> { simp | assumption } }
      have taken "(if WADD (k 0) 1 = 0 then p + 56 else p + 32) = p + 56" { rewrite [jump]; simp }
      rewrite [taken]
      apply scope_finish "R" "W" "p" "need" "E" "r" "h" "a" "n" "t" "s" "scope_checked k" >> { assumption |
        { apply scope_check_fine; assumption } | simp [scope_checked_def, UPDATE_def, h15] } }
    { have next "~(WADD (k 0) 1 = 0)" { apply scope_nonzero; assumption }
      have untaken "(if WADD (k 0) 1 = 0 then p + 56 else p + 32) = p + 32" { simp [next] }
      rewrite [untaken]
      apply scope_second "R" "W" "p" "need" "E" "r" "h" "a" "n" "t" "s" "u" "k" "g" "b" "l" "y" >> assumption } }
qed

theorem scope_wrapper: !R W p need E r h a n t z w nf vf.
  scope_image R W p need E h /\ fine r h /\ stack R W r (need + 32) /\
  region_owner R W (r 0) (r 31) (need + 32) h a n ==>
  vm_ends R W (Mach r z w p h nf vf) (Mapping a n t) (scope_post R W p need E r h a n t)
proof
  intro
  use scope_room "R" "W" "r" "r 0" "need" "h" "a" "n"
  have arg "scope_args r p s 0 = r 0" { simp [scope_args_def, UPDATE_def] }
  have sp "scope_args r p s 31 = s" { simp [scope_args_def, UPDATE_def] }
  have read "scope_ro R W h h" { unfold [scope_ro_def]; intro; simp }
  have keep "!q. ~(s <= q /\ q < s + 32) ==> scope_saved r h s q = h q" { intro; apply scope_saved_away; assumption }
  have same "scope_ro R W h (scope_saved r h s)" { apply scope_ro_write "R" "W" "r 0" "s" "need" "h" "h" >> assumption }
  have lower "region_owner R W (r 0) s need h a n" { apply scope_lower; unfold_at h4 [h5]; assumption }
  have own "region_owner R W (r 0) s need (scope_saved r h s) a n"
    { apply scope_narrow "R" "W" "r 0" "s" "need" "h" >> assumption }
  have text "scope_text R W p h" { unfold_at h1 [scope_image_def]; use h1 "h"; assumption }
  have live "vm_live R W a n" { unfold_at h4 [region_owner_def]; assumption }
  have protected "untouched (vm_access W a n) p (p + 68)" { apply scope_text_live "R" "W" "p" "h" >> assumption }
  use scope_access "R" "W" "r 0" "s" "need" "a" "n"
  apply vm_continue "R" "W" "a" "n" "t" "scope_post R W p need E r h a n t" "Mach r z w p h nf vf" "Mach (scope_args r p s) z w (p + 68) (scope_saved r h s) nf vf"
  { unfold_at h6 [scope_space_def]; unfold_at text [scope_text_def]
    have bound "r 31 < WORD" { unfold_at h2 [fine_def]; apply h2 }
    apply scope_begin "vm_access R a n" "vm_access W a n" "h" "p" "r" "s" >> assumption }
  { apply vm_then "R" "W" "Mach (scope_args r p s) z w (p + 68) (scope_saved r h s) nf vf" "Mapping a n t" "region_post R W need E (scope_args r p s) (scope_saved r h s) a n t"
    { unfold_at h1 [scope_image_def]; use h1 "scope_saved r h s"
      unfold_at h6 [scope_space_def]; unfold_at text [scope_text_def]
      apply h10 >> { { apply scope_args_fine >> assumption } |
        { apply h13; assumption } | { rewrite [arg, sp]; assumption } } }
    { intro; apply scope_first "R" "W" "p" "need" "E" "r" "h" "a" "n" "t" "s" >> assumption } }
qed

theorem scope_attach: !R W p need E h b len.
  loaded (join scope_stub b) h p /\ aligned p /\ p + (68 + len) < WORD /\
  (!q. p <= q /\ q < p + (68 + len) ==> R q /\ ~W q) /\ blen b = len /\
  (!g r z w nf vf a n t.
    loaded b g (p + 68) /\ aligned (p + 68) /\ p + 68 + len < WORD /\
    (!q. p + 68 <= q /\ q < p + 68 + len ==> R q /\ ~W q) /\
    fine r g /\ stack R W r need /\ region_owner R W (r 0) (r 31) need g a n ==>
    vm_ends R W (Mach r z w (p + 68) g nf vf) (Mapping a n t) (region_post R W need E r g a n t)) ==>
  scope_image R W p need E h
proof
  intro; unfold_at h1 [loaded_join, scope_bytes]
  have offset "aligned (p + 68)"
    { have valid "aligned (p + 4 * 17)" { apply aligned_far; assumption }; simp_at valid []; assumption }
  unfold [scope_image_def]; intro; unfold_at h8 [scope_ro_def]
  split
  { unfold [scope_text_def]; split { assumption }; split { arith }
    split { apply scope_loaded "scope_stub" "h" { assumption }
      { intro; unfold_at h10 [scope_bytes]; have acc "R q /\ ~W q" { apply h4 >> arith }; unfold_at acc []; apply h8 >> assumption } }
    { intro; apply h4 >> arith } }
  { intro; apply h6
    { apply scope_loaded "b" "h" { assumption }
      { intro; unfold_at h13 [h5]; have acc "R q /\ ~W q" { apply h4 >> arith }; unfold_at acc []; apply h8 >> assumption } }
    { assumption } { arith } { intro; apply h4 >> arith }
    { assumption } { assumption } { assumption } }
qed
