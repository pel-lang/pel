define stackgate_code =
  Cons (Subsp 32) (Cons (Strx 30 0) (Cons (Strx 6 16)
  (Cons (Strx 7 24) (Cons (Spadd 6 16) (Cons (Movz 7 @COUNT@)
  (Cons (Adr 9 20) (Cons (Blr 9) (Cons (Ldrx 30 0)
  (Cons (Addsp 32) (Cons Ret Nil))))))))));

evaluate stackgate_stub stackgate_compiled = assemble stackgate_code
  [stackgate_code_def, assemble_def, encode_def, split_word_def];

evaluate stackgate_machine stackgate_made = join stackgate_stub program_machine
  [stackgate_stub_def, program_machine_def];

evaluate stackgate_size stackgate_sized = blen stackgate_machine [stackgate_machine_def];

theorem stackgate_installed: !h p. aligned p /\ loaded stackgate_stub h p ==>
  installed stackgate_code (fetch h) p
proof
  rewrite [stackgate_stub_def, stackgate_code_def]
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_subsp >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_strx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_strx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_strx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_spadd >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_movz >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_adr >> simp [sext_def] } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_blr >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_ldrx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_addsp >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_ret } }
  intro; apply load_nil >> assumption
qed

theorem stackgate_bytes: blen stackgate_stub = 44
proof simp [stackgate_stub_def, blen_def] qed

@FRAME_LEMMAS@

theorem stackgate_run: !p R W h r z w q nf vf t.
  loaded stackgate_stub h p /\ aligned p /\ untouched W p (p + 44) /\
  (!f. installed stackgate_code f p ==> reaches f R W (Mach r z w q h nf vf) t) ==>
  runs R W (Mach r z w q h nf vf) t
proof
  intro
  have path "reaches (within p (p + 44) (fetch h)) R W (Mach r z w q h nf vf) t"
    { apply h4
      apply installed_within { apply stackgate_installed >> assumption } { arith }
        { simp [stackgate_code_def, size_def]; arith } }
  note dyn reaches_runs "within p (p + 44) (fetch h)" "R" "W" "Mach r z w q h nf vf" "t"
  apply dyn "h"
  { intro; simp }
  { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption }
qed

define stackgate_mem (r:num -> num) h s = store 8 (store 8 (store 8 h s (r 30)) (s + 16) (r 6)) (s + 24) (r 7);

define stackgate_regs (r:num -> num) p s =
  UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 31 s) 6 (s + 16)) 7 @COUNT@) 9 (p + 44)) 30 (p + 32);

define stackgate_args (r:num -> num) h =
  sq_of @COUNT@ (\i. if i = 0 then r 6 else if i = 1 then r 7 else load 8 h (r 31 + 8 * DIFF i 2));

theorem stackgate_begin: !R W h p r s z w nf vf.
  loaded stackgate_stub h p /\ aligned p /\ untouched W p (p + 44) /\ p + 44 < WORD /\
  r 31 = s + 32 /\ r 31 < WORD /\ MOD s 16 = 0 /\ (!x. s <= x /\ x < s + 32 ==> W x) ==>
  runs R W (Mach r z w p h nf vf)
    (Mach (stackgate_regs r p s) z w (p + 44) (stackgate_mem r h s) nf vf)
proof
  intro
  apply stackgate_run "p" { assumption } { assumption } { assumption }
  intro
  unfold_at h9 [stackgate_code_def, installed_def, add_assoc]
  have i0 "f p = Subsp 32" { assumption }
  have w0 "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have i1 "f (p + 4) = Strx 30 0" { assumption }
  have w1 "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have i2 "f (p + 8) = Strx 6 16" { assumption }
  have w2 "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have i3 "f (p + 12) = Strx 7 24" { assumption }
  have w3 "WADD (p + 12) 4 = p + 16" { apply wadd_small >> arith }
  have i4 "f (p + 16) = Spadd 6 16" { assumption }
  have w4 "WADD (p + 16) 4 = p + 20" { apply wadd_small >> arith }
  have i5 "f (p + 20) = Movz 7 @COUNT@" { assumption }
  have w5 "WADD (p + 20) 4 = p + 24" { apply wadd_small >> arith }
  have i6 "f (p + 24) = Adr 9 20" { assumption }
  have w6 "WADD (p + 24) 4 = p + 28" { apply wadd_small >> arith }
  have i7 "f (p + 28) = Blr 9" { assumption }
  have w7 "WADD (p + 28) 4 = p + 32" { apply wadd_small >> arith }
  have down "WSUB (r 31) 32 = s" { apply wsub_small >> assumption }
  have save0 "(MOD s 16 = 0 /\ s + 0 + 8 < WORD /\ (!j. j < 8 ==> W (s + 0 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have save6 "(MOD s 16 = 0 /\ s + 16 + 8 < WORD /\ (!j. j < 8 ==> W (s + 16 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have save7 "(MOD s 16 = 0 /\ s + 24 + 8 < WORD /\ (!j. j < 8 ==> W (s + 24 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have args "WADD s 16 = s + 16" { apply wadd_small >> arith }
  have enter "WADD (p + 24) 20 = p + 44" { apply wadd_small >> arith }
  apply reaches_rule2; rewrite [step_def, i0, go_def, w0, down]
  apply reaches_rule2; rewrite [step_def, i1, go_def, w1, update_at, save0]; simp []
  apply reaches_rule2; rewrite [step_def, i2, go_def, w2, update_at, save6]; simp []
  apply reaches_rule2; rewrite [step_def, i3, go_def, w3, update_at, save7]; simp []
  apply reaches_rule2; rewrite [step_def, i4, go_def, w4, update_at, args]
  apply reaches_rule2; rewrite [step_def, i5, go_def, w5]
  apply reaches_rule2; rewrite [step_def, i6, go_def, w6, enter]
  apply reaches_rule2; rewrite [step_def, i7, go_def, w7]
  simp [stackgate_regs_def, stackgate_mem_def, UPDATE_def]; apply reaches_rule1
qed

define stackgate_out (k:num -> num) (r:num -> num) = UPDATE (UPDATE k 30 (r 30)) 31 (r 31);

theorem stackgate_end: !R W h p r s k z w nf vf.
  loaded stackgate_stub h p /\ aligned p /\ untouched W p (p + 44) /\ p + 44 < WORD /\
  r 31 = s + 32 /\ r 31 < WORD /\ MOD s 16 = 0 /\ (!x. s <= x /\ x < s + 32 ==> R x) /\
  k 31 = s /\ load 8 h s = r 30 ==>
  runs R W (Mach k z w (p + 32) h nf vf)
    (Mach (stackgate_out k r) z w (r 30) h nf vf)
proof
  intro
  apply stackgate_run "p" { assumption } { assumption } { assumption }
  intro
  unfold_at h11 [stackgate_code_def, installed_def, add_assoc]
  have i8 "f (p + 32) = Ldrx 30 0" { assumption }
  have w8 "WADD (p + 32) 4 = p + 36" { apply wadd_small >> arith }
  have i9 "f (p + 36) = Addsp 32" { assumption }
  have w9 "WADD (p + 36) 4 = p + 40" { apply wadd_small >> arith }
  have i10 "f (p + 40) = Ret" { assumption }
  have access "(MOD s 16 = 0 /\ s + 0 + 8 < WORD /\ (!j. j < 8 ==> R (s + 0 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have up "WADD s 32 = r 31" { apply wadd_small >> arith }
  apply reaches_rule2; rewrite [step_def, i8, go_def, w8, h9, access]; simp []
  apply reaches_rule2; rewrite [step_def, i9, go_def, w9]
  apply reaches_rule2; rewrite [step_def, i10, go_def]
  simp [stackgate_out_def, UPDATE_def, h9, h10, up]; apply reaches_rule1
qed

theorem stackgate_abi: !k r p s. abi k (stackgate_regs r p s) ==> abi (stackgate_out k r) r
proof
  intro
  unfold_at h1 [abi_def]; unfold [abi_def]; intro
  cases "y = 31" { simp [stackgate_out_def, UPDATE_def] }
  cases "y = 30" { simp [stackgate_out_def, UPDATE_def] }
  have eq "k y = stackgate_regs r p s y" { apply h1; assumption }
  have low "~(y = 6) /\ ~(y = 7) /\ ~(y = 9)" { cases h2 >> { conjs >> arith } }
  simp [stackgate_out_def, stackgate_regs_def, UPDATE_def, eq, low]
qed

theorem stackgate_same: !r h s x.
  ~(s <= x /\ x < s + 32) ==> stackgate_mem r h s x = h x
proof
  intro; unfold [stackgate_mem_def]
  have side "x < s \/ s + 32 <= x" { cases "x < s" { left; assumption }
    cases "x < s + 32" { have bad "s <= x /\ x < s + 32" { split >> arith }; absurd }
    right; arith }
  have away "!m a v. s <= a /\ a + 8 <= s + 32 ==> store 8 m a v x = m x"
    { intro; apply store_outside; cases side { left; arith } { right; arith } }
  have a "store 8 (store 8 (store 8 h s (r 30)) (s + 16) (r 6)) (s + 24) (r 7) x = store 8 (store 8 h s (r 30)) (s + 16) (r 6) x" { apply away >> arith }
  have b "store 8 (store 8 h s (r 30)) (s + 16) (r 6) x = store 8 h s (r 30) x" { apply away >> arith }
  rewrite [a,b]; apply away >> arith
qed

theorem stackgate_link: !r h s. r 30 < WORD ==> load 8 (stackgate_mem r h s) s = r 30
proof
  intro; unfold [stackgate_mem_def]
  have away "!m a v. s + 8 <= a ==> load 8 (store 8 m a v) s = load 8 m s"
    { intro; apply storeq_away; left; assumption }
  have a "load 8 (store 8 (store 8 (store 8 h s (r 30)) (s + 16) (r 6)) (s + 24) (r 7)) s = load 8 (store 8 (store 8 h s (r 30)) (s + 16) (r 6)) s" { apply away; arith }
  have b "load 8 (store 8 (store 8 h s (r 30)) (s + 16) (r 6)) s = load 8 (store 8 h s (r 30)) s" { apply away; arith }
  rewrite [a,b]; apply storeq_hit; assumption
qed

theorem stackgate_payload: !r h s. r 31 = s + 32 /\ r 6 < WORD /\ r 7 < WORD ==>
  sq_of @COUNT@ (\i. load 8 (stackgate_mem r h s) (s + 16 + 8 * i)) = stackgate_args r h
proof
  intro; unfold [stackgate_args_def]; apply sq_ext { simp [sq_len_of] }
  intro; unfold_at h4 [sq_len_of]; simp [sq_at_of_if, h4]
  cases "i = 0"
  { simp [stackgate_mem_def]
    have a "load 8 (store 8 (store 8 (store 8 h s (r 30)) (s + 16) (r 6)) (s + 24) (r 7)) (s + 16) = load 8 (store 8 (store 8 h s (r 30)) (s + 16) (r 6)) (s + 16)" { apply storeq_away; left; arith }
    rewrite [a]; apply storeq_hit; assumption }
  cases "i = 1"
  { have at "s + 16 + 8 = s + 24" { arith }
    simp [stackgate_mem_def, at]; apply storeq_hit; assumption }
  have lo "2 <= i" { arith }
  note rest diff_spec "i" "2"
  have shift "s + 32 + 8 * DIFF i 2 = s + 16 + 8 * i" { arith }
  simp [shift]; apply load_same; intro; apply stackgate_same; intro; arith
qed

theorem stackgate_fine: !r h p s. fine r h /\ s + 32 < WORD /\ p + 44 < WORD ==>
  fine (stackgate_regs r p s) (stackgate_mem r h s)
proof
  intro; unfold [stackgate_mem_def, stackgate_regs_def]
  apply fine_store; apply fine_store; apply fine_store
  apply fine_update { apply fine_update { apply fine_update { apply fine_update
    { apply fine_update >> { assumption | arith } } { arith } } { arith [WORD_def] } } { arith } } { arith }
qed

theorem stackgate_call: !R W h p r s z w nf vf.
  loaded program_machine (stackgate_mem r h s) (p + 44) /\ aligned (p + 44) /\ p + 44 + program_size < WORD /\
  untouched W (p + 44) (p + 44 + program_size) /\ fine r h /\ stack R W r @FRAME@ /\ r 31 = s + 32 /\
  r 31 + 8 * @TAIL@ < WORD /\ (!x. r 31 <= x /\ x < r 31 + 8 * @TAIL@ ==> R x) /\
  pel_main_requires (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (stackgate_args r h) ==>
  ?k z1 w1 h1 nf1 vf1. runs R W (Mach (stackgate_regs r p s) z w (p + 44) (stackgate_mem r h s) nf vf) (Mach k z1 w1 (p + 32) h1 nf1 vf1) /\
    pel_main_ensures (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (stackgate_args r h) (k 0) /\
    abi k (stackgate_regs r p s) /\ (!x. ~(s <= x + @NEED@ /\ x < s) ==> h1 x = stackgate_mem r h s x)
proof
  intro
  have fi "fine (stackgate_regs r p s) (stackgate_mem r h s)" { apply stackgate_fine >> { assumption | arith } }
  have reg "!i. r i < WORD" { unfold_at h5 [fine_def]; assumption }
  have layout "sq_of @COUNT@ (\i. load 8 (stackgate_mem r h s) (s + 16 + 8 * i)) = stackgate_args r h"
    { apply stackgate_payload >> { assumption | apply reg } }
  unfold_at h6 [stack_def]
  have stack0 "!x. r 31 <= x + @FRAME@ /\ x < r 31 ==> R x /\ W x" { assumption }
  have align "MOD s 16 = 0" { apply stackgate_align; have a "MOD (r 31) 16 = 0" { assumption }; unfold_at a [h7]; assumption }
  have ready "stack R W (stackgate_regs r p s) @NEED@"
    { unfold [stack_def, stackgate_regs_def]; simp [UPDATE_def]; conjs >> { assumption | arith | { intro; apply stack0 >> arith } } }
  have reads "!x. s + 16 <= x /\ x < s + 16 + 8 * @COUNT@ ==> R x /\ ~(s <= x + @NEED@ /\ x < s)"
    { intro; split
      { cases "x < r 31" { have rw "R x /\ W x" { apply stack0 >> arith }; cases rw; assumption }
        apply h9 >> arith }
      { intro; arith } }
  have fields "stackgate_regs r p s 0 = r 0 /\ stackgate_regs r p s 1 = r 1 /\ stackgate_regs r p s 2 = r 2 /\ stackgate_regs r p s 3 = r 3 /\ stackgate_regs r p s 4 = r 4 /\ stackgate_regs r p s 5 = r 5 /\ stackgate_regs r p s 6 = s + 16 /\ stackgate_regs r p s 7 = @COUNT@ /\ stackgate_regs r p s 30 = p + 32 /\ stackgate_regs r p s 31 = s" { simp [stackgate_regs_def, UPDATE_def] }
  have valid "pel_main_requires ((stackgate_regs r p s) 0) ((stackgate_regs r p s) 1) ((stackgate_regs r p s) 2) ((stackgate_regs r p s) 3) ((stackgate_regs r p s) 4) ((stackgate_regs r p s) 5) (sq_of ((stackgate_regs r p s) 7) (\i. load 8 (stackgate_mem r h s) ((stackgate_regs r p s) 6 + 8 * i)))"
    { simp [stackgate_regs_def, UPDATE_def, layout] }
  have guard "!x. (stackgate_regs r p s) 6 <= x /\ x < (stackgate_regs r p s) 6 + 8 * (stackgate_regs r p s) 7 ==> R x /\ ~((stackgate_regs r p s) 31 <= x + @NEED@ /\ x < (stackgate_regs r p s) 31)"
    { rewrite [fields]; intro; apply reads >> arith }
  have bound "(stackgate_regs r p s) 6 + 8 * (stackgate_regs r p s) 7 < WORD" { simp [stackgate_regs_def, UPDATE_def]; arith }
  have length "(stackgate_regs r p s) 7 < 1152921504606846976" { simp [stackgate_regs_def, UPDATE_def] }
  note run program_machine_code "R" "W" "stackgate_mem r h s" "p + 44" "stackgate_regs r p s" "z" "w" "nf" "vf"
  unfold_at run [fields, layout]
  exists "k" "z1" "w1" "h1" "nf1" "vf1"; conjs >> assumption
qed

theorem stackgate_machine_code: !R W h p r z w nf vf.
  loaded stackgate_machine h p /\ aligned p /\ p + stackgate_size < WORD /\ untouched W p (p + stackgate_size) /\
  fine r h /\ stack R W r @FRAME@ /\
  r 31 + 8 * @TAIL@ < WORD /\ (!x. r 31 <= x /\ x < r 31 + 8 * @TAIL@ ==> R x) /\
  pel_main_requires (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (stackgate_args r h) ==>
  ?k z1 w1 h1 nf1 vf1. runs R W (Mach r z w p h nf vf) (Mach k z1 w1 (r 30) h1 nf1 vf1) /\
    pel_main_ensures (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (stackgate_args r h) (k 0) /\
    abi k r /\ (!x. ~(r 31 <= x + @FRAME@ /\ x < r 31) ==> h1 x = h x)
proof
  intro
  have size "stackgate_size = 44 + program_size" { simp [stackgate_size_def, program_size_def] }
  have image "loaded (join stackgate_stub program_machine) h p" { rewrite [stackgate_made]; assumption }
  unfold_at image [loaded_join, stackgate_bytes]
  have space "!x. r 31 <= x + @FRAME@ /\ x < r 31 ==> R x /\ W x" { unfold_at h6 [stack_def]; assumption }
  obtain "?s. r 31 = s + 32"
    { have bound "32 <= r 31" { unfold_at h6 [stack_def]; arith }
      note part diff_spec "r 31" "32"; exists "DIFF (r 31) 32"; arith }
  have sp "r 31 = s + 32" { assumption }
  have hi "r 31 < WORD" { arith }
  have aligned0 "MOD s 16 = 0"
    { apply stackgate_align; have a "MOD (r 31) 16 = 0" { unfold_at h6 [stack_def]; assumption }
      unfold_at a [sp]; assumption }
  have write "!x. s <= x /\ x < s + 32 ==> W x"
    { intro; have pair "R x /\ W x" { apply space >> arith }; cases pair; assumption }
  have read "!x. s <= x /\ x < s + 32 ==> R x"
    { intro; have pair "R x /\ W x" { apply space >> arith }; cases pair; assumption }
  have text "!x. p <= x /\ x < p + stackgate_size ==> ~W x" { unfold_at h4 [untouched_def]; assumption }
  have prefix "untouched W p (p + 44)" { unfold [untouched_def]; intro; apply text "q" >> { assumption | arith } }
  have bound "p + 44 < WORD" { arith }
  have start "runs R W (Mach r z w p h nf vf) (Mach (stackgate_regs r p s) z w (p + 44) (stackgate_mem r h s) nf vf)"
    { apply stackgate_begin >> assumption }
  have entry "loaded program_machine (stackgate_mem r h s) (p + 44)"
    { apply stackgate_loaded "program_machine" "h" { assumption }
      intro; apply stackgate_same; intro
      have deny "~W q" { apply text >> { arith | { use program_sized; arith } } }
      have bad "W q" { apply write >> arith }; absurd }
  have pc "aligned (p + 44)" { unfold_at h2 [aligned_def]; unfold [aligned_def]; exists "k + 11"; arith }
  have last "p + 44 + program_size < WORD" { arith }
  have safe "untouched W (p + 44) (p + 44 + program_size)" { unfold [untouched_def]; intro; apply text "q" >> { assumption | arith } }
  obtain "?k b c m d e. runs R W (Mach (stackgate_regs r p s) z w (p + 44) (stackgate_mem r h s) nf vf) (Mach k b c (p + 32) m d e) /\ pel_main_ensures (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (stackgate_args r h) (k 0) /\ abi k (stackgate_regs r p s) /\ (!x. ~(s <= x + @NEED@ /\ x < s) ==> m x = stackgate_mem r h s x)"
    { apply stackgate_call >> assumption }
  have saved "!x. ~(s <= x + @NEED@ /\ x < s) ==> m x = stackgate_mem r h s x" { assumption }
  have outside "!x. ~(r 31 <= x + @FRAME@ /\ x < r 31) ==> m x = h x"
    { intro
      have no "~(r 31 <= x + @FRAME@ /\ x < r 31)" { assumption }
      have upper "~(s <= x /\ x < s + 32)" { intro; apply no >> arith }
      have lower "~(s <= x + @NEED@ /\ x < s)" { intro; apply no >> arith }
      have old "m x = stackgate_mem r h s x" { apply saved; assumption }
      rewrite [old]; apply stackgate_same; assumption }
  have stub "loaded stackgate_stub m p"
    { apply stackgate_loaded "stackgate_stub" "h" { assumption }
      intro; apply outside; intro
      have deny "~W q" { apply text >> { arith | { use stackgate_bytes; arith } } }
      have pair "R q /\ W q" { apply space >> arith }; cases pair; absurd }
  have link "load 8 m s = r 30"
    { have intact "load 8 m s = load 8 (stackgate_mem r h s) s" { apply load_same; intro; apply saved; intro; arith }
      have reg "!i. r i < WORD" { unfold_at h5 [fine_def]; assumption }
      rewrite [intact]; apply stackgate_link; apply reg }
  have back "k 31 = s"
    { have kept "abi k (stackgate_regs r p s)" { assumption }; unfold_at kept [abi_def]
      have high "!y. 16 <= y /\ y < 64 \/ 192 <= y ==> k y = stackgate_regs r p s y" { assumption }
      have stack0 "k 31 = stackgate_regs r p s 31" { apply high; arith }
      simp [stack0, stackgate_regs_def, UPDATE_def] }
  have end0 "runs R W (Mach k b c (p + 32) m d e) (Mach (stackgate_out k r) b c (r 30) m d e)"
    { apply stackgate_end "R" "W" "m" "p" "r" "s" >> assumption }
  exists "stackgate_out k r" "b" "c" "m" "d" "e"; conjs
  { apply stackgate_trans "R" "W" "Mach r z w p h nf vf" "Mach (stackgate_regs r p s) z w (p + 44) (stackgate_mem r h s) nf vf" { assumption }
    apply stackgate_trans "R" "W" "Mach (stackgate_regs r p s) z w (p + 44) (stackgate_mem r h s) nf vf" "Mach k b c (p + 32) m d e" >> assumption }
  { have result "stackgate_out k r 0 = k 0" { simp [stackgate_out_def, UPDATE_def] }; rewrite [result]; assumption }
  { apply stackgate_abi "k" "r" "p" "s"; assumption }
  { assumption }
qed
