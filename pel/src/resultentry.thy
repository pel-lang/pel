define duo_code =
  Cons (Subsp 32) (Cons (Strx 30 0) (Cons (Spadd @POINTER@ 16)
  (Cons (Movz @LENGTH@ 2) (Cons (Adr 9 32) (Cons (Blr 9)
  (Cons (Ldrx 1 16) (Cons (Cbz 1 8) (Cons (Ldrx 0 24)
  (Cons (Ldrx 30 0) (Cons (Addsp 32) (Cons Ret Nil)))))))))));

evaluate duo_stub duo_compiled = assemble duo_code
  [duo_code_def, assemble_def, encode_def, split_word_def];

evaluate duo_machine duo_made = join duo_stub program_machine
  [duo_stub_def, program_machine_def];

evaluate duo_size duo_sized = blen duo_machine [duo_machine_def];

theorem duo_installed: !h p. aligned p /\ loaded duo_stub h p ==>
  installed duo_code (fetch h) p
proof
  rewrite [duo_stub_def, duo_code_def]
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_subsp >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_strx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_spadd >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_movz >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_adr >> simp [sext_def] } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_blr >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_ldrx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_cbz >> simp [sext_def] } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_ldrx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_ldrx >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_addsp >> simp } }
  apply load_word { apply dec_by { simp [word_def, encode_def] } { apply trip_ret } }
  intro; apply load_nil >> assumption
qed

theorem duo_bytes: blen duo_stub = 48
proof simp [duo_stub_def, blen_def] qed

@FRAME_LEMMAS@

theorem duo_run: !p R W h r z w q nf vf t.
  loaded duo_stub h p /\ aligned p /\ untouched W p (p + 48) /\
  (!f. installed duo_code f p ==> reaches f R W (Mach r z w q h nf vf) t) ==>
  runs R W (Mach r z w q h nf vf) t
proof
  intro
  have path "reaches (within p (p + 48) (fetch h)) R W (Mach r z w q h nf vf) t"
    { apply h4
      apply installed_within { apply duo_installed >> assumption } { arith }
        { simp [duo_code_def, size_def]; arith } }
  note dyn reaches_runs "within p (p + 48) (fetch h)" "R" "W" "Mach r z w q h nf vf" "t"
  apply dyn "h"
  { intro; simp }
  { intro1; intro1; intro1; apply fetch_fixed "W" >> assumption }
qed

define duo_mem (r:num -> num) h s = store 8 h s (r 30);

define duo_regs (r:num -> num) p s =
  UPDATE (UPDATE (UPDATE (UPDATE (UPDATE r 31 s) @POINTER@ (s + 16)) @LENGTH@ 2) 9 (p + 48)) 30 (p + 24);

theorem duo_begin: !R W h p r s z w nf vf.
  loaded duo_stub h p /\ aligned p /\ untouched W p (p + 48) /\ p + 48 < WORD /\
  r 31 = s + 32 /\ r 31 < WORD /\ MOD s 16 = 0 /\ (!x. s <= x /\ x < s + 32 ==> W x) ==>
  runs R W (Mach r z w p h nf vf)
    (Mach (duo_regs r p s) z w (p + 48) (duo_mem r h s) nf vf)
proof
  intro
  apply duo_run "p" { assumption } { assumption } { assumption }
  intro
  unfold_at h9 [duo_code_def, installed_def, add_assoc]
  have i0 "f p = Subsp 32" { assumption }
  have w0 "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have i1 "f (p + 4) = Strx 30 0" { assumption }
  have w1 "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have i2 "f (p + 8) = Spadd @POINTER@ 16" { assumption }
  have w2 "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have i3 "f (p + 12) = Movz @LENGTH@ 2" { assumption }
  have w3 "WADD (p + 12) 4 = p + 16" { apply wadd_small >> arith }
  have i4 "f (p + 16) = Adr 9 32" { assumption }
  have w4 "WADD (p + 16) 4 = p + 20" { apply wadd_small >> arith }
  have i5 "f (p + 20) = Blr 9" { assumption }
  have w5 "WADD (p + 20) 4 = p + 24" { apply wadd_small >> arith }
  have down "WSUB (r 31) 32 = s" { apply wsub_small >> assumption }
  have save0 "(MOD s 16 = 0 /\ s + 0 + 8 < WORD /\ (!j. j < 8 ==> W (s + 0 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have args "WADD s 16 = s + 16" { apply wadd_small >> arith }
  have enter "WADD (p + 16) 32 = p + 48" { apply wadd_small >> arith }
  apply reaches_rule2; rewrite [step_def, i0, go_def, w0, down]
  apply reaches_rule2; rewrite [step_def, i1, go_def, w1, update_at, save0]; simp []
  apply reaches_rule2; rewrite [step_def, i2, go_def, w2, update_at, args]
  apply reaches_rule2; rewrite [step_def, i3, go_def, w3]
  apply reaches_rule2; rewrite [step_def, i4, go_def, w4, enter]
  apply reaches_rule2; rewrite [step_def, i5, go_def, w5]
  simp [duo_regs_def, duo_mem_def, UPDATE_def]; apply reaches_rule1
qed

define duo_values (k:num -> num) (h:num -> num) s =
  (if load 8 h (s + 16) = 0 then UPDATE k 1 0 else UPDATE (UPDATE k 1 (load 8 h (s + 16))) 0 (load 8 h (s + 24)));

define duo_out (k:num -> num) (r:num -> num) = UPDATE (UPDATE k 30 (r 30)) 31 (r 31);

theorem duo_end: !R W h p r s k z w nf vf.
  loaded duo_stub h p /\ aligned p /\ untouched W p (p + 48) /\ p + 48 < WORD /\
  r 31 = s + 32 /\ r 31 < WORD /\ MOD s 16 = 0 /\ (!x. s <= x /\ x < s + 32 ==> R x) /\
  k 31 = s /\ load 8 h s = r 30 ==>
  runs R W (Mach k z w (p + 24) h nf vf)
    (Mach (duo_out (duo_values k h s) r) z w (r 30) h nf vf)
proof
  intro
  apply duo_run "p" { assumption } { assumption } { assumption }
  intro
  unfold_at h11 [duo_code_def, installed_def, add_assoc]
  have i6 "f (p + 24) = Ldrx 1 16" { assumption }
  have w6 "WADD (p + 24) 4 = p + 28" { apply wadd_small >> arith }
  have i7 "f (p + 28) = Cbz 1 8" { assumption }
  have w7 "WADD (p + 28) 4 = p + 32" { apply wadd_small >> arith }
  have i8 "f (p + 32) = Ldrx 0 24" { assumption }
  have w8 "WADD (p + 32) 4 = p + 36" { apply wadd_small >> arith }
  have i9 "f (p + 36) = Ldrx 30 0" { assumption }
  have w9 "WADD (p + 36) 4 = p + 40" { apply wadd_small >> arith }
  have i10 "f (p + 40) = Addsp 32" { assumption }
  have w10 "WADD (p + 40) 4 = p + 44" { apply wadd_small >> arith }
  have i11 "f (p + 44) = Ret" { assumption }
  have access "(MOD s 16 = 0 /\ s + 0 + 8 < WORD /\ (!j. j < 8 ==> R (s + 0 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have rd16 "(MOD s 16 = 0 /\ s + 16 + 8 < WORD /\ (!j. j < 8 ==> R (s + 16 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have rd24 "(MOD s 16 = 0 /\ s + 24 + 8 < WORD /\ (!j. j < 8 ==> R (s + 24 + j))) <=> T"
    { split { intro; simp }; intro; conjs >> { assumption | arith | { intro; apply h8 >> arith } } }
  have first "(s + 8 < WORD /\ (!j. j < 8 ==> R (s + j))) <=> T"
    { split { intro; simp }; intro; split { arith } { intro; apply h8 >> arith } }
  have second "(s + 24 + 8 < WORD /\ (!j. j < 8 ==> R (s + 24 + j))) <=> T"
    { split { intro; simp }; intro; split { arith } { intro; apply h8 >> arith } }
  have up "WADD s 32 = r 31" { apply wadd_small >> arith }
  have skip "WADD (p + 28) 8 = p + 36" { apply wadd_small >> arith }
  apply reaches_rule2; rewrite [step_def, i6, go_def, w6, h9, rd16]; simp []
  apply reaches_rule2; rewrite [step_def, i7, go_def, w7, skip]
  cases "load 8 h (s + 16) = 0"
  { simp [UPDATE_def, duo_values_def]
    apply reaches_rule2; rewrite [step_def, i9, go_def, w9]; simp [UPDATE_def, access, first]
    apply reaches_rule2; rewrite [step_def, i10, go_def, w10]
    apply reaches_rule2; rewrite [step_def, i11, go_def]
    simp [duo_out_def, UPDATE_def, up]; apply reaches_rule1 }
  { simp [UPDATE_def, duo_values_def]
    apply reaches_rule2; rewrite [step_def, i8, go_def, w8]; simp [UPDATE_def, rd24, second]
    apply reaches_rule2; rewrite [step_def, i9, go_def, w9]; simp [UPDATE_def, access, first]
    apply reaches_rule2; rewrite [step_def, i10, go_def, w10]
    apply reaches_rule2; rewrite [step_def, i11, go_def]
    simp [duo_out_def, UPDATE_def, up]; apply reaches_rule1 }
qed

theorem duo_abi: !k r p s h.
  abi k (duo_regs r p s) ==> abi (duo_out (duo_values k h s) r) r
proof
  intro
  unfold_at h1 [abi_def]; unfold [abi_def]; intro
  cases "y = 31" { simp [duo_out_def, UPDATE_def] }
  cases "y = 30" { simp [duo_out_def, UPDATE_def] }
  have eq "k y = duo_regs r p s y" { apply h1; assumption }
  have low "~(y = @POINTER@) /\ ~(y = @LENGTH@) /\ ~(y = 9) /\ ~(y = 0) /\ ~(y = 1)" { cases h2 >> { conjs >> arith } }
  cases "load 8 h (s + 16) = 0" >> simp [duo_out_def, duo_values_def, duo_regs_def, UPDATE_def, eq, low]
qed

theorem duo_same: !r h s x. ~(s <= x /\ x < s + 32) ==> duo_mem r h s x = h x
proof
  intro; unfold [duo_mem_def]
  apply store_outside
  cases "x < s" { left; assumption }
  right; cases "x < s + 32"
  { have bad "s <= x /\ x < s + 32" { split >> arith }; absurd }
  arith
qed

theorem duo_fine: !r h p s. fine r h /\ s + 32 < WORD /\ p + 48 < WORD ==>
  fine (duo_regs r p s) (duo_mem r h s)
proof
  intro; unfold [duo_mem_def, duo_regs_def]; apply fine_store
  apply fine_update { apply fine_update { apply fine_update { apply fine_update
    { apply fine_update >> { assumption | arith } } { arith } } { arith [WORD_def] } } { arith } } { arith }
qed

theorem duo_tag: !(r:num -> num) (h:num -> num) v u a.
  pel_main_ensures @INPUTS@ v u a ==> sq_at u 0 <= 1
proof intro; unfold_at h1 [pel_main_ensures_def]; assumption qed

theorem duo_chosen: !r k h s u.
  (!i. i < 2 ==> load 8 h (s + 16 + 8 * i) = sq_at u i) ==>
  duo_out (duo_values k h s) r 1 = sq_at u 0 /\
  duo_out (duo_values k h s) r 0 = (if sq_at u 0 = 0 then k 0 else sq_at u 1)
proof
  intro
  have zero "load 8 h (s + 16 + 8 * 0) = sq_at u 0" { apply h1; simp }
  have one "load 8 h (s + 16 + 8 * 1) = sq_at u 1" { apply h1; simp }
  have offset "s + 16 + 8 = s + 24" { arith }
  simp_at zero []; simp_at one [offset]
  cases "sq_at u 0 = 0" >> simp [duo_out_def, duo_values_def, UPDATE_def]
qed
