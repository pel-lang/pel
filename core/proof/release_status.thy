define release_regs (r:num -> num) prior e = if e = 0 then r else UPDATE r 6 prior;

define release_record both h s e =
  if both then store 8 (store 8 h (s + 8) e) (s + 16) 0 else store 8 h (s + 8) e;

define release_memory both h s prior e =
  if e = 0 then h else if prior = 0 then release_record both h s e else h;

theorem release_status_load: !both h s prior e.
  load 8 h (s + 8) = prior ==> e < WORD ==>
  load 8 (release_memory both h s prior e) (s + 8) = (if prior = 0 then e else prior)
proof
  intro
  have saved "load 8 (store 8 h (s + 8) e) (s + 8) = e"
  { apply store_load_same { arith } { rewrite [octet_limit_word]; assumption } }
  have kept "load 8 (store 8 (store 8 h (s + 8) e) (s + 16) 0) (s + 8) = load 8 (store 8 h (s + 8) e) (s + 8)"
  { apply store_load_below; arith }
  unfold [release_memory_def, release_record_def]
  cases "e = 0" >> { cases "prior = 0" >> { cases "both:bool" >> simp [kept, saved, h1] } }
qed

theorem release_value_load: !h s prior e.
  load 8 (release_memory T h s prior e) (s + 16) =
  (if e = 0 then load 8 h (s + 16) else if prior = 0 then 0 else load 8 h (s + 16))
proof
  intro
  have cleared "load 8 (store 8 (store 8 h (s + 8) e) (s + 16) 0) (s + 16) = 0"
  { apply store_load_same { arith } { simp [octet_limit_word, WORD_def] } }
  unfold [release_memory_def, release_record_def]
  cases "e = 0" >> { cases "prior = 0" >> simp [cleared] }
qed

theorem release_record_slot: !both h s e i.
  i = 0 \/ 24 <= i ==>
  load 8 (release_record both h s e) (s + i) = load 8 h (s + i)
proof
  intro
  have one "load 8 (store 8 h (s + 8) e) (s + i) = load 8 h (s + i)"
  { cases h1 { apply store_load_below; arith } { apply store_load_above; arith } }
  have two "load 8 (store 8 (store 8 h (s + 8) e) (s + 16) 0) (s + i) = load 8 (store 8 h (s + 8) e) (s + i)"
  { cases h1 { apply store_load_below; arith } { apply store_load_above; arith } }
  cases "both:bool" >> simp [release_record_def, two, one]
qed

theorem release_slot: !both h s prior e i.
  i = 0 \/ 24 <= i ==>
  load 8 (release_memory both h s prior e) (s + i) = load 8 h (s + i)
proof
  intro
  have same "load 8 (release_record both h s e) (s + i) = load 8 h (s + i)" { apply release_record_slot; assumption }
  cases "e = 0" >> { cases "prior = 0" >> simp [release_memory_def, same] }
qed

theorem release_status_store_at: !i s e f R W r z c q h a b P.
  f q = Strx 7 i ==> q + 4 < WORD ==> r 31 + i = s + 8 ==> MOD (r 31) 16 = 0 ==> s + 16 < WORD ==>
  permits W (s + 8) 8 ==> r 7 = e ==>
  returns f R W (Mach r z c (q + 4) (store 8 h (s + 8) e) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof
  intro
  have next "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have bound "s + 8 + 8 < WORD" { arith }
  unfold_at h6 [permits_def]
  apply enter "Strx 7 i" { assumption }
  rewrite [go_def, h3, h7, next]; simp [h4, bound, h6]; assumption
qed

theorem release_value_store_at: !i s e f R W r z c q h a b P.
  f q = Strx 7 i ==> f (q + 4) = Ext (Ldst 3 0 31 31 0 (i + 8)) ==> q + 8 < WORD ==>
  r 31 + i = s + 8 ==> MOD (r 31) 16 = 0 ==> s + 24 < WORD ==> permits W (s + 8) 8 ==> permits W (s + 16) 8 ==> r 7 = e ==>
  returns f R W (Mach r z c (q + 8) (store 8 (store 8 h (s + 8) e) (s + 16) 0) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof
  intro
  apply release_status_store_at "i" "s" "e" { assumption } { arith } { assumption } { assumption } { arith } { assumption } { assumption }
  have next "WADD (q + 4) 4 = q + 8" { apply wadd_small >> arith }
  have ptr "WADD (r 31) (i + 8) = s + 16" { apply wadd_small >> arith }
  have zero "aget 1 r 31 = 0" { simp [aget_def, alim_def, WORD_def] }
  have ok "aok W r 31 (s + 16) 8 = T"
  { unfold_at h8 [permits_def]; rewrite [aok_def]; simp [h5, h8]; arith }
  apply enter "Ext (Ldst 3 0 31 31 0 (i + 8))" { assumption }
  rewrite [go_def, ago_def, amem_def, aaddr_def, awb_def, ptr, next, zero, pow2_three]
  simp [ok]; assumption
qed

theorem release_branch_at: !i both n k s prior e f R W r z c q h a b P.
  f q = Cbz 7 n ==> f (q + 4) = Ldrx 6 i ==> f (q + 8) = Ext (Cbr 1 1 6 k) ==>
  8 + k = n ==> 12 <= n ==> q + n < WORD ==>
  r 31 + i = s + 8 ==> MOD (r 31) 16 = 0 ==> s + 16 < WORD ==> permits R (s + 8) 8 ==>
  load 8 h (s + 8) = prior ==> prior < WORD ==> r 7 = e ==>
  (returns f R W (Mach (UPDATE r 6 prior) z c (q + n) (release_record both h s e) a b) P ==>
   returns f R W (Mach (UPDATE r 6 prior) z c (q + 12) h a b) P) ==>
  returns f R W (Mach (release_regs r prior e) z c (q + n) (release_memory both h s prior e) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof
  intro
  cases "e = 0"
  { have done "WADD q n = q + n" { apply wadd_small >> arith }
    apply empty_test "7" "e" "q + n" "n" { assumption } { assumption } { simp [done] }
    simp_at h15 [release_regs_def, release_memory_def]; assumption }
  { have read "WADD q 4 = q + 4" { apply wadd_small >> arith }
    apply empty_test "7" "e" "q + 4" "n" { assumption } { assumption } { simp [read] }
    have test "WADD (q + 4) 4 = q + 8" { apply wadd_small >> arith }
    have bound "s + 8 + 8 < WORD" { arith }
    unfold_at h10 [permits_def]
    apply enter "Ldrx 6 i" { assumption }
    rewrite [go_def, h7, h11, test]; simp [h8, bound, h10]
    cases "prior = 0"
    { have save "WADD (q + 8) 4 = q + 12" { apply wadd_small >> arith }
      apply filled_test "6" "prior" "q + 12" "k" { assumption } { arith } { simp [UPDATE_def] } { assumption } { simp [save] }
      apply h14; simp_at h15 [release_regs_def, release_memory_def]; simp; assumption }
    { have done "WADD (q + 8) k = q + n" { apply wadd_small >> arith }
      apply filled_test "6" "prior" "q + n" "k" { assumption } { arith } { simp [UPDATE_def] } { assumption } { simp [done] }
      simp_at h15 [release_regs_def, release_memory_def]; assumption } }
qed

theorem release_status_step_at: !i s prior e f R W r z c q h a b P.
  f q = Cbz 7 16 ==> f (q + 4) = Ldrx 6 i ==> f (q + 8) = Ext (Cbr 1 1 6 8) ==>
  f (q + 12) = Strx 7 i ==> q + 16 < WORD ==>
  r 31 + i = s + 8 ==> MOD (r 31) 16 = 0 ==> s + 16 < WORD ==> permits R (s + 8) 8 ==> permits W (s + 8) 8 ==>
  load 8 h (s + 8) = prior ==> prior < WORD ==> r 7 = e ==>
  returns f R W (Mach (release_regs r prior e) z c (q + 16) (release_memory F h s prior e) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof
  intro
  apply release_branch_at "i" "F" "16" "8" "s" "prior" "e" >>
  { assumption | arith |
    { intro
      have next "q + 12 + 4 = q + 16" { arith }
      simp_at h15 [release_record_def, UPDATE_def]
      apply release_status_store_at "i" "s" "e" >> { assumption | arith | { simp [UPDATE_def, next] >> assumption } } } }
qed

theorem release_value_step_at: !i s prior e f R W r z c q h a b P.
  f q = Cbz 7 20 ==> f (q + 4) = Ldrx 6 i ==> f (q + 8) = Ext (Cbr 1 1 6 12) ==>
  f (q + 12) = Strx 7 i ==> f (q + 16) = Ext (Ldst 3 0 31 31 0 (i + 8)) ==> q + 20 < WORD ==>
  r 31 + i = s + 8 ==> MOD (r 31) 16 = 0 ==> s + 24 < WORD ==>
  permits R (s + 8) 8 ==> permits W (s + 8) 8 ==> permits W (s + 16) 8 ==>
  load 8 h (s + 8) = prior ==> prior < WORD ==> r 7 = e ==>
  returns f R W (Mach (release_regs r prior e) z c (q + 20) (release_memory T h s prior e) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof
  intro
  apply release_branch_at "i" "T" "20" "12" "s" "prior" "e" >>
  { assumption | arith |
    { intro
      have here "q + 12 + 4 = q + 16" { arith }
      have next "q + 12 + 8 = q + 20" { arith }
      simp_at h17 [release_record_def, UPDATE_def]
      apply release_value_store_at "i" "s" "e" >> { assumption | arith | { simp [UPDATE_def, here, next] >> assumption } } } }
qed

theorem release_status_store: !s e f R W r z c q h a b P.
  f q = Strx 7 8 ==> q + 4 < WORD ==> r 31 = s ==> MOD s 16 = 0 ==> s + 16 < WORD ==>
  permits W (s + 8) 8 ==> r 7 = e ==>
  returns f R W (Mach r z c (q + 4) (store 8 h (s + 8) e) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof intro; apply release_status_store_at "8" "s" "e" >> { assumption | arith | { simp; assumption } } qed

theorem release_value_store: !s e f R W r z c q h a b P.
  f q = Strx 7 8 ==> f (q + 4) = Ext (Ldst 3 0 31 31 0 16) ==> q + 8 < WORD ==>
  r 31 = s ==> MOD s 16 = 0 ==> s + 24 < WORD ==> permits W (s + 8) 8 ==> permits W (s + 16) 8 ==> r 7 = e ==>
  returns f R W (Mach r z c (q + 8) (store 8 (store 8 h (s + 8) e) (s + 16) 0) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof intro; apply release_value_store_at "8" "s" "e" >> { assumption | arith | { simp; assumption } } qed

theorem release_branch: !both n k s prior e f R W r z c q h a b P.
  f q = Cbz 7 n ==> f (q + 4) = Ldrx 6 8 ==> f (q + 8) = Ext (Cbr 1 1 6 k) ==>
  8 + k = n ==> 12 <= n ==> q + n < WORD ==>
  r 31 = s ==> MOD s 16 = 0 ==> s + 16 < WORD ==> permits R (s + 8) 8 ==>
  load 8 h (s + 8) = prior ==> prior < WORD ==> r 7 = e ==>
  (returns f R W (Mach (UPDATE r 6 prior) z c (q + n) (release_record both h s e) a b) P ==>
   returns f R W (Mach (UPDATE r 6 prior) z c (q + 12) h a b) P) ==>
  returns f R W (Mach (release_regs r prior e) z c (q + n) (release_memory both h s prior e) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof intro; apply release_branch_at "8" "both" "n" "k" "s" "prior" "e" >> { assumption | arith | { simp; assumption } } qed

theorem release_status_step: !s prior e f R W r z c q h a b P.
  f q = Cbz 7 16 ==> f (q + 4) = Ldrx 6 8 ==> f (q + 8) = Ext (Cbr 1 1 6 8) ==>
  f (q + 12) = Strx 7 8 ==> q + 16 < WORD ==>
  r 31 = s ==> MOD s 16 = 0 ==> s + 16 < WORD ==> permits R (s + 8) 8 ==> permits W (s + 8) 8 ==>
  load 8 h (s + 8) = prior ==> prior < WORD ==> r 7 = e ==>
  returns f R W (Mach (release_regs r prior e) z c (q + 16) (release_memory F h s prior e) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof intro; apply release_status_step_at "8" "s" "prior" "e" >> { assumption | arith | { simp; assumption } } qed

theorem release_value_step: !s prior e f R W r z c q h a b P.
  f q = Cbz 7 20 ==> f (q + 4) = Ldrx 6 8 ==> f (q + 8) = Ext (Cbr 1 1 6 12) ==>
  f (q + 12) = Strx 7 8 ==> f (q + 16) = Ext (Ldst 3 0 31 31 0 16) ==> q + 20 < WORD ==>
  r 31 = s ==> MOD s 16 = 0 ==> s + 24 < WORD ==>
  permits R (s + 8) 8 ==> permits W (s + 8) 8 ==> permits W (s + 16) 8 ==>
  load 8 h (s + 8) = prior ==> prior < WORD ==> r 7 = e ==>
  returns f R W (Mach (release_regs r prior e) z c (q + 20) (release_memory T h s prior e) a b) P ==>
  returns f R W (Mach r z c q h a b) P
proof intro; apply release_value_step_at "8" "s" "prior" "e" >> { assumption | arith | { simp; assumption } } qed
