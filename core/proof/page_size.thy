define page_stride k d cap =
  (k = 0 /\ d = 1 /\ cap = 9223372036854775808) \/
  (k = 1 /\ d = 2 /\ cap = 4611686018427387904) \/
  (k = 2 /\ d = 4 /\ cap = 2305843009213693952) \/
  (k = 3 /\ d = 8 /\ cap = 1152921504606846976);

theorem page_stride_facts: !k d cap. page_stride k d cap ==>
  pow2 k = d /\ pow2 (DIFF 63 k) = cap /\ 0 < d /\ 0 < cap /\ cap < WORD /\
  cap * d = 9223372036854775808 /\ amask 1 1 (k + 1) 0 = cap
proof
  intro; unfold_at h1 [page_stride_def]; cases h1 >>
    { simp [amask_def, arep_def, alim_def, WORD_def, aesize_def, arot_def, pow2_num] }
qed

theorem page_length: !k d cap count. page_stride k d cap ==> count < cap ==>
  count <= count * d /\ count * d < 9223372036854775808
proof
  intro; unfold_at h1 [page_stride_def]; cases h1 >> { simp_at h2 []; simp; split >> arith }
qed

theorem page_overflow: !k d cap count. page_stride k d cap ==>
  (cap <= count <=> 9223372036854775808 <= count * d)
proof
  intro; unfold_at h1 [page_stride_def]; cases h1 >> { simp; split >> { intro; arith } }
qed

define page_scale (f:num -> instr) k p q =
  (k = 0 /\ q = p) \/
  (~(k = 0) /\ f p = Ext (AddR 1 0 0 0 1 31 1 k) /\ WADD p 4 = q);

theorem page_scale_step: !k d count q f R W r z c p h nf vf P.
  page_scale f k p q ==> pow2 k = d ==> r 1 = count ==> count * d < WORD ==>
  returns f R W (Mach (UPDATE r 1 (count * d)) z c q h nf vf) P ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; unfold_at h1 [page_scale_def]; cases h1
  { have unit "d = 1" { simp_at h2 []; arith }
    have same "UPDATE r 1 (count * d) = r"
    { ext; rewrite [UPDATE_def]; cases "x = 1" { simp [unit, h3]; arith } { simp } }
    unfold_at h5 [same, h6]; assumption }
  { have pos "0 < d" { note a pow2_pos "k"; unfold_at a [h2]; assumption }
    have big "count * 1 <= count * d" { apply arith_le_mul; arith }
    have low "MOD count WORD = count" { apply within_word; arith }
    have fits "MOD (count * d) WORD = count * d" { apply within_word; assumption }
    have none "aget 1 r 31 = 0" { simp [aget_def, alim_def, WORD_def] }
    apply enter "Ext (AddR 1 0 0 0 1 31 1 k)" { assumption }
    rewrite [go_def, ago_def, aadd_def, ashift_def, asum_def, none]
    simp [aget_def, aput_def, alim_def, h2, h3, low, fits, h7]; assumption }
qed

define page_checked (r:num -> num) cap = UPDATE (UPDATE r 8 cap) 7 12;

define page_ready r cap bytes = UPDATE (UPDATE (page_checked r cap) 1 bytes) 0 0;

theorem page_checked_regs: !r cap.
  page_checked r cap 1 = r 1 /\ page_checked r cap 7 = 12 /\ page_checked r cap 8 = cap /\
  (!i. ~(i = 7) ==> ~(i = 8) ==> page_checked r cap i = r i)
proof
  intro; unfold [page_checked_def, UPDATE_def]; conjs >> { simp | { intro; simp } }
qed

theorem page_ready_regs: !r cap bytes.
  page_ready r cap bytes 0 = 0 /\ page_ready r cap bytes 1 = bytes /\
  page_ready r cap bytes 7 = 12 /\ page_ready r cap bytes 8 = cap /\
  (!i. ~(i = 0) ==> ~(i = 1) ==> ~(i = 7) ==> ~(i = 8) ==> page_ready r cap bytes i = r i)
proof
  intro; unfold [page_ready_def, page_checked_def, UPDATE_def]; conjs >> { simp | { intro; simp } }
qed

theorem page_check_step: !k d cap count overflow bad f R W r z c p h nf vf P.
  page_stride k d cap ==> r 1 = count ==>
  f p = Ext (LogI 1 1 8 31 1 (k + 1) 0) ==> f (p + 4) = Cmp 1 8 ==>
  f (p + 8) = Movz 7 12 ==> f (p + 12) = Bhs overflow ==>
  p + 16 < WORD ==> WADD (p + 12) overflow = bad ==>
  (!n o. cap <= count ==> returns f R W (Mach (page_checked r cap) (count = cap) T bad h n o) P) ==>
  (!n o. count < cap ==> returns f R W (Mach (page_checked r cap) F F (p + 16) h n o) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; use page_stride_facts "k" "d" "cap"
  have load "ago (LogI 1 1 8 31 1 (k + 1) 0) R W r z c p h nf vf = Mach (UPDATE r 8 cap) z c (WADD p 4) h nf vf"
  { apply mask_load >> assumption }
  have a "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have b "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  have e "WADD (p + 8) 4 = p + 12" { apply wadd_small >> arith }
  have g "WADD (p + 12) 4 = p + 16" { apply wadd_small >> arith }
  have one "UPDATE r 8 cap 1 = count" { simp [UPDATE_def, h2] }
  have eight "UPDATE r 8 cap 8 = cap" { simp [UPDATE_def] }
  apply enter "Ext (LogI 1 1 8 31 1 (k + 1) 0)" { assumption }
  rewrite [go_def, load, a]
  apply enter "Cmp 1 8" { assumption }
  rewrite [go_def, b, one, eight]
  apply enter "Movz 7 12" { assumption }
  rewrite [go_def, e]
  apply enter "Bhs overflow" { assumption }
  rewrite [go_def, g, h8]; by_cases "cap <= count"
  { unfold_at h9 [page_checked_def]; simp; apply h9; assumption }
  { have low "~(count = cap)" { arith }
    unfold_at h10 [page_checked_def]; simp [low]; apply h10; arith }
qed

theorem page_size_step: !k d cap count overflow bad q empty skip f R W r z c p h nf vf P.
  page_stride k d cap ==> r 1 = count ==>
  f p = Ext (LogI 1 1 8 31 1 (k + 1) 0) ==> f (p + 4) = Cmp 1 8 ==>
  f (p + 8) = Movz 7 12 ==> f (p + 12) = Bhs overflow ==>
  p + 16 < WORD ==> WADD (p + 12) overflow = bad ==>
  page_scale f k (p + 16) q ==> f q = Movz 0 0 ==> f (q + 4) = Cbz 1 empty ==>
  q + 8 < WORD ==> WADD (q + 4) empty = skip ==>
  (!n o. cap <= count ==> returns f R W (Mach (page_checked r cap) (count = cap) T bad h n o) P) ==>
  (!n o. count = 0 ==> returns f R W (Mach (page_ready r cap 0) F F skip h n o) P) ==>
  (!n o. 0 < count ==> count < cap ==> 0 < count * d ==> count * d < 9223372036854775808 ==>
    returns f R W (Mach (page_ready r cap (count * d)) F F (q + 8) h n o) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; apply page_check_step "k" "d" "cap" "count" "overflow" "bad"
    { assumption } { assumption } { assumption } { assumption } { assumption }
    { assumption } { assumption } { assumption } { assumption }
  intro; use page_stride_facts "k" "d" "cap"; use page_length "k" "d" "cap" "count"
  apply page_scale_step "k" "d" "count" "q" { assumption } { assumption }
    { simp [page_checked_def, UPDATE_def, h2] }
    { unfold [WORD_def]; arith }
  have a "WADD q 4 = q + 4" { apply wadd_small >> arith }
  have b "WADD (q + 4) 4 = q + 8" { apply wadd_small >> arith }
  have bytes "UPDATE (UPDATE (page_checked r cap) 1 (count * d)) 0 0 1 = count * d" { simp [UPDATE_def] }
  apply enter "Movz 0 0" { assumption }
  rewrite [go_def, a]
  apply enter "Cbz 1 empty" { assumption }
  rewrite [go_def, bytes, b, h13]; by_cases "count * d = 0"
  { unfold_at h15 [page_ready_def]; simp; apply h15; arith }
  { have some "0 < count" { cases "count = 0" { have zero "count * d = 0" { simp [arith_mult_0l] }; absurd } { arith } }
    unfold_at h16 [page_ready_def]; simp; apply h16 >> arith }
qed

theorem page_release_size_step: !k d cap count empty skip q f R W r z c p h nf vf P.
  page_stride k d cap ==> r 1 = count ==> count < cap ==>
  f p = Cbz 1 empty ==> p + 4 < WORD ==> WADD p empty = skip ==> page_scale f k (p + 4) q ==>
  (count = 0 ==> returns f R W (Mach r z c skip h nf vf) P) ==>
  (0 < count ==> 0 < count * d ==> count * d < 9223372036854775808 ==>
    returns f R W (Mach (UPDATE r 1 (count * d)) z c q h nf vf) P) ==>
  returns f R W (Mach r z c p h nf vf) P
proof
  intro; have a "WADD p 4 = p + 4" { apply wadd_small >> arith }
  apply enter "Cbz 1 empty" { assumption }
  rewrite [go_def, h2, h6, a]; by_cases "count = 0"
  { simp; apply h8; assumption }
  { simp; use page_stride_facts "k" "d" "cap"; use page_length "k" "d" "cap" "count"
    apply page_scale_step "k" "d" "count" "q"
      { assumption } { assumption } { assumption } { unfold [WORD_def]; arith }
    apply h9 >> arith }
qed
