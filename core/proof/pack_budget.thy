define pack_budget_code pad (f:num -> instr) p back =
  f p = Ext (AddX 0 0 1 7 7 8 4 0) /\
  f (p + 4) = Ext (Bcond 13 28) /\
  f (p + 8) = Ext (AddI 1 1 1 31 7 8) /\
  f (p + 12) = Subi 8 5 16 /\
  f (p + 16) = Ext (Csel 1 0 0 5 8 5 0) /\
  f (p + 20) = Ext (AddI 1 1 1 31 1 80) /\
  f (p + 24) = Bhs back /\
  f (p + 28) = Branch (384 + pad);

theorem pack_budget_test: !pad back k d f R W v z c p m nf vf post.
  pack_budget_code pad f p back ==> p + 32 < WORD ==> 1 <= k ==> k <= 8 ==> d <= 16 ==>
  v 7 = k ==> v 8 = MOD (255 * d) 256 ==>
  (k <= d ==> !a z c nf vf. returns f R W (Mach (UPDATE v 7 a) z c (p + 32) m nf vf) post) ==>
  (d < k ==> !z c nf vf. returns f R W (Mach (UPDATE v 7 (DIFF k d)) z c (p + 8) m nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  obtain ext "?y. MOD (aext 4 (MOD (255 * d) 256) * pow2 0) (alim 0) = y"
  { exists "MOD (aext 4 (MOD (255 * d) 256) * pow2 0) (alim 0)"; simp }
  obtain sum "?t. asum 0 0 k y F = t" { exists "asum 0 0 k y F"; simp }
  have operand "y = MOD (aext 4 (MOD (255 * d) 256) * pow2 0) (alim 0)" { arith }
  have total "t = asum 0 0 k y F" { arith }
  use pack_scan_branch "k" "d" "y" "t"
  have need "agetsp 0 v 7 = k" { apply take_sp "0" "7" "k" { assumption } { apply keep_low; arith } }
  have mask "aget 1 v 8 = MOD (255 * d) 256"
  { apply take_reg "1" "8" "MOD (255 * d) 256" { assumption } { arith }
    { apply keep_word; unfold [WORD_def]; arith } }
  have pc "WADD p 4 = p + 4" { apply wadd_small >> arith }
  have hit "WADD (p + 4) 28 = p + 32" { apply wadd_small >> arith }
  have miss "WADD (p + 4) 4 = p + 8" { apply wadd_small >> arith }
  unfold_at h1 [pack_budget_code_def]
  apply enter "Ext (AddX 0 0 1 7 7 8 4 0)" { assumption }
  rewrite [go_def, ago_def, aadd_def, aput_def, need, mask, ext, sum, pc, select_no]
  apply step_cond "13" "k <= d" "28" "if k <= d then p + 32 else p + 8"
  { assumption } { assumption } { rewrite [hit, miss] }
  cases "k <= d"
  { have le "(k <= d) = T" { simp }; rewrite [le, select_yes]; apply h8; assumption }
  { have gt "(k <= d) = F" { simp }
    have left "MOD t (alim 0) = DIFF k d" { apply h11; arith }
    rewrite [gt, select_no, left]; apply h9; arith }
qed

theorem pack_budget_route: !pad back q j f R W v z c p m nf vf post.
  pack_budget_code pad f p back ==> WADD (p + 24) back = q ==> p + 412 + pad < WORD ==> v 1 = j ==> j < WORD ==>
  (!z c nf vf. returns f R W (Mach v z c (if 80 <= j then q else p + 412 + pad) m nf vf) post) ==>
  returns f R W (Mach v z c (p + 20) m nf vf) post
proof
  intro
  have next "WADD (p + 24) 4 = p + 28" { apply wadd_small >> arith }
  have tail "WADD (p + 28) (384 + pad) = p + 412 + pad" { apply wadd_small >> arith }
  unfold_at h1 [pack_budget_code_def]
  apply step_compare_small "1" "1" "j" "80" "p + 24"
  { assumption } { apply take_sp "1" "1" "j" { assumption } { apply keep_word; assumption } }
  { apply low_word; assumption } { simp [alim_def, WORD_def] } { apply wadd_small >> arith }
  intro; apply enter "Bhs back" { assumption }
  cases "80 <= j"
  { have high "(80 <= j) = T" { simp }
    rewrite [go_def, high, select_yes, h2]; unfold_at h6 [high, select_yes]; apply h6 }
  { have low "(80 <= j) = F" { simp }
    rewrite [go_def, low, select_no, next]; apply enter "Branch (384 + pad)" { assumption }
    rewrite [go_def, tail]; unfold_at h6 [low, select_no]; apply h6 }
qed

theorem pack_budget_trim: !pad back base j e k q f R W v z c p m nf vf post.
  pack_budget_code pad f p back ==> WADD (p + 24) back = q ==> p + 412 + pad < WORD ==>
  v 1 = j ==> v 5 = base + e ==> j < WORD ==> 16 <= e ==> base + e < WORD ==> k <= 8 ==>
  (!u z c nf vf. u 1 = j ==> u 5 = base + (if k = 8 then DIFF e 16 else e) ==> u 7 = k ==>
    (!t. ~(t = 5) ==> ~(t = 7) ==> ~(t = 8) ==> u t = v t) ==> vget u 27 = vget v 27 ==>
    returns f R W (Mach u z c (if 80 <= j then q else p + 412 + pad) m nf vf) post) ==>
  returns f R W (Mach (UPDATE v 7 k) z c (p + 8) m nf vf) post
proof
  intro
  have pc "WADD (p + 12) 4 = p + 16" { apply wadd_small >> arith }
  have cut "WSUB (UPDATE v 7 k 5) 16 = base + DIFF e 16"
  { have old "UPDATE v 7 k 5 = base + e" { simp [UPDATE_def] }
    have sub "WSUB (base + e) 16 = DIFF (base + e) 16" { apply checked_sub >> arith }
    rewrite [old, sub]; diffs; arith }
  have short "base + DIFF e 16 < WORD" { diffs; arith }
  apply step_compare_small "1" "7" "k" "8" "p + 12"
  { unfold_at h1 [pack_budget_code_def]; assumption }
  { apply take_sp "1" "7" "k" { simp [UPDATE_def] } { apply keep_word; unfold [WORD_def]; arith } }
  { simp [alim_def, WORD_def]; arith } { simp [alim_def, WORD_def] } { apply wadd_small >> arith }
  intro; apply enter "Subi 8 5 16" { unfold_at h1 [pack_budget_code_def]; assumption }
  rewrite [go_def, cut, pc]
  apply step_pick "1" "0" "0" "8" "5" "base + DIFF e 16" "base + e" "0" "5" "base + (if k = 8 then DIFF e 16 else e)" "p + 20"
  { unfold_at h1 [pack_budget_code_def]; assumption } { arith }
  { apply take_reg "1" "8" "base + DIFF e 16" { simp [UPDATE_def] } { arith } { apply keep_word; assumption } }
  { apply take_reg "1" "5" "base + e" { simp [UPDATE_def] } { arith } { apply keep_word; assumption } }
  { cases "k = 8" >> { simp [aholds_def, acs_def]; apply keep_word; assumption } }
  { apply wadd_small >> arith }
  apply pack_budget_route "pad" "back" "q" "j"
  { assumption } { assumption } { assumption } { simp [UPDATE_def] } { assumption }
  intro; apply h10
  { simp [UPDATE_def] } { simp [UPDATE_def] } { simp [UPDATE_def] }
  { intro; simp [UPDATE_def] }
  { simp [vget_upd] }
qed

theorem pack_budget: !pad f R W v z c p m nf vf post base n rank keep j e k q back.
  pack_budget_code pad f p back ==> WADD (p + 24) back = q ==> p + 412 + pad < WORD ==>
  pack_rank rank keep n ==> pack_scan rank n (j + 16) e k ==> 64 <= j ==> base + n < WORD ==>
  v 1 = j ==> v 5 = base + e ==> v 7 = k ==>
  v 8 = MOD (wall 1 (+) (\i. if keep (j + i) then 255 else 0)) 256 ==>
  (!u z c nf vf. j + 16 <= e ==> rank j + 8 <= rank n ==> u 1 = j ==> u 5 = base + e ==>
    (!t. ~(t = 5) ==> ~(t = 7) ==> ~(t = 8) ==> u t = v t) ==> vget u 27 = vget v 27 ==>
    returns f R W (Mach u z c (p + 32) m nf vf) post) ==>
  (!a b u z c nf vf. 80 <= j ==> pack_scan rank n j a b ==> u 1 = j ==> u 5 = base + a ==> u 7 = b ==>
    (!t. ~(t = 5) ==> ~(t = 7) ==> ~(t = 8) ==> u t = v t) ==> vget u 27 = vget v 27 ==>
    returns f R W (Mach u z c q m nf vf) post) ==>
  (!a b u z c nf vf. j < 80 ==> pack_scan rank n j a b ==> u 1 = j ==> u 5 = base + a ==> u 7 = b ==>
    (!t. ~(t = 5) ==> ~(t = 7) ==> ~(t = 8) ==> u t = v t) ==> vget u 27 = vget v 27 ==>
    returns f R W (Mach u z c (p + 412 + pad) m nf vf) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro
  obtain count "?d. d = DIFF (rank (j + 16)) (rank j)"
  { exists "DIFF (rank (j + 16)) (rank j)"; simp }
  have bounds "j + 16 <= n /\ 80 <= e /\ e <= n /\ 1 <= k /\ k <= 8"
  { unfold_at h5 [pack_scan_def]; conjs >> arith }
  cases bounds; use pack_delta "rank" "keep" "n" "j" "d"
  have sum "wall 1 (+) (\i. if keep (j + i) then 255 else 0) = 255 * d"
  { apply pack_mask_sum "rank" "keep" "n" "j" "\i. if keep (j + i) then 255 else 0" "d"
    { assumption } { assumption } { assumption } { intro; simp } }
  apply pack_budget_test "pad" "back" "k" "d"
  { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { rewrite [h11, sum] }
  { intro
    have ready "j + 16 <= e /\ rank j + 8 <= rank n"
    { apply pack_scan_ready "rank" "keep" "n" "j" "e" "k" "d" >> assumption }
    cases ready; apply h12
    { assumption } { assumption } { simp [UPDATE_def] } { simp [UPDATE_def] }
    { intro; simp [UPDATE_def] } { apply vget_upd; arith } }
  { intro
    have scan "pack_scan rank n j (if DIFF k d = 8 then DIFF e 16 else e) (DIFF k d)"
    { apply pack_scan_step "rank" "keep" "n" "j" "e" "k" "d" >> assumption }
    apply pack_budget_trim "pad" "back" "base" "j" "e" "DIFF k d" "q"
    { assumption } { assumption } { assumption } { assumption } { assumption }
    { arith } { arith } { arith } { diffs; arith }
    intro; cases "80 <= j"
    { have high "(80 <= j) = T" { simp }; rewrite [high, select_yes]
      apply h13 "if DIFF k d = 8 then DIFF e 16 else e" "DIFF k d" >> assumption }
    { have low "(80 <= j) = F" { simp }; rewrite [low, select_no]
      apply h14 "if DIFF k d = 8 then DIFF e 16 else e" "DIFF k d" >> { assumption | arith } } }
qed
