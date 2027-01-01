define pack_scan (f:num -> num) n i e k =
  i <= e /\ e <= n /\ f e = f n /\ 1 <= k /\ k <= 8 /\
  f i + 8 = f n + k /\ (k = 8 ==> i = e);

theorem pack_scan_init: !f n. pack_scan f n n n 8
proof intro; unfold [pack_scan_def]; conjs >> { arith | intro; arith } qed

theorem pack_delta: !f keep n j c.
  pack_rank f keep n ==> j + 16 <= n ==> c = DIFF (f (j + 16)) (f j) ==>
  f j + c = f (j + 16) /\ c <= 16
proof
  intro
  have span "f j <= f (j + 16) /\ f (j + 16) + j <= f j + (j + 16)"
  { apply pack_bounds "j + 16" "f" "keep" "n" "j" { assumption } { arith } { assumption } }
  cases span; have count "f (j + 16) = f j + DIFF (f (j + 16)) (f j)" { apply diff_spec; assumption }
  split >> arith
qed

theorem pack_scan_step: !f keep n j e k c.
  pack_rank f keep n ==> pack_scan f n (j + 16) e k ==>
  c = DIFF (f (j + 16)) (f j) ==> c < k ==>
  pack_scan f n j (if DIFF k c = 8 then DIFF e 16 else e) (DIFF k c)
proof
  intro; unfold_at h2 [pack_scan_def]
  have inside "j + 16 <= n" { arith }
  use pack_delta "f" "keep" "n" "j" "c"
  have next "k = c + DIFF k c" { apply diff_spec; arith }
  cases "DIFF k c = 8"
  { have end "j + 16 = e" { apply h10; arith }
    have trim "DIFF e 16 = j" { apply arith_diff; arith }
    have stop "(if DIFF k c = 8 then DIFF e 16 else e) = DIFF e 16" { apply arith_cond_t; assumption }
    rewrite [stop]; rewrite [trim]; unfold [pack_scan_def]; conjs >> { arith | intro; arith } }
  { have stop "(if DIFF k c = 8 then DIFF e 16 else e) = e" { apply arith_cond_f; assumption }
    rewrite [stop]; unfold [pack_scan_def]; conjs >> { assumption | arith | intro; arith } }
qed

theorem pack_scan_ready: !f keep n j e k c.
  pack_rank f keep n ==> pack_scan f n (j + 16) e k ==>
  c = DIFF (f (j + 16)) (f j) ==> k <= c ==>
  j + 16 <= e /\ f j + 8 <= f n
proof
  intro; unfold_at h2 [pack_scan_def]
  have inside "j + 16 <= n" { arith }
  use pack_delta "f" "keep" "n" "j" "c"; split >> arith
qed

theorem pack_suffix: !edit h p n keep f m e k.
  pack_rank f keep n ==> pack_state edit h p n keep f m e k ==> e <= n ==> f e = f n ==>
  pack_state edit h p n keep f m n k
proof
  intro; unfold_at h2 [pack_state_def]; unfold [pack_state_def]
  conjs { arith } { arith }
  { intro
    have before "j < e"
    { cases "j < e" { assumption }
      have strict "f j < f n" { apply pack_strict "f" "keep" "n" >> { assumption | arith } }
      have span "f e <= f j /\ f j + e <= f e + j"
      { apply pack_bounds "j" "f" "keep" "n" "e" >> { assumption | arith } }
      cases span; arith }
    apply h5 >> assumption }
  { intro; apply h6 { assumption } { right; cases h8 >> arith } }
qed

theorem pack_wall_group: !(q:num -> num) (g:num -> num) b.
  (!i. i < 16 ==> q i + g i = q (i + 1)) ==> b + 4 <= 16 ==>
  q b + wfour (+) (\i. g (b + i)) = q (b + 4)
proof
  intro
  have a "q b + g b = q (b + 1)" { apply h1; arith }
  have x "q (b + 1) + g (b + 1) = q (b + 1 + 1)" { apply h1; arith }
  have y "q (b + 2) + g (b + 2) = q (b + 2 + 1)" { apply h1; arith }
  have z "q (b + 3) + g (b + 3) = q (b + 3 + 1)" { apply h1; arith }
  simp_at x [add_assoc]; simp_at y [add_assoc]; simp_at z [add_assoc]
  simp [wfour_def]; arith
qed

theorem pack_wall_sum: !(q:num -> num) (g:num -> num).
  (!i. i < 16 ==> q i + g i = q (i + 1)) ==>
  q 0 + wall 1 (+) g = q 16
proof
  intro
  have a "q 0 + wfour (+) (\i. g (0 + i)) = q (0 + 4)"
  { apply pack_wall_group "q" "g" "0" { assumption } { arith } }
  have b "q 4 + wfour (+) (\i. g (4 + i)) = q (4 + 4)"
  { apply pack_wall_group "q" "g" "4" { assumption } { arith } }
  have c "q 8 + wfour (+) (\i. g (8 + i)) = q (8 + 4)"
  { apply pack_wall_group "q" "g" "8" { assumption } { arith } }
  have d "q 12 + wfour (+) (\i. g (12 + i)) = q (12 + 4)"
  { apply pack_wall_group "q" "g" "12" { assumption } { arith } }
  simp_at a [wfour_def]; simp_at b [wfour_def]; simp_at c [wfour_def]; simp_at d [wfour_def]
  simp [wall_def, wfour_def]; arith
qed

theorem pack_mask_sum: !f keep n j (g:num -> num) c.
  pack_rank f keep n ==> j + 16 <= n ==> c = DIFF (f (j + 16)) (f j) ==>
  (!i. i < 16 ==> g i = (if keep (j + i) then 255 else 0)) ==>
  wall 1 (+) g = 255 * c
proof
  intro
  have each "!i. i < 16 ==> 255 * f (j + i) + g i = 255 * f (j + (i + 1))"
  { intro
    have step "f (j + i + 1) = f (j + i) + (if keep (j + i) then 1 else 0)"
    { apply pack_next "f" "keep" "n" { assumption } { arith } }
    have at "g i = (if keep (j + i) then 255 else 0)" { apply h4; assumption }
    simp_at step [add_assoc]
    cases "keep (j + i)" >> { simp [at, h6, h7]; arith } }
  have all "255 * f (j + 0) + wall 1 (+) g = 255 * f (j + 16)"
  { apply pack_wall_sum "\i. 255 * f (j + i)" "g"; assumption }
  simp_at all []
  use pack_delta "f" "keep" "n" "j" "c"
  arith
qed

theorem pack_addv: !f keep n j (g:num -> num) c.
  pack_rank f keep n ==> j + 16 <= n ==> c = DIFF (f (j + 16)) (f j) ==>
  (!i. i < 16 ==> g i = (if keep (j + i) then 255 else 0)) ==>
  MOD (wall (wbyte 0) (+) (wlane (wbyte 0) g)) (pow2 (8 * wbyte 0)) = MOD (255 * c) 256
proof
  intro
  have one "!h a. load 1 h a = h a"
  { intro
    have more "!n. load (SUC n) h a = h a + 256 * load n h (a + 1)" { intro; rewrite [load_def] }
    note first more "0"; simp_at first [load_def]; arith }
  have lanes "!i. i < 16 ==> wlane 1 g i = (if keep (j + i) then 255 else 0)"
  { intro
    have at "g i = (if keep (j + i) then 255 else 0)" { apply h4; assumption }
    have index "1 * i = i" { arith }
    cases "keep (j + i)" >> { simp [wlane_def, one, index, at, h6] } }
  have sum "wall 1 (+) (wlane 1 g) = 255 * c"
  { apply pack_mask_sum "f" "keep" "n" "j" "wlane 1 g" "c" >> assumption }
  simp [wbyte_def, sum, pow2_8]
qed

theorem pack_fmovw: !r d v. v < 256 ==> wlane 4 (lanes (setv r d (dput v)) d) 0 = v
proof
  intro
  have four "!h. load 4 h 0 = h 0 + 256 * (h 1 + 256 * (h 2 + 256 * h 3))"
  { intro
    have more "!n a. load (SUC n) h a = h a + 256 * load n h (a + 1)" { intro; rewrite [load_def] }
    note x more "3" "0"; note y more "2" "1"; note z more "1" "2"; note w more "0" "3"
    simp_at x []; simp_at y []; simp_at z []; simp_at w [load_def]; arith }
  have a "lanes (setv r d (dput v)) d 0 = dput v 0" { apply setv_lane; arith }
  have b "lanes (setv r d (dput v)) d 1 = dput v 1" { apply setv_lane; arith }
  have c "lanes (setv r d (dput v)) d 2 = dput v 2" { apply setv_lane; arith }
  have e "lanes (setv r d (dput v)) d 3 = dput v 3" { apply setv_lane; arith }
  simp [wlane_def, four, a, b, c, e, dput_def, pow2_num]; rewrite [bytes4]; arith
qed

theorem pack_sxtb: !c. c <= 16 ==>
  MOD (aext 4 (MOD (255 * c) 256) * pow2 0) (alim 0) =
  (if c = 0 then 0 else DIFF 4294967296 c)
proof
  intro; cases "c = 0" { simp [h2, aext_def, asx_def, WORD_def, alim_def, pow2_num] }
  have mask "MOD (255 * c) 256 = DIFF 256 c"
  { apply arith_mod "255 * c" "256" "DIFF c 1" "DIFF 256 c" >> { diffs; arith } }
  have once "MOD (DIFF 256 c) 256 = DIFF 256 c" { diffs; arith }
  have neg "~(DIFF 256 c < 128)" { diffs; arith }
  simp [h2, mask, aext_def, once, asx_def, neg, WORD_def, alim_def, pow2_num]
  diffs; arith
qed

theorem pack_adds: !k c y t.
  1 <= k ==> k <= 8 ==> c <= 16 ==>
  y = (if c = 0 then 0 else DIFF 4294967296 c) ==> t = asum 0 0 k y F ==>
  ~aov 0 0 k y F /\ (aneg 0 (MOD t (alim 0)) <=> k < c) /\
  (MOD t (alim 0) = 0 <=> k = c) /\ (c < k ==> MOD t (alim 0) = DIFF k c)
proof
  intro
  have low "MOD k 4294967296 = k" { arith }
  cases "c = 0"
  { simp_at h4 [h6]; simp [h5, h4, h6, aov_def, aneg_def, alim_def, asum_def, low]
    conjs >> { diffs; arith | intro; diffs; arith } }
  simp_at h4 [h6]
  have high "MOD (DIFF 4294967296 c) 4294967296 = DIFF 4294967296 c" { diffs; arith }
  have pos "~(2147483648 <= k)" { arith }
  have neg "2147483648 <= DIFF 4294967296 c" { diffs; arith }
  simp [h5, aov_def, aneg_def, alim_def, asum_def, low, high, pos, neg]
  cases "k < c"
  { have small "MOD (k + DIFF 4294967296 c) 4294967296 = k + DIFF 4294967296 c" { diffs; arith }
    have nz "~(k + DIFF 4294967296 c = 0)" { arith }
    have ne "~(k = c)" { arith }
    simp [h7, small, nz, ne]; conjs >> { diffs; arith | intro; diffs; arith } }
  { have large "MOD (k + DIFF 4294967296 c) 4294967296 = DIFF k c"
    { apply arith_mod "k + DIFF 4294967296 c" "4294967296" "1" "DIFF k c" >> { diffs; arith } }
    have eq "(DIFF k c = 0 <=> k = c)" { split >> { intro; diffs; arith } }
    simp [h7, large, eq]; conjs >> { diffs; arith | intro; diffs; arith } }
qed

theorem pack_scan_branch: !k c y t.
  1 <= k ==> k <= 8 ==> c <= 16 ==>
  y = MOD (aext 4 (MOD (255 * c) 256) * pow2 0) (alim 0) ==> t = asum 0 0 k y F ==>
  (aholds 13 (MOD t (alim 0) = 0) (alim 0 <= t) (aneg 0 (MOD t (alim 0))) (aov 0 0 k y F) <=> k <= c) /\
  (c < k ==> MOD t (alim 0) = DIFF k c)
proof
  intro
  have ext "MOD (aext 4 (MOD (255 * c) 256) * pow2 0) (alim 0) = (if c = 0 then 0 else DIFF 4294967296 c)"
  { apply pack_sxtb; assumption }
  unfold_at h4 [ext]
  use pack_adds "k" "c" "y" "t"
  split
  { rewrite [h6, h7, h8]; cases "k = c"
    { simp [aholds_def]; arith }
    { simp [aholds_def]; split >> { intro; arith } } }
  { assumption }
qed

theorem pack_scan_result: !f keep n j e k (g:num -> num) r d c v x y t le.
  pack_rank f keep n ==> pack_scan f n (j + 16) e k ==>
  (!i. i < 16 ==> g i = (if keep (j + i) then 255 else 0)) ==>
  c = DIFF (f (j + 16)) (f j) ==>
  v = MOD (wall (wbyte 0) (\x y. x + y) (wlane (wbyte 0) g)) (pow2 (8 * wbyte 0)) ==>
  x = wlane 4 (lanes (setv r d (dput v)) d) 0 ==>
  y = MOD (aext 4 x * pow2 0) (alim 0) ==> t = asum 0 0 k y F ==>
  (le <=> aholds 13 (MOD t (alim 0) = 0) (alim 0 <= t) (aneg 0 (MOD t (alim 0))) (aov 0 0 k y F)) ==>
  (le <=> k <= c) /\ (le ==> j + 16 <= e /\ f j + 8 <= f n) /\
  (~le ==> pack_scan f n j (if MOD t (alim 0) = 8 then DIFF e 16 else e) (MOD t (alim 0)))
proof
  intro
  have range "j + 16 <= n /\ 1 <= k /\ k <= 8" { unfold_at h2 [pack_scan_def]; conjs >> arith }
  cases range
  use pack_delta "f" "keep" "n" "j" "c"
  have mask "v = MOD (255 * c) 256" { rewrite [h5]; apply pack_addv "f" "keep" "n" "j" >> assumption }
  have copied "x = v" { rewrite [h6]; apply pack_fmovw; rewrite [mask]; arith }
  have branch "(le <=> k <= c) /\ (c < k ==> MOD t (alim 0) = DIFF k c)"
  { rewrite [h9]; apply pack_scan_branch "k" "c" "y" "t"
    { assumption } { assumption } { assumption }
    { rewrite [h7]; rewrite [copied]; rewrite [mask] } { assumption } }
  split_role branch test; conjs { assumption }
  { take hit; unfold_at hit [test_0]; apply pack_scan_ready "f" "keep" "n" "j" "e" "k" "c" >> assumption }
  { take miss
    have less "c < k" { unfold_at miss [test_0]; arith }
    have next "MOD t (alim 0) = DIFF k c" { apply test_1; assumption }
    rewrite [next]; apply pack_scan_step "f" "keep" "n" "j" "e" "k" "c" >> assumption }
qed
