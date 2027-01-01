define mask_frame v u = pack_fixed v u /\ (!j. j < 4 ==> vget u j = vget v j);

theorem mask_initial: !v. mask_frame v v
proof intro; unfold [mask_frame_def]; split { apply pack_same } { simp } qed

theorem mask_write: !v u d a. 4 <= d ==> d < 8 ==> mask_frame v u ==> mask_frame v (setv u d a)
proof
  intro; unfold_at h3 [mask_frame_def]; unfold [mask_frame_def]; split
  { apply pack_vec { assumption } { left; assumption } { arith } }
  { intro; have seen "vget (setv u d a) j = vget u j" { apply vget_below; arith }
    rewrite [seen]; apply h4; assumption }
qed

theorem mask_scalar: !v u x. mask_frame v u ==> mask_frame (UPDATE v 8 x) (UPDATE u 8 x)
proof
  intro; unfold_at h1 [mask_frame_def]; unfold [mask_frame_def]; split
  { apply pack_update { assumption } { arith } }
  { intro; simp [vget_upd]; apply h2; assumption }
qed

theorem mask_constant: !v u j a. mask_frame v u ==> 23 <= j ==> vget v j = vall a ==> vget u j = vall a
proof
  intro; unfold_at h1 [mask_frame_def, pack_fixed_def]
  have seen "vget u j = vget v j" { apply h5; assumption }
  rewrite [seen]; assumption
qed

theorem mask_result: !v u s. mask_frame (UPDATE v 8 s) u ==>
  pack_fixed (UPDATE v 8 s) u /\ (!j. j < 4 ==> vget u j = vget v j)
proof
  intro; unfold_at h1 [mask_frame_def]; split { assumption }
  intro; have seen "vget u j = vget (UPDATE v 8 s) j" { apply h2; assumption }
  rewrite [seen]; apply vget_upd; arith
qed

define mask_compare ins cmp =
  !d n m a b q f R W r z c p h nf vf post.
  f p = ins d n m ==> WADD p 4 = q ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (cmp a b))) z c q h nf vf) post ==>
  returns f R W (Mach r z c p h nf vf) post;

theorem mask_ceq: mask_compare (\d n m. Vector (Vceq d n m)) (\a b. lane_equal 0 a b 0)
proof
  unfold [mask_compare_def]; intro
  apply step_ceq "d" "n" "m" "a" "b" "q" >> assumption
qed

theorem mask_hi: mask_compare (\d n m. Vector (Vhi d n m)) (\a b. lane_above 0 a b 0)
proof
  unfold [mask_compare_def]; intro
  apply step_hi "d" "n" "m" "a" "b" "q" >> assumption
qed

theorem mask_hs: mask_compare (\d n m. Wide (Wthree 1 7 0 d n m)) (\a b. lane_least 0 a b 0)
proof
  unfold [mask_compare_def]; intro
  apply step_three "1" "7" "0" "d" "n" "m" "1" "16" "\x y. if y <= x then DIFF (pow2 (8 * 1)) 1 else 0" "a" "b" "lane_least 0 a b 0" "q"
  { assumption } { assumption } { simp [pow2_num] } { arith } { arith }
  { intro; cases "y <= x" >> { cases "x < y" >> { simp [wthree_def, wmask_def, wless_def] | arith } } }
  { assumption } { assumption } { unfold [lane_least_def]; rewrite [pow2_zero] } { assumption }
qed

theorem mask_swap: !ins cmp. mask_compare ins cmp ==>
  mask_compare (\d n m. ins d m n) (\a b. cmp b a)
proof
  intro; unfold_at h1 [mask_compare_def]; unfold [mask_compare_def]; intro
  apply h1 "d" "m" "n" "b" "a" "q" >> assumption
qed

theorem mask_vand: mask_compare (\d n m. Vector (Vand d n m)) (\a b. lane_and 2 a b 0)
proof
  unfold [mask_compare_def]; intro
  apply step_and "2" "4" "4" "d" "n" "m" "a" "b" "q" >> { assumption | simp [pow2_num] | arith }
qed

theorem mask_invert: !b i. i < 16 ==>
  lane_at 0 (lane_sub 0 (lane_spread 0 255 0 0) b 0) i 0 = DIFF 255 (lane_at 0 b i 0)
proof
  intro
  have neg "lane_at 0 (lane_sub 0 (lane_spread 0 255 0 0) b 0) i 0 = MOD (lane_at 0 (lane_spread 0 255 0 0) i 0 + DIFF 256 (lane_at 0 b i 0)) 256"
  { apply at_sub "0" "1" "256" >> { simp [pow2_num] | arith } }
  have ones "lane_at 0 (lane_spread 0 255 0 0) i 0 = 255" { apply block_splat >> arith }
  have bound "lane_at 0 b i 0 < 256" { apply lane_limit; simp [pow2_num] }
  rewrite [neg, ones]; diffs; arith
qed

theorem mask_bic: mask_compare (\d n m. Wide (Wlogic 0 1 d n m))
  (\a b. lane_and 2 a (lane_sub 0 (lane_spread 0 255 0 0) b 0) 0)
proof
  unfold [mask_compare_def]; intro
  have same "setv r d (\i. MOD (wlogic 0 1 (MOD (lanes r d i) 256) (MOD (lanes r n i) 256) (MOD (lanes r m i) 256)) 256) = setv r d (vall (lane_and 2 a (lane_sub 0 (lane_spread 0 255 0 0) b 0) 0))"
  { apply setv_same; intro
    have x "lanes r n i = vbyte a i" { apply vget_byte >> assumption }
    have y "lanes r m i = vbyte b i" { apply vget_byte >> assumption }
    have byte "lane_at 0 (lane_and 2 a (lane_sub 0 (lane_spread 0 255 0 0) b 0) 0) i 0 = BAND (lane_at 0 a i 0) (lane_at 0 (lane_sub 0 (lane_spread 0 255 0 0) b 0) i 0)"
    { apply mark_and "2" "4" "4" >> { simp [pow2_num] | arith } }
    have flip "lane_at 0 (lane_sub 0 (lane_spread 0 255 0 0) b 0) i 0 = DIFF 255 (lane_at 0 b i 0)"
    { apply mask_invert; assumption }
    unfold_at byte [flip, look_byte]
    have raw "!v. MOD (vbyte v i) 256 = vbyte v i" { intro; unfold [vbyte_def]; arith }
    have fit "!v. MOD (BAND (vbyte a i) v) 256 = BAND (vbyte a i) v"
    { intro; note limit vbyte_small "a" "i"; note bounded band_facts "vbyte a i" "v"; arith }
    have yes "(i < 16) = T" { simp }
    have op "!w u v. wlogic 0 1 w u v = BAND u (DIFF 255 v)" { intro; simp [wlogic_def] }
    unfold [vall_def]; rewrite [yes, select_yes, h7, x, y, op, raw, fit] }
  apply enter "Wide (Wlogic 0 1 d n m)" { assumption }
  rewrite [go_def, wgo_def, wset_def, h2, same]; assumption
qed

theorem mask_sub_low: !d n m a b q f R W r z c p h nf vf post.
  f p = Wide (Wlow 0 1 16 0 d n m) ==> WADD p 4 = q ==> vget r n = vall a ==> vget r m = vall b ==>
  returns f R W (Mach (setv r d (vall (lane_join 3 (lane_at 3 (lane_sub 0 a b 0) 0 0) 0 0))) z c q h nf vf) post ==>
  returns f R W (Mach r z c p h nf vf) post
proof
  intro
  apply step_low "Wide (Wlow 0 1 16 0 d n m)" "Wthree 1 16 0 d n m" "d" "lane_sub 0 a b 0" "q"
  { assumption } { assumption } { apply below_0 }
  { intro
    apply step_three "1" "16" "0" "d" "n" "m" "1" "16" "\x y. x + DIFF (pow2 (8 * 1)) y" "a" "b" "lane_sub 0 a b 0" "q"
    { assumption } { assumption } { simp [pow2_num] } { arith } { arith }
    { intro; simp [wthree_def, wmask_def, wless_def] }
    { assumption } { assumption } { unfold [lane_sub_def]; rewrite [pow2_zero] } { assumption } }
  assumption
qed

theorem mask_count: !v m f p R W u z c h nf vf post.
  p + 60 < WORD ==>
  f (p + 44) = Wide (Wcnt 5 4) ==>
  f (p + 48) = Wide (Waddp 0 6 5 5) ==>
  f (p + 52) = Wide (Wlow 0 1 16 0 6 28 6) ==>
  f (p + 56) = Vector (Vfmovx 8 6) ==>
  mask_frame v u ==> vget u 4 = vall m ==> vget u 28 = vall (lane_spread 0 8 0 0) ==>
  (!out. mask_frame (UPDATE v 8 (selector_counts m)) out ==>
    vget out 4 = vall m ==> vget out 5 = vall (lane_cnt 0 m 0 0) ==>
    returns f R W (Mach out z c (p + 60) h nf vf) post) ==>
  returns f R W (Mach u z c (p + 44) h nf vf) post
proof
  intro
  apply step_cnt "5" "4" "m" "p + 48" { assumption } { apply wadd_small >> arith } { assumption }
  apply step_pairs "0" "6" "5" "5" "1" "16" "8" "lane_cnt 0 m 0 0" "lane_cnt 0 m 0 0" "p + 52"
  { assumption } { apply wadd_small >> arith } { simp [pow2_num] } { arith } { arith } { simp } { arith }
  { apply vget_own } { apply vget_own }
  apply mask_sub_low "6" "28" "6" "lane_spread 0 8 0 0" "lane_pairs 0 (lane_cnt 0 m 0 0) (lane_cnt 0 m 0 0) 0" "p + 56"
  { assumption } { apply wadd_small >> arith } { simp [vget_above] } { apply vget_own }
  apply step_out "8" "6" "lane_join 3 (selector_counts m) 0 0" "p + 60"
  { assumption } { apply wadd_small >> arith } { unfold [selector_counts_def]; apply vget_own }
  have low "lane_at 3 (lane_join 3 (selector_counts m) 0 0) 0 0 = selector_counts m"
  { apply at_join_low; unfold [selector_counts_def]; apply lane_limit; simp [pow2_num, WORD_def] }
  rewrite [low]
  apply h9
  { apply mask_scalar; repeat { apply mask_write { arith } { arith } }; assumption }
  { simp [vget_upd, vget_below] }
  { simp [vget_upd, vget_below, vget_own] }
qed

define mask_four u a b c d =
  vget u 4 = vall a /\ vget u 5 = vall b /\ vget u 6 = vall c /\ vget u 7 = vall d;

theorem mask_pairs: !v a b c d f p R W u z cf h nf vf post.
  p + 60 < WORD ==>
  f (p + 32) = Wide (Waddp 0 4 4 5) ==>
  f (p + 36) = Wide (Waddp 0 6 6 7) ==>
  f (p + 40) = Wide (Waddp 0 4 4 6) ==>
  mask_frame v u ==> mask_four u a b c d ==>
  (!r. mask_frame v r ==>
    vget r 4 = vall (lane_pairs 0 (lane_pairs 0 a b 0) (lane_pairs 0 c d 0) 0) ==>
    returns f R W (Mach r z cf (p + 44) h nf vf) post) ==>
  returns f R W (Mach u z cf (p + 32) h nf vf) post
proof
  intro; unfold_at h6 [mask_four_def]
  apply step_pairs "0" "4" "4" "5" "1" "16" "8" "a" "b" "p + 36"
  { assumption } { apply wadd_small >> arith } { simp [pow2_num] } { arith } { arith } { simp } { arith }
  { assumption } { assumption }
  apply step_pairs "0" "6" "6" "7" "1" "16" "8" "c" "d" "p + 40"
  { assumption } { apply wadd_small >> arith } { simp [pow2_num] } { arith } { arith } { simp } { arith }
  { simp [vget_above] } { simp [vget_above] }
  apply step_pairs "0" "4" "4" "6" "1" "16" "8" "lane_pairs 0 a b 0" "lane_pairs 0 c d 0" "p + 44"
  { assumption } { apply wadd_small >> arith } { simp [pow2_num] } { arith } { arith } { simp } { arith }
  { simp [vget_below, vget_own] } { apply vget_own }
  apply h7 { repeat { apply mask_write { arith } { arith } }; assumption } { apply vget_own }
qed

theorem mask_weight: !ins (flip:num -> num) v a b c d w f p R W u z cf h nf vf post.
  mask_compare ins (\x y. lane_and 2 x (flip y) 0) ==> p + 60 < WORD ==>
  f (p + 16) = ins 4 31 4 ==>
  f (p + 20) = ins 5 31 5 ==>
  f (p + 24) = ins 6 31 6 ==>
  f (p + 28) = ins 7 31 7 ==>
  mask_frame v u ==> mask_four u a b c d ==> vget u 31 = vall w ==>
  (!r. mask_frame v r ==>
    mask_four r (lane_and 2 w (flip a) 0) (lane_and 2 w (flip b) 0) (lane_and 2 w (flip c) 0) (lane_and 2 w (flip d) 0) ==>
    returns f R W (Mach r z cf (p + 32) h nf vf) post) ==>
  returns f R W (Mach u z cf (p + 16) h nf vf) post
proof
  intro; unfold_at h1 [mask_compare_def]; unfold_at h8 [mask_four_def]
  apply h1 "4" "31" "4" "w" "a" "p + 20"
  { assumption } { apply wadd_small >> arith } { assumption } { assumption }
  apply h1 "5" "31" "5" "w" "b" "p + 24"
  { assumption } { apply wadd_small >> arith } { simp [vget_above] } { simp [vget_above] }
  apply h1 "6" "31" "6" "w" "c" "p + 28"
  { assumption } { apply wadd_small >> arith } { simp [vget_above] } { simp [vget_above] }
  apply h1 "7" "31" "7" "w" "d" "p + 32"
  { assumption } { apply wadd_small >> arith } { simp [vget_above] } { simp [vget_above] }
  apply h10 { repeat { apply mask_write { arith } { arith } }; assumption }
  unfold [mask_four_def]; simp [vget_below, vget_own]
qed

theorem mask_tests: !ins cmp a b c d k f p R W v z cf h nf vf post.
  mask_compare ins cmp ==> p + 60 < WORD ==>
  f p = ins 4 0 27 ==> f (p + 4) = ins 5 1 27 ==>
  f (p + 8) = ins 6 2 27 ==> f (p + 12) = ins 7 3 27 ==>
  vget v 0 = vall a ==> vget v 1 = vall b ==> vget v 2 = vall c ==> vget v 3 = vall d ==>
  vget v 27 = vall k ==>
  (!r. mask_frame v r ==> mask_four r (cmp a k) (cmp b k) (cmp c k) (cmp d k) ==>
    returns f R W (Mach r z cf (p + 16) h nf vf) post) ==>
  returns f R W (Mach v z cf p h nf vf) post
proof
  intro; unfold_at h1 [mask_compare_def]
  apply h1 "4" "0" "27" "a" "k" "p + 4"
  { assumption } { apply wadd_small >> arith } { assumption } { assumption }
  apply h1 "5" "1" "27" "b" "k" "p + 8"
  { assumption } { apply wadd_small >> arith } { simp [vget_below] } { simp [vget_above] }
  apply h1 "6" "2" "27" "c" "k" "p + 12"
  { assumption } { apply wadd_small >> arith } { simp [vget_below] } { simp [vget_above] }
  apply h1 "7" "3" "27" "d" "k" "p + 16"
  { assumption } { apply wadd_small >> arith } { simp [vget_below] } { simp [vget_above] }
  apply h12 { repeat { apply mask_write { arith } { arith } }; apply mask_initial }
  unfold [mask_four_def]; simp [vget_below, vget_own]
qed

define mask_layout f p ins op =
  f p = ins 4 0 27 /\ f (p + 4) = ins 5 1 27 /\
  f (p + 8) = ins 6 2 27 /\ f (p + 12) = ins 7 3 27 /\
  f (p + 16) = op 4 31 4 /\ f (p + 20) = op 5 31 5 /\
  f (p + 24) = op 6 31 6 /\ f (p + 28) = op 7 31 7 /\
  f (p + 32) = Wide (Waddp 0 4 4 5) /\ f (p + 36) = Wide (Waddp 0 6 6 7) /\
  f (p + 40) = Wide (Waddp 0 4 4 6) /\ f (p + 44) = Wide (Wcnt 5 4) /\
  f (p + 48) = Wide (Waddp 0 6 5 5) /\ f (p + 52) = Wide (Wlow 0 1 16 0 6 28 6) /\
  f (p + 56) = Vector (Vfmovx 8 6);

define pack_masks_code f p ins = mask_layout f p ins (\d n m. Vector (Vand d n m));

define pack_masks_equal_code f p = mask_layout f p
  (\d n m. Vector (Vceq d n m)) (\d n m. Wide (Wlogic 0 1 d n m));

define packed_drops a b c d = lane_pairs 0
  (lane_pairs 0 (lane_and 2 (lane_spread 2 134480385 0 0) a 0) (lane_and 2 (lane_spread 2 134480385 0 0) b 0) 0)
  (lane_pairs 0 (lane_and 2 (lane_spread 2 134480385 0 0) c 0) (lane_and 2 (lane_spread 2 134480385 0 0) d 0) 0) 0;

theorem mask_execute: !ins cmp op (flip:num -> num) a b c d k m f p R W v z cf h nf vf post.
  mask_compare ins cmp ==> mask_compare op (\x y. lane_and 2 x (flip y) 0) ==>
  mask_layout f p ins op ==> p + 60 < WORD ==> pack_tables v ==>
  vget v 0 = vall a ==> vget v 1 = vall b ==> vget v 2 = vall c ==> vget v 3 = vall d ==>
  vget v 27 = vall k ==> m = packed_drops (flip (cmp a k)) (flip (cmp b k)) (flip (cmp c k)) (flip (cmp d k)) ==>
  (!u. pack_fixed (UPDATE v 8 (selector_counts m)) u ==> (!j. j < 4 ==> vget u j = vget v j) ==>
    vget u 4 = vall m ==> vget u 5 = vall (lane_cnt 0 m 0 0) ==>
    returns f R W (Mach u z cf (p + 60) h nf vf) post) ==>
  returns f R W (Mach v z cf p h nf vf) post
proof
  intro; unfold_at h3 [mask_layout_def]; unfold_at h5 [pack_tables_def]
  apply mask_tests "ins" "cmp" "a" "b" "c" "d" "k"
  repeat { assumption }; intro
  apply mask_weight "op" "flip" "v" "cmp a k" "cmp b k" "cmp c k" "cmp d k" "lane_spread 2 134480385 0 0"
  repeat { { assumption | { apply mask_constant "v" { assumption } { arith } { assumption } } } }; intro
  apply mask_pairs "v" "lane_and 2 (lane_spread 2 134480385 0 0) (flip (cmp a k)) 0" "lane_and 2 (lane_spread 2 134480385 0 0) (flip (cmp b k)) 0" "lane_and 2 (lane_spread 2 134480385 0 0) (flip (cmp c k)) 0" "lane_and 2 (lane_spread 2 134480385 0 0) (flip (cmp d k)) 0"
  repeat { assumption }
  intro
  apply mask_count "v" "m"
  repeat { { assumption | { rewrite [h11, packed_drops_def]; assumption } |
    { apply mask_constant "v" { assumption } { arith } { assumption } } } }; intro
  use mask_result "v" "out" "selector_counts m"
  apply h12 >> assumption
qed

theorem pack_masks_run: !ins cmp a b c d k m f p R W v z cf h nf vf post.
  mask_compare ins cmp ==> pack_masks_code f p ins ==> p + 60 < WORD ==> pack_tables v ==>
  vget v 0 = vall a ==> vget v 1 = vall b ==> vget v 2 = vall c ==> vget v 3 = vall d ==>
  vget v 27 = vall k ==> m = packed_drops (cmp a k) (cmp b k) (cmp c k) (cmp d k) ==>
  (!u. pack_fixed (UPDATE v 8 (selector_counts m)) u ==> (!j. j < 4 ==> vget u j = vget v j) ==>
    vget u 4 = vall m ==> vget u 5 = vall (lane_cnt 0 m 0 0) ==>
    returns f R W (Mach u z cf (p + 60) h nf vf) post) ==>
  returns f R W (Mach v z cf p h nf vf) post
proof
  intro; unfold_at h2 [pack_masks_code_def]
  apply mask_execute "ins" "cmp" "\d n m. Vector (Vand d n m)" "\x. x" "a" "b" "c" "d" "k" "m"
  >> { assumption | apply mask_vand }
qed

theorem mask_collect: !ins cmp op (flip:num -> num) a b c d k keep f p R W v z cf h nf vf post.
  mask_compare ins cmp ==> mask_compare op (\x y. lane_and 2 x (flip y) 0) ==>
  mask_layout f p ins op ==> p + 60 < WORD ==> pack_tables v ==>
  vget v 0 = vall a ==> vget v 1 = vall b ==> vget v 2 = vall c ==> vget v 3 = vall d ==>
  vget v 27 = vall k ==>
  drop_flags keep 0 (flip (cmp a k)) ==> drop_flags keep 16 (flip (cmp b k)) ==>
  drop_flags keep 32 (flip (cmp c k)) ==> drop_flags keep 48 (flip (cmp d k)) ==>
  (!m u. drop_masks keep m ==> pack_fixed (UPDATE v 8 (selector_counts m)) u ==>
    (!j. j < 4 ==> vget u j = vget v j) ==> vget u 4 = vall m ==> vget u 5 = vall (lane_cnt 0 m 0 0) ==>
    returns f R W (Mach u z cf (p + 60) h nf vf) post) ==>
  returns f R W (Mach v z cf p h nf vf) post
proof
  intro
  apply mask_execute "ins" "cmp" "op" "flip" "a" "b" "c" "d" "k" "packed_drops (flip (cmp a k)) (flip (cmp b k)) (flip (cmp c k)) (flip (cmp d k))"
  repeat { { assumption | rewrite [] } }; intro
  apply h15 "packed_drops (flip (cmp a k)) (flip (cmp b k)) (flip (cmp c k)) (flip (cmp d k))"
  >> { assumption | { unfold [packed_drops_def]; apply drop_packed >> assumption } }
qed

theorem pack_masks_from: !ins cmp a b c d k keep f p R W v z cf h nf vf post.
  mask_compare ins cmp ==> pack_masks_code f p ins ==> p + 60 < WORD ==> pack_tables v ==>
  vget v 0 = vall a ==> vget v 1 = vall b ==> vget v 2 = vall c ==> vget v 3 = vall d ==>
  vget v 27 = vall k ==>
  drop_flags keep 0 (cmp a k) ==> drop_flags keep 16 (cmp b k) ==>
  drop_flags keep 32 (cmp c k) ==> drop_flags keep 48 (cmp d k) ==>
  (!m u. drop_masks keep m ==> pack_fixed (UPDATE v 8 (selector_counts m)) u ==>
    (!j. j < 4 ==> vget u j = vget v j) ==> vget u 4 = vall m ==> vget u 5 = vall (lane_cnt 0 m 0 0) ==>
    returns f R W (Mach u z cf (p + 60) h nf vf) post) ==>
  returns f R W (Mach v z cf p h nf vf) post
proof
  intro; unfold_at h2 [pack_masks_code_def]
  apply mask_collect "ins" "cmp" "\d n m. Vector (Vand d n m)" "\x. x" "a" "b" "c" "d" "k" "keep"
  >> { assumption | apply mask_vand }
qed

theorem pack_masks: !a b c d k keep f p R W v z cf h nf vf post.
  pack_masks_code f p (\d n m. Vector (Vceq d n m)) ==> p + 60 < WORD ==> pack_tables v ==>
  vget v 0 = vall a ==> vget v 1 = vall b ==> vget v 2 = vall c ==> vget v 3 = vall d ==>
  vget v 27 = vall (lane_spread 0 k 0 0) ==> k < 256 ==>
  (!i. i < 16 ==> keep i = ~(lane_at 0 a i 0 = k)) ==>
  (!i. i < 16 ==> keep (16 + i) = ~(lane_at 0 b i 0 = k)) ==>
  (!i. i < 16 ==> keep (32 + i) = ~(lane_at 0 c i 0 = k)) ==>
  (!i. i < 16 ==> keep (48 + i) = ~(lane_at 0 d i 0 = k)) ==>
  (!m u. drop_masks keep m ==> pack_fixed (UPDATE v 8 (selector_counts m)) u ==>
    (!j. j < 4 ==> vget u j = vget v j) ==> vget u 4 = vall m ==> vget u 5 = vall (lane_cnt 0 m 0 0) ==>
    returns f R W (Mach u z cf (p + 60) h nf vf) post) ==>
  returns f R W (Mach v z cf p h nf vf) post
proof
  intro
  have row "!o x. (!i. i < 16 ==> keep (o + i) = ~(lane_at 0 x i 0 = k)) ==> drop_flags keep o (lane_equal 0 x (lane_spread 0 k 0 0) 0)"
  { intro; apply drop_different; intro
    have key "lane_at 0 (lane_spread 0 k 0 0) i 0 = k" { apply block_splat >> assumption }
    rewrite [key]; apply h15; assumption }
  apply pack_masks_from "\d n m. Vector (Vceq d n m)" "\a b. lane_equal 0 a b 0" "a" "b" "c" "d" "lane_spread 0 k 0 0" "keep"
  >> { assumption | apply mask_ceq | { apply row; simp [arith_add_0l] } }
qed

theorem pack_masks_equal: !a b c d k keep f p R W v z cf h nf vf post.
  pack_masks_equal_code f p ==> p + 60 < WORD ==> pack_tables v ==>
  vget v 0 = vall a ==> vget v 1 = vall b ==> vget v 2 = vall c ==> vget v 3 = vall d ==>
  vget v 27 = vall (lane_spread 0 k 0 0) ==> k < 256 ==>
  (!i. i < 16 ==> keep i = (lane_at 0 a i 0 = k)) ==>
  (!i. i < 16 ==> keep (16 + i) = (lane_at 0 b i 0 = k)) ==>
  (!i. i < 16 ==> keep (32 + i) = (lane_at 0 c i 0 = k)) ==>
  (!i. i < 16 ==> keep (48 + i) = (lane_at 0 d i 0 = k)) ==>
  (!m u. drop_masks keep m ==> pack_fixed (UPDATE v 8 (selector_counts m)) u ==>
    (!j. j < 4 ==> vget u j = vget v j) ==> vget u 4 = vall m ==> vget u 5 = vall (lane_cnt 0 m 0 0) ==>
    returns f R W (Mach u z cf (p + 60) h nf vf) post) ==>
  returns f R W (Mach v z cf p h nf vf) post
proof
  intro; unfold_at h1 [pack_masks_equal_code_def]
  have row "!o x. (!i. i < 16 ==> keep (o + i) = (lane_at 0 x i 0 = k)) ==> drop_flags keep o (lane_sub 0 (lane_spread 0 255 0 0) (lane_equal 0 x (lane_spread 0 k 0 0) 0) 0)"
  { intro; apply drop_equal; intro
    have key "lane_at 0 (lane_spread 0 k 0 0) i 0 = k" { apply block_splat >> assumption }
    rewrite [key]; apply h15; assumption }
  apply mask_collect "\d n m. Vector (Vceq d n m)" "\a b. lane_equal 0 a b 0" "\d n m. Wide (Wlogic 0 1 d n m)" "\x. lane_sub 0 (lane_spread 0 255 0 0) x 0" "a" "b" "c" "d" "lane_spread 0 k 0 0" "keep"
  >> { assumption | apply mask_ceq | apply mask_bic | { apply row; simp [arith_add_0l] } }
qed
