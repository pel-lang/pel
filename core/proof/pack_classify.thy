define pack_detector ins cmp test =
  mask_compare ins cmp /\
  (!a x keep b. (!j. j < 16 ==> keep (b + j) = (test (lane_at 0 a j 0) (lane_at 0 x j 0))) ==>
    drop_flags keep b (cmp a x));

theorem pack_detect_ne:
  pack_detector (\d n m. Vector (Vceq d n m)) (\a x. lane_equal 0 a x 0) (\y k. ~(y = k))
proof unfold [pack_detector_def]; split { apply mask_ceq } { intro; apply drop_different; assumption } qed

theorem pack_detect_lo:
  pack_detector (\d n m. Wide (Wthree 1 7 0 d n m)) (\a x. lane_least 0 a x 0) (<)
proof unfold [pack_detector_def]; split { apply mask_hs } { intro; apply drop_less; assumption } qed

theorem pack_detect_ls:
  pack_detector (\d n m. Vector (Vhi d n m)) (\a x. lane_above 0 a x 0) (<=)
proof unfold [pack_detector_def]; split { apply mask_hi } { intro; apply drop_at_most; assumption } qed

theorem pack_detect_hi:
  pack_detector (\d n m. Wide (Wthree 1 7 0 d m n)) (\a x. lane_least 0 x a 0) (\y k. k < y)
proof
  unfold [pack_detector_def]; split
  { apply mask_swap "\d n m. Wide (Wthree 1 7 0 d n m)" "\a x. lane_least 0 a x 0"; apply mask_hs }
  { intro; apply drop_less; assumption }
qed

theorem pack_detect_hs:
  pack_detector (\d n m. Vector (Vhi d m n)) (\a x. lane_above 0 x a 0) (\y k. k <= y)
proof
  unfold [pack_detector_def]; split
  { apply mask_swap "\d n m. Vector (Vhi d n m)" "\a x. lane_above 0 a x 0"; apply mask_hi }
  { intro; apply drop_at_most; assumption }
qed

define pack_classify f p test =
  !a b c d k keep R W v z cf h nf vf post.
  p + 60 < WORD ==> pack_tables v ==>
  vget v 0 = vall a ==> vget v 1 = vall b ==> vget v 2 = vall c ==> vget v 3 = vall d ==>
  vget v 27 = vall (lane_spread 0 k 0 0) ==> k < 256 ==>
  (!i. i < 16 ==> keep i = test (lane_at 0 a i 0) k) ==>
  (!i. i < 16 ==> keep (16 + i) = test (lane_at 0 b i 0) k) ==>
  (!i. i < 16 ==> keep (32 + i) = test (lane_at 0 c i 0) k) ==>
  (!i. i < 16 ==> keep (48 + i) = test (lane_at 0 d i 0) k) ==>
  (!m u. drop_masks keep m ==> pack_fixed (UPDATE v 8 (selector_counts m)) u ==>
    (!j. j < 4 ==> vget u j = vget v j) ==> vget u 4 = vall m ==> vget u 5 = vall (lane_cnt 0 m 0 0) ==>
    returns f R W (Mach u z cf (p + 60) h nf vf) post) ==>
  returns f R W (Mach v z cf p h nf vf) post;

theorem pack_classify_plain: !ins cmp f p test.
  pack_detector ins cmp test ==> pack_masks_code f p ins ==> pack_classify f p test
proof
  intro; unfold_at h1 [pack_detector_def]; unfold [pack_classify_def]; intro
  have row "!y offset. (!i. i < 16 ==> keep (offset + i) = test (lane_at 0 y i 0) k) ==> drop_flags keep offset (cmp y (lane_spread 0 k 0 0))"
  { intro; apply h3 "y" "lane_spread 0 k 0 0"; intro
    have key "lane_at 0 (lane_spread 0 k 0 0) j 0 = k" { apply block_splat >> assumption }
    rewrite [key]; apply h17; assumption }
  apply pack_masks_from "ins" "cmp" "a" "b" "c" "d" "lane_spread 0 k 0 0" "keep" >>
    { assumption | { apply row; simp [arith_add_0l] } }
qed

theorem pack_classify_equal: !f p. pack_masks_equal_code f p ==>
  pack_classify f p (=)
proof
  intro; unfold [pack_classify_def]; intro
  apply pack_masks_equal "a" "b" "c" "d" "k" "keep" >> assumption
qed

theorem pack_slice64: !edit r h keep rank m i.
  ordinary (r 0) (r 1) h ==> pack_state edit h (r 0) (r 1) keep rank m i (rank i) ==>
  i + 64 <= r 1 ==> ordinary (r 0 + i) 64 m
proof
  intro; unfold_at h1 [ordinary_def]; unfold [ordinary_def]
  split { arith }; intro
  have at "r 0 + i + i' = r 0 + (i + i')" { arith }
  have read "m (r 0 + (i + i')) = h (r 0 + (i + i'))"
  { apply pack_unread "edit" "h" "r 0" "r 1" "keep" "rank" "m" "i" "rank i" >> { arith | assumption } }
  rewrite [at, read]; apply h4; arith
qed

theorem pack_test64: !edit r h keep rank m i key test.
  ordinary (r 0) (r 1) h ==> pack_state edit h (r 0) (r 1) keep rank m i (rank i) ==>
  i + 64 <= r 1 ==> (!j. j < r 1 ==> keep j = test (h (r 0 + j)) key) ==>
  !o t j. t < 4 ==> o = 16 * t ==> j < 16 ==>
    keep (i + (o + j)) = test (lane_at 0 (load 16 m (r 0 + i + o)) j 0) key
proof
  intro
  have bytes "!l. l < 64 ==> h (r 0 + i + l) < 256"
  { intro; unfold_at h1 [ordinary_def]
    have eq "r 0 + i + l = r 0 + (i + l)" { arith }
    rewrite [eq]; apply h9; arith }
  have read "vbyte (load 16 m (r 0 + i + 16 * t)) j = h (r 0 + i + 16 * t + j)"
  { apply pack_read16 "edit" "h" "r 0" "r 1" "keep" "rank" "m" "i" "rank i" >> assumption }
  have pos "r 0 + i + 16 * t + j = r 0 + (i + (16 * t + j))" { arith }
  rewrite [look_byte, h6, read, pos]; apply h4; arith
qed

theorem pack_input_fixed: !v u m a.
  pack_input v m a ==> (!j. j < 4 ==> vget u j = vget v j) ==> pack_input u m a
proof intro; unfold_at h1 [pack_input_def]; unfold [pack_input_def]; simp [h2] qed

define pack_block_code edit P span f p d test =
  f p = Wide (Wtwin 2 1 2 3 4 2) /\ f (p + 4) = Wide (Wtwins 2 1 0 0 1 4 4) /\
  pack_classify f (p + 8) test /\ pack_route_code edit f (p + 68 + span) d /\
  pack_edit_rule edit P f (p + 68) (p + 68 + span);

theorem pack_block_step: !edit P span r h keep rank i key e t d test f R W v z c p m nf vf post.
  pack_block_code edit P span f p d test ==> p + 240 + span < WORD ==> d + 16 < WORD ==>
  ordinary (r 0) (r 1) h ==> permits R (r 0) (r 1) ==> permits W (r 0) (r 1) ==>
  pack_rank rank keep (r 1) ==> key < 256 ==> (!j. j < r 1 ==> keep j = test (h (r 0 + j)) key) ==>
  i + 64 <= r 1 ==> pack_state edit h (r 0) (r 1) keep rank m i (rank i) ==>
  pack_line P r v key e i (rank i) t ==>
  (!mask. drop_masks (\j. keep (i + j)) mask ==>
    pack_end P f R W r key e (i + 64) (rank (i + 64)) t (p + 240 + span)
      (selector_run edit mask m (r 0) i (rank i) rank) post) ==>
  returns f R W (Mach v z c p m nf vf) post
proof
  intro; unfold_at h1 [pack_block_code_def]
  have base "r 0 + r 1 < WORD" { unfold_at h4 [ordinary_def]; assumption }
  have access "permits R (r 0 + i) 64"
  { unfold_at h5 [permits_def]; unfold [permits_def]; intro
    have shift "r 0 + i + i' = r 0 + (i + i')" { arith }
    rewrite [shift]; apply h5; arith }
  have read "!o t j. t < 4 ==> o = 16 * t ==> j < 16 ==> keep (i + (o + j)) = test (lane_at 0 (load 16 m (r 0 + i + o)) j 0) key"
  { apply pack_test64 "edit" "r" "h" "keep" "rank" "m" "i" "key" "test" >> assumption }
  apply pack_load_pairs "r 0" "i"
    { assumption } { assumption } { arith } { unfold_at h12 [pack_line_def, pack_ptrs_def]; assumption }
    { apply pack_slice64 "edit" "r" "h" "keep" "rank" >> assumption } { assumption }
  intro
  have loaded "pack_line P r u key e (i + 64) (rank i) t"
  { apply pack_line_fixed "P" "UPDATE v 4 (r 0 + i + 64)" { apply pack_line_input; assumption } { assumption } }
  have input "pack_input u m (r 0 + i)" { unfold [pack_input_def]; simp }
  unfold_at h15 [pack_classify_def]
  apply h15 "load 16 m (r 0 + i)" "load 16 m (r 0 + i + 16)" "load 16 m (r 0 + i + 32)" "load 16 m (r 0 + i + 48)" "key" "\j. keep (i + j)"
    { arith } { unfold_at loaded [pack_line_def]; assumption }
    { simp } { assumption } { assumption } { assumption } { unfold_at loaded [pack_line_def]; assumption } { assumption }
    { intro; note row read "0" "0" "i'"; simp_at row; assumption }
    { intro; apply read "16" "1" >> { arith | assumption } }
    { intro; apply read "32" "2" >> { arith | assumption } }
    { intro; apply read "48" "3" >> { arith | assumption } }
  intro
  have branch "p + 8 + 60 = p + 68" { arith }
  rewrite [branch]
  have classified "pack_line P r u' key e (i + 64) (rank i) t"
  { apply pack_line_fixed "P" "UPDATE u 8 (selector_counts m')" { apply pack_line_count; assumption } { assumption } }
  unfold_at h17 [pack_edit_rule_def]
  apply h17 "m" "r 0 + i"
    { apply pack_input_fixed "u" >> assumption }
    { apply pack_slice64 "edit" "r" "h" "keep" "rank" >> assumption }
    { unfold_at classified [pack_line_def]; assumption }
  intro
  have line "pack_line P r u'' key e (i + 64) (rank i) t"
  { apply pack_line_fixed "P" "u'" >> assumption }
  apply pack_route "edit" "P" "r" "key" "e" "keep" "rank" "i" "t" "m'" "d"
    { assumption } { arith } { assumption } { assumption } { assumption } { assumption } { assumption }
    { assumption } { assumption } { assumption }
    { have old "u'' 8 = u' 8" { unfold_at h29 [pack_fixed_def]; apply h29; arith }
      rewrite [old]; apply pack_probe_value "u"; assumption }
    { simp [h30] } { simp [h30] }
  have stop "p + 68 + span + 172 = p + 240 + span" { arith }
  rewrite [stop]; apply h13; assumption
qed
