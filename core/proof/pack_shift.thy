define pack_shift_code f p =
  f p = Wide (Worr 11 16 4) /\
  f (p + 4) = Wide (Wtable 1 16 23 4) /\
  f (p + 8) = Wide (Wtable 1 17 25 4) /\
  f (p + 12) = Wide (Wsign 1 0 5 5) /\
  f (p + 16) = Wide (Wgrow 0 1 18 18 5) /\
  f (p + 20) = Wide (Wgrow 1 1 18 19 5) /\
  f (p + 24) = Wide (Wmix 3 0 4 16 17) /\
  f (p + 28) = Wide (Wmix 7 0 7 16 17) /\
  f (p + 32) = Wide (Wushl 2 4 4 18) /\
  f (p + 36) = Wide (Wushl 2 7 7 19);

theorem pack_shift_spread: !i. i < 16 ==>
  wconst 0 11 16 i = vbyte (lane_spread 1 4096 0 0) i
proof
  intro
  have digit "vbyte (lane_spread 1 4096 0 0) i = MOD (DIV 4096 (octet_limit (MOD i 2))) 256"
  { apply spread_digit "1" >> { simp [pow2_num] | arith } }
  rewrite [digit]
  apply each_byte "\j. wconst 0 11 16 j = MOD (DIV 4096 (octet_limit (MOD j 2))) 256" "i"
    >> { assumption | { simp [wconst_def, wkind_def, pow2_num, octet_pow] } }
qed

theorem pack_shift_first: !v i. 4 * i + 4 <= 16 ==>
  vlane 4 (lane_ziplow 1 v (lane_spread 1 0 0 0) 0) i = vlane 2 v (0 + i)
proof
  intro
  have small "pow2 1 = 2" { simp [pow2_num] }
  have big "pow2 2 = 4" { simp [pow2_num] }
  have raw "lane_at 2 (lane_ziplow 1 v (lane_spread 1 0 0 0) 0) i 0 = lane_at 1 v i 0"
  { apply ziplow_any "1" "1" "2" "2" "4" "65536" >> { simp [pow2_num] | arith } }
  unfold_at raw [lane_at_def, small, big]; rewrite [arith_add_0l]; assumption
qed

theorem pack_shift_last: !v i. 4 * i + 4 <= 16 ==>
  vlane 4 (lane_ziphigh 1 v (lane_spread 1 0 0 0) 0) i = vlane 2 v (4 + i)
proof
  intro
  have small "pow2 1 = 2" { simp [pow2_num] }
  have big "pow2 2 = 4" { simp [pow2_num] }
  have half "DIV 8 2 = 4" { arith }
  have raw "lane_at 2 (lane_ziphigh 1 v (lane_spread 1 0 0 0) 0) i 0 = lane_at 1 v (DIV 8 2 + i) 0"
  { apply ziphigh_any "1" "1" "2" "2" "4" "65536" >> { simp [pow2_num] | arith } }
  unfold_at raw [lane_at_def, small, big, half]; assumption
qed

define pack_shift_neg m = lane_sub 0 (lane_spread 0 0 0 0) (lane_cnt 0 m 0 0) 0;

theorem pack_shift_rows: !m a b d e f R W v z c p h nf vf post.
  p + 40 < WORD ==> pack_shift_code f p ==>
  vget v 4 = vall m ==> vget v 5 = vall (lane_cnt 0 m 0 0) ==>
  vget v 23 = vall a ==> vget v 24 = vall b ==> vget v 25 = vall d ==> vget v 26 = vall e ==>
  (!u. pack_fixed v u ==>
    vget u 0 = vget v 0 ==> vget u 1 = vget v 1 ==> vget u 2 = vget v 2 ==> vget u 3 = vget v 3 ==>
    vget u 4 = vall (count_low m a b d e) ==> vget u 7 = vall (count_high m a b d e) ==>
    returns f R W (Mach u z c (p + 40) h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro
  unfold_at h2 [pack_shift_code_def]
  have frame "!r j x. (j < 8 \/ 16 <= j) ==> j < 20 ==> pack_fixed v r ==> pack_fixed v (setv r j x)"
  { intro; apply pack_vec >> assumption }
  apply step_orr "11" "16" "4" "lane_spread 1 4096 0 0" "m" "p + 4"
    { assumption } { apply wadd_small >> arith } { intro; apply pack_shift_spread; assumption } { assumption }
  apply step_table_2 "16" "23" "4" "24" "a" "b" "count_mark m" "p + 8"
    { assumption } { apply wadd_small >> arith } { arith } { arith }
    { simp [vget_above] } { simp [vget_above] } { unfold [count_mark_def]; apply vget_own }
  apply step_table_2 "17" "25" "4" "26" "d" "e" "count_mark m" "p + 12"
    { assumption } { apply wadd_small >> arith } { arith } { arith }
    { simp [vget_above] } { simp [vget_above] } { unfold [count_mark_def]; simp [vget_below, vget_own] }
  apply step_neg "0" "5" "5" "1" "16" "lane_cnt 0 m 0 0" "p + 16"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith } { simp [vget_below, vget_above] }
  apply step_grow_shift "0" "2" "2" "4" "4" "18" "18" "5" "pack_shift_neg m" "0" "lane_ziplow 1 (pack_shift_neg m) (lane_spread 1 0 0 0) 0" "2" "p + 20"
    { assumption } { apply wadd_small >> arith }
    { simp [pow2_num] } { arith } { arith } { arith } { simp [wsize_def] } { diffs; arith } { simp }
    { intro; arith } { intro; apply pack_shift_first; assumption }
    { unfold [pack_shift_neg_def]; apply vget_own }
  apply step_grow_shift "1" "2" "2" "4" "4" "18" "19" "5" "pack_shift_neg m" "4" "lane_ziphigh 1 (pack_shift_neg m) (lane_spread 1 0 0 0) 0" "2" "p + 24"
    { assumption } { apply wadd_small >> arith }
    { simp [pow2_num] } { arith } { arith } { arith } { simp [wsize_def] } { diffs; arith } { simp }
    { intro; arith } { intro; apply pack_shift_last; assumption }
    { unfold [pack_shift_neg_def]; simp [vget_below, vget_own] }
  apply step_zip "3" "0" "0" "4" "16" "17" "1" "16" "8" "count_rows a b m" "count_rows d e m" "lane_ziplow 0 (count_rows a b m) (count_rows d e m) 0" "p + 28"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith }
    { intro; apply mix_ziplow_0 } { intro; arith } { intro; diffs; arith }
    { unfold [count_rows_def]; simp [vget_below, vget_above, vget_own] }
    { unfold [count_rows_def]; simp [vget_below, vget_above, vget_own] }
    { simp [lane_ziplow_def] }
  apply step_zip "7" "8" "0" "7" "16" "17" "1" "16" "8" "count_rows a b m" "count_rows d e m" "lane_ziphigh 0 (count_rows a b m) (count_rows d e m) 0" "p + 32"
    { assumption } { apply wadd_small >> arith } { simp } { arith } { arith }
    { intro; apply mix_ziphigh_0 } { intro; arith } { intro; diffs; arith }
    { unfold [count_rows_def]; simp [vget_below, vget_above, vget_own] }
    { unfold [count_rows_def]; simp [vget_below, vget_above, vget_own] }
    { simp [lane_ziphigh_def] }
  apply step_ushl "2" "4" "4" "18" "4" "4" "lane_ziplow 0 (count_rows a b m) (count_rows d e m) 0" "lane_left 2 2 (lane_ziplow 1 (pack_shift_neg m) (lane_spread 1 0 0 0) 0) 0 0" "p + 36"
    { assumption } { apply wadd_small >> arith } { simp [pow2_num] } { arith } { arith }
    { simp [vget_below, vget_own] } { simp [vget_below, vget_above, vget_own] }
  apply step_ushl "2" "7" "7" "19" "4" "4" "lane_ziphigh 0 (count_rows a b m) (count_rows d e m) 0" "lane_left 2 2 (lane_ziphigh 1 (pack_shift_neg m) (lane_spread 1 0 0 0) 0) 0 0" "p + 40"
    { assumption } { apply wadd_small >> arith } { simp [pow2_num] } { arith } { arith }
    { simp [vget_above, vget_own] } { simp [vget_above, vget_own] }
  apply h9
    { repeat { apply frame { { left; arith } | { right; arith } } { arith } }; apply pack_same }
    { simp [vget_below] } { simp [vget_below] } { simp [vget_below] } { simp [vget_below] }
    { unfold [count_low_def, pack_shift_neg_def]; simp [vget_below, vget_own] }
    { unfold [count_high_def, pack_shift_neg_def]; apply vget_own }
qed

theorem pack_shift: !f R W v z c p h nf vf post m.
  p + 40 < WORD ==> pack_shift_code f p ==>
  vget v 4 = vall m ==> vget v 5 = vall (lane_cnt 0 m 0 0) ==> pack_tables v ==>
  (!u. pack_fixed v u ==>
    vget u 0 = vget v 0 ==> vget u 1 = vget v 1 ==> vget u 2 = vget v 2 ==> vget u 3 = vget v 3 ==>
    vget u 4 = vall (count_low m 4112 158782817667724909582135624279842383188
      325796146621045775713516282589746 158798437896437949597794739394448947062) ==>
    vget u 7 = vall (count_high m 4112 158782817667724909582135624279842383188
      325796146621045775713516282589746 158798437896437949597794739394448947062) ==>
    returns f R W (Mach u z c (p + 40) h nf vf) post) ==>
  returns f R W (Mach v z c p h nf vf) post
proof
  intro
  unfold_at h5 [pack_tables_def]
  apply pack_shift_rows "m" "4112" "158782817667724909582135624279842383188" "325796146621045775713516282589746" "158798437896437949597794739394448947062" >> assumption
qed
