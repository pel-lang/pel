define drop_bit (keep:num -> bool) i = if keep i then 0 else 1;

define drop_nibble (keep:num -> bool) b m = m < 16 /\
  (!i. i < 4 ==> keep (b + i) = (MOD (DIV m (pow2 i)) 2 = 0));

theorem drop_bound: !keep i. drop_bit keep i <= 1
proof intro; unfold [drop_bit_def]; cases "keep i" >> { simp [h1] } qed

theorem drop_zero: !keep i. keep i = (drop_bit keep i = 0)
proof intro; unfold [drop_bit_def]; cases "keep i" >> { simp [h1] } qed

theorem drop_digit: !keep b x y z t.
  x = drop_bit keep (b + 0) * pow2 0 ==>
  y = drop_bit keep (b + 1) * pow2 1 ==>
  z = drop_bit keep (b + 2) * pow2 2 ==>
  t = drop_bit keep (b + 3) * pow2 3 ==>
  drop_nibble keep b (MOD (MOD (x + y) 256 + MOD (z + t) 256) 256)
proof
  intro
  note a0 drop_bound "keep" "b"
  note a1 drop_bound "keep" "b + 1"
  note a2 drop_bound "keep" "b + 2"
  note a3 drop_bound "keep" "b + 3"
  have eight "pow2 3 = 8" { simp [pow2_num] }
  unfold_at h1 [add_zero, pow2_zero]; unfold_at h2 [pow2_1]; unfold_at h3 [pow2_2]; unfold_at h4 [eight]
  have m "MOD (MOD (x + y) 256 + MOD (z + t) 256) 256 = x + y + z + t" { arith }
  unfold [drop_nibble_def]; rewrite [m]; split { arith }
  intro
  have low "MOD (DIV (x + y + z + t) (pow2 i)) 2 = drop_bit keep (b + i)"
  { have at "i = 0 \/ i = 1 \/ i = 2 \/ i = 3" { arith }
    cases at >> { simp [pow2_num] >> arith } }
  rewrite [low]; apply drop_zero
qed

define drop_pair v g = MOD (lane_at 0 v (2 * g) 0 + lane_at 0 v (2 * g + 1) 0) 256;

define drop_quartet v g = MOD (drop_pair v (2 * g) + drop_pair v (2 * g + 1)) 256;

theorem drop_weight: !g i. g < 4 ==> i < 4 ==>
  lane_at 0 (lane_spread 2 134480385 0 0) (4 * g + i) 0 = pow2 i
proof
  intro
  have w "vbyte (vput 4 (\j. 134480385)) (4 * g + i) = MOD (DIV 134480385 (octet_limit i)) 256"
  { apply vput_byte "4" "\j. 134480385" "g" "i" >> arith }
  rewrite [look_byte]; unfold [lane_spread_def]; rewrite [pow2_2, w, octet_pow]
  have choices "i = 0 \/ i = 1 \/ i = 2 \/ i = 3" { arith }
  cases choices >> { simp [pow2_num] }
qed

define drop_flags (keep:num -> bool) b a = !i. i < 16 ==>
  lane_at 0 a i 0 = (if keep (b + i) then 0 else 255);

define drop_row keep b v = !g. g < 4 ==>
  drop_nibble keep (b + 4 * g) (drop_quartet v g);

theorem drop_filter: !keep b a v.
  drop_flags keep b a ==>
  (!i. i < 16 ==> lane_at 0 v i 0 = BAND (lane_at 0 (lane_spread 2 134480385 0 0) i 0) (lane_at 0 a i 0)) ==>
  drop_row keep b v
proof
  intro; unfold_at h1 [drop_flags_def]; unfold [drop_row_def]; intro
  have bit "!i j. i < 4 ==> j = 4 * g + i ==> lane_at 0 v j 0 = drop_bit keep (b + 4 * g + i) * pow2 i"
  { intro
    have w "lane_at 0 (lane_spread 2 134480385 0 0) (4 * g + i) 0 = pow2 i"
    { apply drop_weight >> assumption }
    have f "lane_at 0 a j 0 = (if keep (b + j) then 0 else 255)" { apply h1; arith }
    have val "lane_at 0 v j 0 = BAND (lane_at 0 (lane_spread 2 134480385 0 0) j 0) (lane_at 0 a j 0)" { apply h2; arith }
    have at "b + j = b + 4 * g + i" { arith }
    have lim "pow2 i <= 255"
    { have t "pow2 i <= pow2 3" { apply pow2_mono; arith }
      have top "pow2 3 = 8" { simp [pow2_num] }; arith }
    have empty "BAND (pow2 i) 0 = 0" { note f band_facts "pow2 i" "0"; arith }
    rewrite [val, f, at]; rewrite [h5, w]; unfold [drop_bit_def]
    cases "keep (b + 4 * g + i)" >> { simp [h6, empty, band_255] >> arith } }
  unfold [drop_quartet_def, drop_pair_def]
  apply drop_digit >> { apply bit >> arith }
qed

define drop_masks (keep:num -> bool) m = !g. g < 16 ==>
  drop_nibble keep (4 * g) (lane_at 0 m g 0);

theorem drop_mask_at: !keep m g.
  drop_masks keep m ==> g < 16 ==>
  lane_at 0 m g 0 < 16 /\
  (!i. i < 4 ==> keep (4 * g + i) = (MOD (DIV (lane_at 0 m g 0) (pow2 i)) 2 = 0))
proof
  intro; unfold_at h1 [drop_masks_def]
  have digit "drop_nibble keep (4 * g) (lane_at 0 m g 0)" { apply h1; assumption }
  unfold_at digit [drop_nibble_def]; split >> assumption
qed

theorem drop_lower: !a b i. i < 8 ==> lane_at 0 (lane_pairs 0 a b 0) i 0 = drop_pair a i
proof intro; unfold [drop_pair_def]; apply pair_byte_left; assumption qed

theorem drop_upper: !a b i j. i < 16 ==> i = 8 + j ==>
  lane_at 0 (lane_pairs 0 a b 0) i 0 = drop_pair b j
proof
  intro
  have e "DIFF i 8 = j" { diffs; arith }
  have high "lane_at 0 (lane_pairs 0 a b 0) i 0 = drop_pair b (DIFF i 8)"
  { unfold [drop_pair_def]; apply pair_byte_right >> arith }
  rewrite [high, e]
qed

theorem drop_eight: !keep p a b.
  drop_row keep p a ==> drop_row keep (p + 16) b ==>
  !g. g < 8 ==> drop_nibble keep (p + 4 * g) (drop_pair (lane_pairs 0 a b 0) g)
proof
  intro; unfold_at h1 [drop_row_def]; unfold_at h2 [drop_row_def]
  cases "g < 4"
  { have even "lane_at 0 (lane_pairs 0 a b 0) (2 * g) 0 = drop_pair a (2 * g)" { apply drop_lower; arith }
    have odd "lane_at 0 (lane_pairs 0 a b 0) (2 * g + 1) 0 = drop_pair a (2 * g + 1)" { apply drop_lower; arith }
    have row "drop_nibble keep (p + 4 * g) (drop_quartet a g)" { apply h1; assumption }
    unfold_at row [drop_quartet_def]; unfold [drop_pair_def]; rewrite [even, odd]; assumption }
  { have even "lane_at 0 (lane_pairs 0 a b 0) (2 * g) 0 = drop_pair b (2 * DIFF g 4)" { apply drop_upper >> { diffs; arith } }
    have odd "lane_at 0 (lane_pairs 0 a b 0) (2 * g + 1) 0 = drop_pair b (2 * DIFF g 4 + 1)" { apply drop_upper >> { diffs; arith } }
    have row "drop_nibble keep (p + 16 + 4 * DIFF g 4) (drop_quartet b (DIFF g 4))" { apply h2; diffs; arith }
    have at "p + 4 * g = p + 16 + 4 * DIFF g 4" { diffs; arith }
    unfold_at row [drop_quartet_def]; unfold [drop_pair_def]; rewrite [even, odd, at]; assumption }
qed

theorem drop_rows: !keep a b c d.
  drop_row keep 0 a ==> drop_row keep 16 b ==> drop_row keep 32 c ==> drop_row keep 48 d ==>
  drop_masks keep (lane_pairs 0 (lane_pairs 0 a b 0) (lane_pairs 0 c d 0) 0)
proof
  intro; unfold [drop_masks_def]; intro
  cases "g < 8"
  { have read "lane_at 0 (lane_pairs 0 (lane_pairs 0 a b 0) (lane_pairs 0 c d 0) 0) g 0 = drop_pair (lane_pairs 0 a b 0) g"
    { apply drop_lower; assumption }
    have row "drop_nibble keep (0 + 4 * g) (drop_pair (lane_pairs 0 a b 0) g)"
    { apply drop_eight { assumption } { rewrite [arith_add_0l]; assumption } { assumption } }
    unfold_at row [arith_add_0l]; rewrite [read]; assumption }
  { have read "lane_at 0 (lane_pairs 0 (lane_pairs 0 a b 0) (lane_pairs 0 c d 0) 0) g 0 = drop_pair (lane_pairs 0 c d 0) (DIFF g 8)"
    { apply drop_upper >> { diffs; arith } }
    have at "4 * g = 32 + 4 * DIFF g 8" { diffs; arith }
    have row "drop_nibble keep (32 + 4 * DIFF g 8) (drop_pair (lane_pairs 0 c d 0) (DIFF g 8))"
    { apply drop_eight { assumption } { have offset "32 + 16 = 48" { arith }; rewrite [offset]; assumption } { diffs; arith } }
    rewrite [read, at]; assumption }
qed

theorem drop_packed: !keep a b c d.
  drop_flags keep 0 a ==> drop_flags keep 16 b ==> drop_flags keep 32 c ==> drop_flags keep 48 d ==>
  drop_masks keep (lane_pairs 0
    (lane_pairs 0 (lane_and 2 (lane_spread 2 134480385 0 0) a 0) (lane_and 2 (lane_spread 2 134480385 0 0) b 0) 0)
    (lane_pairs 0 (lane_and 2 (lane_spread 2 134480385 0 0) c 0) (lane_and 2 (lane_spread 2 134480385 0 0) d 0) 0) 0)
proof
  intro
  have one "!p x. drop_flags keep p x ==> drop_row keep p (lane_and 2 (lane_spread 2 134480385 0 0) x 0)"
  { intro; apply drop_filter "keep" "p" "x" { assumption }
    apply mark_and "2" "4" "4" >> { simp [pow2_num] | arith } }
  apply drop_rows >> { apply one; assumption }
qed

theorem drop_different: !keep b a x.
  (!i. i < 16 ==> keep (b + i) = ~(lane_at 0 a i 0 = lane_at 0 x i 0)) ==>
  drop_flags keep b (lane_equal 0 a x 0)
proof
  intro; unfold [drop_flags_def]; intro
  have at "keep (b + i) = ~(lane_at 0 a i 0 = lane_at 0 x i 0)" { apply h1; assumption }
  have cmp "lane_at 0 (lane_equal 0 a x 0) i 0 = (if lane_at 0 a i 0 = lane_at 0 x i 0 then 255 else 0)"
  { apply block_equal >> arith }
  rewrite [at, cmp]; cases "lane_at 0 a i 0 = lane_at 0 x i 0" >> { simp [h3] }
qed

theorem drop_equal: !keep b a x.
  (!i. i < 16 ==> keep (b + i) = (lane_at 0 a i 0 = lane_at 0 x i 0)) ==>
  drop_flags keep b (lane_sub 0 (lane_spread 0 255 0 0) (lane_equal 0 a x 0) 0)
proof
  intro; unfold [drop_flags_def]; intro
  have at "keep (b + i) = (lane_at 0 a i 0 = lane_at 0 x i 0)" { apply h1; assumption }
  have neg "!v. lane_at 0 (lane_sub 0 (lane_spread 0 255 0 0) v 0) i 0 = MOD (lane_at 0 (lane_spread 0 255 0 0) i 0 + DIFF 256 (lane_at 0 v i 0)) 256"
  { intro; apply at_sub "0" "1" "256" >> { simp [pow2_num] | arith } }
  have ones "lane_at 0 (lane_spread 0 255 0 0) i 0 = 255" { apply block_splat >> arith }
  have cmp "lane_at 0 (lane_equal 0 a x 0) i 0 = (if lane_at 0 a i 0 = lane_at 0 x i 0 then 255 else 0)"
  { apply block_equal >> arith }
  rewrite [neg, ones, cmp, at]; cases "lane_at 0 a i 0 = lane_at 0 x i 0" >> { simp [h3] >> { diffs; arith } }
qed

theorem drop_less: !keep b a x.
  (!i. i < 16 ==> keep (b + i) = (lane_at 0 a i 0 < lane_at 0 x i 0)) ==>
  drop_flags keep b (lane_least 0 a x 0)
proof
  intro; unfold [drop_flags_def]; intro
  have at "keep (b + i) = (lane_at 0 a i 0 < lane_at 0 x i 0)" { apply h1; assumption }
  have cmp "lane_at 0 (lane_least 0 a x 0) i 0 = (if lane_at 0 x i 0 <= lane_at 0 a i 0 then 255 else 0)"
  { apply block_least >> arith }
  have opposite "!u v. (v <= u) = ~(u < v)" { intro; split >> { intro; arith } }
  rewrite [at, cmp, opposite]; cases "lane_at 0 a i 0 < lane_at 0 x i 0" >> { simp [h3] }
qed

theorem drop_at_most: !keep b a x.
  (!i. i < 16 ==> keep (b + i) = (lane_at 0 a i 0 <= lane_at 0 x i 0)) ==>
  drop_flags keep b (lane_above 0 a x 0)
proof
  intro; unfold [drop_flags_def]; intro
  have at "keep (b + i) = (lane_at 0 a i 0 <= lane_at 0 x i 0)" { apply h1; assumption }
  have cmp "lane_at 0 (lane_above 0 a x 0) i 0 = (if lane_at 0 x i 0 < lane_at 0 a i 0 then 255 else 0)"
  { apply block_above >> arith }
  have opposite "!u v. (v < u) = ~(u <= v)" { intro; split >> { intro; arith } }
  rewrite [at, cmp, opposite]; cases "lane_at 0 a i 0 <= lane_at 0 x i 0" >> { simp [h3] }
qed
