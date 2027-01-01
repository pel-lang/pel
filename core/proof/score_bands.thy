theorem score_band: !w x (p:num -> bool) k g.
  (!i. i < 16 ==> lane_at 0 w i 0 = (if p (lane_at 0 x i 0) then 255 else 0)) ==>
  k < 256 ==>
  (!b. b < 256 ==> (if p b then k else 0) = g b) ==>
  score_map (lane_and 0 w (lane_spread 0 k 0 0) 0) x g
proof
  intro; unfold [score_map_def]; intro
  have bits "lane_at 0 w i 0 = (if p (lane_at 0 x i 0) then 255 else 0)" { apply h1; assumption }
  have value "lane_at 0 (lane_spread 0 k 0 0) i 0 = k" { apply block_splat >> assumption }
  have pick "lane_at 0 (lane_and 0 w (lane_spread 0 k 0 0) 0) i 0 = BAND (lane_at 0 w i 0) (lane_at 0 (lane_spread 0 k 0 0) i 0)"
  { apply at_and "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } { arith } }
  have mask "BAND (if p (lane_at 0 x i 0) then 255 else 0) k = (if p (lane_at 0 x i 0) then 1 else 0) * k"
  { apply mask_test "p (lane_at 0 x i 0)" "8" { simp [pow2_num] } { arith } { arith } }
  have select "(if p (lane_at 0 x i 0) then 1 else 0) * k = (if p (lane_at 0 x i 0) then k else 0)"
  { cases "p (lane_at 0 x i 0)" >> { simp [h5] >> arith } }
  rewrite [pick, bits, value, mask, select]; apply h3; rewrite [look_byte]; apply vbyte_small
qed

theorem score_merge: !v w x f g h.
  score_map v x f ==> score_map w x g ==>
  (!b. b < 256 ==> (f b = 0 \/ g b = 0) /\ f b + g b = h b) ==>
  score_map (lane_or 0 v w 0) x h
proof
  intro; unfold [score_map_def]; intro
  have left "vbyte v i = f (vbyte x i)" { unfold_at h1 [score_map_def, look_byte]; apply h1; assumption }
  have right "vbyte w i = g (vbyte x i)" { unfold_at h2 [score_map_def, look_byte]; apply h2; assumption }
  have join "vbyte (lane_or 0 v w 0) i = BOR (vbyte v i) (vbyte w i)" { apply look_or; assumption }
  have parts "(f (vbyte x i) = 0 \/ g (vbyte x i) = 0) /\ f (vbyte x i) + g (vbyte x i) = h (vbyte x i)"
  { apply h3; apply vbyte_small }
  rewrite [look_byte, join]; cases parts; cases h5
  { have zero "vbyte v i = 0" { arith }; rewrite [zero, look_rest]; arith }
  { have zero "vbyte w i = 0" { arith }; rewrite [zero, look_none]; arith }
qed

theorem score_zero: !x. score_map (lane_spread 0 0 0 0) x (\b. 0)
proof intro; unfold [score_map_def]; intro; apply block_splat >> arith qed

theorem score_range: !x a k. a + k < 256 ==>
  !i. i < 16 ==>
  lane_at 0 (lane_least 0 (lane_spread 0 k 0 0) (lane_sub 0 x (lane_spread 0 a 0 0) 0) 0) i 0 =
    (if a <= lane_at 0 x i 0 /\ lane_at 0 x i 0 <= a + k then 255 else 0)
proof
  intro
  have sub "lane_at 0 (lane_sub 0 x (lane_spread 0 a 0 0) 0) i 0 = MOD (lane_at 0 x i 0 + DIFF 256 (lane_at 0 (lane_spread 0 a 0 0) i 0)) 256"
  { apply at_sub "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have base "lane_at 0 (lane_spread 0 a 0 0) i 0 = a" { apply block_splat >> arith }
  have byte "lane_at 0 x i 0 < 256" { rewrite [look_byte]; apply vbyte_small }
  have range "(MOD (lane_at 0 x i 0 + DIFF 256 a) 256 <= k) = (a <= lane_at 0 x i 0 /\ lane_at 0 x i 0 <= a + k)"
  { split >> { intro; diffs; arith } }
  have compare "lane_at 0 (lane_least 0 (lane_spread 0 k 0 0) (lane_sub 0 x (lane_spread 0 a 0 0) 0) 0) i 0 = (if MOD (lane_at 0 x i 0 + DIFF 256 a) 256 <= k then 255 else 0)"
  { apply block_least { assumption } { apply block_splat >> arith } { rewrite [sub, base] } }
  rewrite [compare, range]
qed
