define scores (f:num -> num) (c:num -> num) k =
  f 0 = 0 /\ (!n. f (n + 1) = f n + c n /\ c n <= k);

define score_piece v a b k =
  a + lane_sum 0 v 0 0 = b /\ (!i. i < 16 ==> lane_at 0 v i 0 <= k);

theorem score_window: !v f c k n m. scores f c k ==> n + 16 = m ==>
  (!i. i < 16 ==> lane_at 0 v i 0 = c (n + i)) ==>
  score_piece v (f n) (f m) k
proof
  intro; unfold_at h1 [scores_def]; cases h1
  have extend "!x i j. i < 16 ==> j = n + i + 1 ==> f n + x = f (n + i) ==> f n + (x + lane_at 0 v i 0) = f j"
  { intro
    have e "lane_at 0 v i 0 = c (n + i)" { apply h3; assumption }
    note next h4 "n + i"; cases next; rewrite [h6]; arith }
  unfold [score_piece_def]; split
  { rewrite [sum_lanes_0]
    repeat { apply extend { arith } { arith } }
    have first "lane_at 0 v 0 0 = c (n + 0)" { apply h3; arith }
    unfold_at first [add_zero]; note next h4 "n"; cases next; arith }
  { intro
    have e "lane_at 0 v i 0 = c (n + i)" { apply h3; assumption }
    note next h4 "n + i"; cases next; rewrite [e]; assumption }
qed

theorem score_join: !a b i j p q k l.
  score_piece a i j k ==> score_piece b p q l ==> k + l < 256 ==>
  score_piece (lane_add 0 a b 0) (i + p) (j + q) (k + l)
proof
  intro; unfold_at h1 [score_piece_def]; unfold_at h2 [score_piece_def]; cases h1; cases h2
  have bound "!r. r < 16 ==> lane_at 0 a r 0 + lane_at 0 b r 0 <= k + l"
  { intro; apply arith_le_add { apply h4; assumption } { apply h5; assumption } }
  have each "!r. r < 16 ==> lane_at 0 (lane_add 0 a b 0) r 0 = lane_at 0 a r 0 + lane_at 0 b r 0"
  { intro
    have low "lane_at 0 a r 0 + lane_at 0 b r 0 <= k + l" { apply bound; assumption }
    have e "lane_at 0 (lane_add 0 a b 0) r 0 = MOD (lane_at 0 a r 0 + lane_at 0 b r 0) 256"
    { apply at_add "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
    rewrite [e]; arith }
  unfold [score_piece_def]; split
  { have add "!x y z u v w. x = y + z ==> u = v + w ==> x + u = y + v + (z + w)" { intro; arith }
    have total "lane_sum 0 (lane_add 0 a b 0) 0 0 = lane_sum 0 a 0 0 + lane_sum 0 b 0 0"
    { rewrite [sum_lanes_0]; repeat { apply add }; apply each; arith }
    arith }
  { intro
    have e "lane_at 0 (lane_add 0 a b 0) i' 0 = lane_at 0 a i' 0 + lane_at 0 b i' 0" { apply each; assumption }
    rewrite [e]; apply bound; assumption }
qed

theorem score_result: !v i j a b k. score_piece v i j k ==> j + a = i + b ==>
  a + lane_sum 0 v 0 0 = b
proof intro; unfold_at h1 [score_piece_def]; cases h1; arith qed

theorem score_interval: !f c k a. scores f c k ==> !n. f a <= f (a + n) /\ f (a + n) <= f a + n * k
proof
  intro; unfold_at h1 [scores_def]; cases h1
  gen "n"; apply num_induct
  { rewrite [add_zero]; arith }
  { rewrite [add_zero, mult_def]; arith }
  { intro
    note next h2 "a + n"; cases next
    have s "a + SUC n = a + n + 1" { arith }
    rewrite [s, mult_def]; split >> arith }
qed

define score_subtotal v i j k =
  i + lane_at 1 v 0 0 = j /\ lane_at 1 v 0 0 <= k;

theorem score_widen: !v i j k. score_piece v i j k ==>
  score_subtotal (lane_join 3 (lane_sum 0 v 0 0) 0 0) i j 4080
proof
  intro; unfold_at h1 [score_piece_def]; cases h1
  have bound "lane_sum 0 v 0 0 <= 4080" { apply sum_most_0 }
  have elem "lane_at 1 (lane_join 3 (lane_sum 0 v 0 0) 0 0) 0 0 = lane_sum 0 v 0 0"
  { apply join_first "1" "2" "65536" { simp [pow2_num] } { simp [pow2_num] } { arith } { arith } }
  unfold [score_subtotal_def]; rewrite [elem]; split >> assumption
qed

theorem score_combine: !a b i j p q k l.
  score_subtotal a i j k ==> score_subtotal b p q l ==> k + l < 65536 ==>
  score_subtotal (lane_add 1 a b 0) (i + p) (j + q) (k + l)
proof
  intro; unfold_at h1 [score_subtotal_def]; unfold_at h2 [score_subtotal_def]; cases h1; cases h2
  have pair "lane_at 1 (lane_add 1 a b 0) 0 0 = MOD (lane_at 1 a 0 0 + lane_at 1 b 0 0) 65536"
  { apply at_add "1" "2" "65536" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  unfold [score_subtotal_def]; rewrite [pair]; split >> arith
qed

theorem score_total: !v i j a b k. score_subtotal v i j k ==> j + a = i + b ==>
  a + lane_at 1 v 0 0 = b
proof intro; unfold_at h1 [score_subtotal_def]; cases h1; arith qed
