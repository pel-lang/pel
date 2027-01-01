theorem pair_byte_left: !a b i. i < 8 ==>
  lane_at 0 (lane_pairs 0 a b 0) i 0 = MOD (lane_at 0 a (2 * i) 0 + lane_at 0 a (2 * i + 1) 0) 256
proof
  intro
  have le "i < 8" { assumption }
  have add "lane_at 0 (lane_pairs 0 a b 0) i 0 = MOD (lane_at 0 (lane_even 0 a b 0) i 0 + lane_at 0 (lane_odd 0 a b 0) i 0) 256" { unfold [lane_pairs_def]; apply at_add "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have even "lane_at 0 (lane_even 0 a b 0) i 0 = (if i < 8 then lane_at 0 a (2 * i) 0 else lane_at 0 b (2 * DIFF i 8) 0)" { apply at_even "0" "1" "256" "8" { simp [pow2_num] } { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have odd "lane_at 0 (lane_odd 0 a b 0) i 0 = (if i < 8 then lane_at 0 a (2 * i + 1) 0 else lane_at 0 b (2 * DIFF i 8 + 1) 0)" { apply at_odd "0" "1" "256" "8" { simp [pow2_num] } { simp [pow2_num] } { simp [pow2_num] } { arith } }
  simp [add, even, odd, le]
qed

theorem pair_byte_right: !a b i. 8 <= i ==> i < 16 ==>
  lane_at 0 (lane_pairs 0 a b 0) i 0 = MOD (lane_at 0 b (2 * DIFF i 8) 0 + lane_at 0 b (2 * DIFF i 8 + 1) 0) 256
proof
  intro
  have le "~(i < 8)" { arith }
  have add "lane_at 0 (lane_pairs 0 a b 0) i 0 = MOD (lane_at 0 (lane_even 0 a b 0) i 0 + lane_at 0 (lane_odd 0 a b 0) i 0) 256" { unfold [lane_pairs_def]; apply at_add "0" "1" "256" { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have even "lane_at 0 (lane_even 0 a b 0) i 0 = (if i < 8 then lane_at 0 a (2 * i) 0 else lane_at 0 b (2 * DIFF i 8) 0)" { apply at_even "0" "1" "256" "8" { simp [pow2_num] } { simp [pow2_num] } { simp [pow2_num] } { arith } }
  have odd "lane_at 0 (lane_odd 0 a b 0) i 0 = (if i < 8 then lane_at 0 a (2 * i + 1) 0 else lane_at 0 b (2 * DIFF i 8 + 1) 0)" { apply at_odd "0" "1" "256" "8" { simp [pow2_num] } { simp [pow2_num] } { simp [pow2_num] } { arith } }
  simp [add, even, odd, le]
qed

define mark_steps (f:num -> num) (p:num -> bool) =
  f 0 = 0 /\ (!n. n < 64 ==> f (n + 1) = f n + (if p n then pow2 n else 0));

define marked (f:num -> num) b i j x =
  f (b + j) = f (b + i) + pow2 b * x /\ x + pow2 i <= pow2 j;

theorem mark_single: !f p b i x. mark_steps f p ==> b + i < 64 ==>
  x = (if p (b + i) then pow2 i else 0) ==> marked f b i (i + 1) x
proof
  intro; unfold_at h1 [mark_steps_def]; cases h1
  have e "f (b + i + 1) = f (b + i) + (if p (b + i) then pow2 (b + i) else 0)" { apply h4; assumption }
  have t "pow2 (i + 1) = 2 * pow2 i" { have q "i + 1 = SUC i" { arith }; rewrite [q, pow2_suc] }
  have s "b + (i + 1) = b + i + 1" { arith }
  unfold [marked_def]; rewrite [s, e, t, h3, table_power]
  cases "p (b + i)" { have yes "p (b + i)" { assumption }; simp [yes]; arith }
  { have no "~p (b + i)" { assumption }; simp [no]; arith }
qed

theorem mark_pair: !f b i j k x y z.
  marked f b i j x ==> marked f b j k y ==> k <= 8 ==>
  z = MOD (x + y) 256 ==> marked f b i k z
proof
  intro; unfold_at h1 [marked_def]; unfold_at h2 [marked_def]; cases h1; cases h2
  have t "pow2 k <= 256" { have w "pow2 k <= pow2 8" { apply pow2_mono; assumption }; unfold_at w [pow2_8]; assumption }
  have p "0 < pow2 i" { apply pow2_pos }
  have e "MOD (x + y) 256 = x + y" { apply table_small; arith }
  unfold [marked_def]; rewrite [h4, e, arith_mult_add]; split >> arith
qed

theorem mark_recurrence: !f (p:num -> bool).
  f 0 = 0 ==>
  (!n. f (n + 1) = (if p n then f n + MOD (pow2 n) 18446744073709551616 else f n)) ==>
  mark_steps f p
proof
  intro; unfold [mark_steps_def]; split { assumption }
  intro
  have top "pow2 n <= pow2 63" { apply pow2_mono; arith }
  have limit "pow2 63 = 9223372036854775808" { simp [pow2_num] }
  have small "MOD (pow2 n) 18446744073709551616 = pow2 n" { apply table_small; arith }
  note step h2 "n"; rewrite [step, small]
  cases "p n" >> { simp [h4] >> arith }
qed

define mark_row f b k n v o = !i. i < n ==>
  marked f b (k * i) (k * (i + 1)) (lane_at 0 v (o + i) 0);

theorem mark_start: !f p b v o.
  mark_steps f p ==> b + 8 <= 64 ==>
  (!i. i < 8 ==> lane_at 0 v (o + i) 0 = (if p (b + i) then pow2 i else 0)) ==>
  mark_row f b 1 8 v o
proof
  intro; unfold [mark_row_def]; intro
  have a "1 * i = i" { arith }
  have d "1 * (i + 1) = i + 1" { arith }
  rewrite [a, d]; apply mark_single "f" "p" "b" "i" { assumption } { arith } { apply h3; assumption }
qed

theorem mark_step_row: !f b k n a v x y.
  k * n = 4 ==> mark_row f b k (2 * n) a x ==>
  (!i. i < n ==> lane_at 0 v (y + i) 0 = MOD (lane_at 0 a (x + 2 * i) 0 + lane_at 0 a (x + (2 * i + 1)) 0) 256) ==>
  mark_row f b (2 * k) n v y
proof
  intro; unfold_at h2 [mark_row_def]; unfold [mark_row_def]; intro
  have a0 "marked f b (k * (2 * i)) (k * (2 * i + 1)) (lane_at 0 a (x + 2 * i) 0)" { apply h2; arith }
  have a1 "marked f b (k * (2 * i + 1)) (k * (2 * i + 1 + 1)) (lane_at 0 a (x + (2 * i + 1)) 0)" { apply h2; arith }
  have l "k * (2 * i) = 2 * k * i" { ring [] }
  have r "k * (2 * i + 1 + 1) = 2 * k * (i + 1)" { ring [] }
  have u "2 * k * (i + 1) <= 8"
  { have t "2 * k * (i + 1) <= 2 * k * n" { apply arith_le_mul; arith }
    have e "2 * k * n = 2 * (k * n)" { ring [] }; arith }
  unfold_at a0 [l]; unfold_at a1 [r]
  apply mark_pair "f" "b" "2 * k * i" "k * (2 * i + 1)" "2 * k * (i + 1)" "lane_at 0 a (x + 2 * i) 0" "lane_at 0 a (x + (2 * i + 1)) 0"
  { assumption } { assumption } { assumption } { apply h3; assumption }
qed

theorem mark_weights: !w. w = 9241421688590303745 ==>
  !o i. (o = 0 \/ o = 8) ==> i < 8 ==> lane_at 0 (lane_spread 3 w 0 0) (o + i) 0 = pow2 i
proof
  intro
  have at "vbyte w i = (if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else if i = 3 then 8 else if i = 4 then 16 else if i = 5 then 32 else if i = 6 then 64 else 128)"
  { apply packed_bytes "w" "1" "2" "4" "8" "16" "32" "64" "128" >> arith }
  have val "vbyte w i = pow2 i"
  { have row "i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7" { apply below_eight; assumption }
    cases row >> { rewrite [at]; simp [h4, pow2_num] } }
  have aligned "?j. j < 2 /\ o = 8 * j"
  { cases h2 { exists "0"; split >> arith } { exists "1"; split >> arith } }
  cases aligned
  have e "vbyte (vput 8 (\z. w)) (8 * j + i) = MOD (DIV w (octet_limit i)) 256" { apply vput_byte "8" "\z. w" "j" "i" >> arith }
  have k "pow2 3 = 8" { simp [pow2_num] }
  have which "o = 8 * j" { assumption }
  rewrite [look_byte]; unfold [lane_spread_def]; rewrite [k, which, e]
  unfold_at val [vbyte_def]; assumption
qed

theorem mark_and: !s k c a b.
  pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==>
  !i. i < 16 ==> lane_at 0 (lane_and s a b 0) i 0 = BAND (lane_at 0 a i 0) (lane_at 0 b i 0)
proof
  intro; rewrite [look_byte]; unfold [lane_and_def]; rewrite [BAND_whole, h1]
  apply bits_two "and_bit" "k" "c" { apply smooth_and } { assumption } { assumption } { assumption }
qed

theorem mark_other: !s k c a b.
  pow2 s = k ==> k = 1 \/ k = 2 \/ k = 4 \/ k = 8 ==> k * c = 16 ==>
  !i. i < 16 ==> lane_at 0 (lane_and s b a 0) i 0 = BAND (lane_at 0 a i 0) (lane_at 0 b i 0)
proof
  intro
  have raw "lane_at 0 (lane_and s b a 0) i 0 = BAND (lane_at 0 b i 0) (lane_at 0 a i 0)" { apply mark_and "s" "k" "c" >> assumption }
  rewrite [raw]; apply band_comm
qed

theorem mark_filter: !f p w a b n o v.
  mark_steps f p ==> w = 9241421688590303745 ==> b + 8 <= 64 ==>
  (o = 0 \/ o = 8) ==> b = n + o ==>
  (!i. i < 16 ==> lane_at 0 a i 0 = (if p (n + i) then 255 else 0)) ==>
  (!i. i < 16 ==> lane_at 0 v i 0 = BAND (lane_at 0 (lane_spread 3 w 0 0) i 0) (lane_at 0 a i 0)) ==>
  mark_row f b 1 8 v o
proof
  intro; apply mark_start "f" "p" { assumption } { assumption }; intro
  have bits "lane_at 0 a (o + i) 0 = (if p (n + (o + i)) then 255 else 0)" { apply h6; cases h4 >> arith }
  have wgt "lane_at 0 (lane_spread 3 w 0 0) (o + i) 0 = pow2 i" { apply mark_weights >> assumption }
  have both "lane_at 0 v (o + i) 0 = BAND (lane_at 0 (lane_spread 3 w 0 0) (o + i) 0) (lane_at 0 a (o + i) 0)"
  { apply h7; cases h4 >> arith }
  have shift "n + (o + i) = b + i" { arith }
  have val "pow2 i <= 255" { have u "pow2 i <= pow2 7" { apply pow2_mono; arith }; have l "pow2 7 = 128" { simp [pow2_num] }; arith }
  have picked "BAND (if p (b + i) then 255 else 0) (pow2 i) = (if p (b + i) then 1 else 0) * pow2 i"
  { apply mask_test "p (b + i)" "8" { simp [pow2_num] } { arith } { assumption } }
  have turned "BAND (pow2 i) (if p (b + i) then 255 else 0) = BAND (if p (b + i) then 255 else 0) (pow2 i)" { apply band_comm }
  rewrite [both, bits, shift, wgt, turned, picked]
  have select "!(u:bool) z. (if u then 1 else 0) * z = (if u then z else 0)"
  { intro; cases "u:bool" >> { simp [h9] >> arith } }
  apply select
qed

theorem mark_left: !f b k n a v x y.
  k * n = 4 ==> y + n <= 8 ==> x = 2 * y ==>
  mark_row f b k (2 * n) a x ==>
  mark_row f b (2 * k) n (lane_pairs 0 a v 0) y
proof
  intro
  apply mark_step_row "f" "b" "k" "n" "a" "lane_pairs 0 a v 0" "x" "y" { assumption } { assumption }
  intro
  have s "lane_at 0 (lane_pairs 0 a v 0) (y + i) 0 = MOD (lane_at 0 a (2 * (y + i)) 0 + lane_at 0 a (2 * (y + i) + 1) 0) 256"
  { apply pair_byte_left >> arith }
  have l "2 * (y + i) = x + 2 * i" { arith }
  have r "2 * (y + i) + 1 = x + (2 * i + 1)" { arith }
  rewrite [s, r]; rewrite [l]
qed

theorem mark_right: !f b k n a v x y.
  k * n = 4 ==> 8 <= y ==> y + n <= 16 ==> x + 16 = 2 * y ==>
  mark_row f b k (2 * n) v x ==>
  mark_row f b (2 * k) n (lane_pairs 0 a v 0) y
proof
  intro
  apply mark_step_row "f" "b" "k" "n" "v" "lane_pairs 0 a v 0" "x" "y" { assumption } { assumption }
  intro
  have s "lane_at 0 (lane_pairs 0 a v 0) (y + i) 0 = MOD (lane_at 0 v (2 * DIFF (y + i) 8) 0 + lane_at 0 v (2 * DIFF (y + i) 8 + 1) 0) 256"
  { apply pair_byte_right >> arith }
  have l "2 * DIFF (y + i) 8 = x + 2 * i" { diffs; arith }
  have r "2 * DIFF (y + i) 8 + 1 = x + (2 * i + 1)" { arith }
  rewrite [s, r]; rewrite [l]
qed

define mark_groups f b k s n v = !i. i < n ==>
  mark_row f (b + 8 * i) k s v (s * i);

theorem mark_groups_left: !f b k s n a v.
  k * s = 4 ==> s * n <= 8 ==>
  mark_groups f b k (2 * s) n a ==>
  mark_groups f b (2 * k) s n (lane_pairs 0 a v 0)
proof
  intro; unfold_at h3 [mark_groups_def]; unfold [mark_groups_def]; intro
  have r "s * i + s <= 8"
  { have t "s * (i + 1) <= s * n" { apply arith_le_mul; arith }
    have e "s * (i + 1) = s * i + s" { ring [] }; arith }
  apply mark_left "f" "b + 8 * i" "k" "s" "a" "v" "2 * s * i" "s * i"
  { assumption } { assumption } { ring [] } { apply h3; assumption }
qed

theorem mark_groups_both: !f b k s n a v.
  k * s = 4 ==> s * n = 8 ==>
  mark_groups f b k (2 * s) n a ==>
  mark_groups f (b + 8 * n) k (2 * s) n v ==>
  mark_groups f b (2 * k) s (2 * n) (lane_pairs 0 a v 0)
proof
  intro; unfold [mark_groups_def]; intro
  cases "i < n"
  { have left "mark_groups f b (2 * k) s n (lane_pairs 0 a v 0)"
    { apply mark_groups_left { assumption } { arith } { assumption } }
    unfold_at left [mark_groups_def]; apply h7; assumption }
  { unfold_at h4 [mark_groups_def]
    have r "8 <= s * i" { have t "s * n <= s * i" { apply arith_le_mul; arith }; arith }
    have t "s * i + s <= 16"
    { have upper "s * (i + 1) <= s * (2 * n)" { apply arith_le_mul; arith }
      have e "s * (i + 1) = s * i + s" { ring [] }
      have u "s * (2 * n) = 2 * (s * n)" { ring [] }; arith }
    have right "2 * s * DIFF i n + 16 = 2 * (s * i)"
    { have e "DIFF i n + n = i" { diffs; arith }
      have m "2 * s * DIFF i n + 2 * (s * n) = 2 * (s * (DIFF i n + n))" { ring [] }
      unfold_at m [e, h2]; arith }
    have b0 "b + 8 * i = b + 8 * n + 8 * DIFF i n" { diffs; arith }
    apply mark_right "f" "b + 8 * i" "k" "s" "a" "v" "2 * s * DIFF i n" "s * i"
    { assumption } { assumption } { assumption } { assumption } { rewrite [b0]; apply h4; diffs; arith } }
qed

theorem mark_lower: !k t f b w s n a v.
  k * s = 4 ==> s * n <= 8 ==> 2 * k = w ==> 2 * s = t ==>
  mark_groups f b k t n a ==> mark_groups f b w s n (lane_pairs 0 a v 0)
proof
  intro
  have step "mark_groups f b (2 * k) s n (lane_pairs 0 a v 0)"
  { apply mark_groups_left { assumption } { assumption } { rewrite [h4]; assumption } }
  unfold_at step [h3]; assumption
qed

theorem mark_full: !k t n c f b w s m a v.
  k * s = 4 ==> s * n = 8 ==> 2 * k = w ==> 2 * s = t ==> 2 * n = m ==> b + 8 * n = c ==>
  mark_groups f b k t n a ==> mark_groups f c k t n v ==>
  mark_groups f b w s m (lane_pairs 0 a v 0)
proof
  intro
  have step "mark_groups f b (2 * k) s (2 * n) (lane_pairs 0 a v 0)"
  { apply mark_groups_both { assumption } { assumption } { rewrite [h4]; assumption } { rewrite [h4, h6]; assumption } }
  unfold_at step [h3, h5]; assumption
qed

define mark_span (f:num -> num) b k v i =
  f (b + 8 * k) = f b + pow2 b * vlane k v i;

theorem mark_octet: !f b v i. mark_row f b 8 1 v i ==> mark_span f b 1 v i
proof
  intro; unfold_at h1 [mark_row_def]
  have a "marked f b (8 * 0) (8 * (0 + 1)) (lane_at 0 v (i + 0) 0)" { apply h1; arith }
  unfold_at a [marked_def]
  unfold [mark_span_def]; unfold_at h2 [lane_at_def, pow2_zero, add_zero]
  assumption
qed

theorem mark_span_pair: !f b k v i.
  mark_span f b k v (2 * i) ==> mark_span f (b + 8 * k) k v (2 * i + 1) ==>
  mark_span f b (2 * k) v i
proof
  intro; unfold_at h1 [mark_span_def]; unfold_at h2 [mark_span_def]; unfold [mark_span_def]
  have step "vlane (2 * k) v i = vlane k v (2 * i) + pow2 (8 * k) * vlane k v (2 * i + 1)"
  { apply lane_wide "k" "2 * k" "pow2 (8 * k)" >> arith }
  have add "b + 8 * (2 * k) = b + 8 * k + 8 * k" { arith }
  rewrite [add, h2, h1, table_power, step]; ring []
qed

theorem mark_gather: !s f v n.
  (!i. i < n ==> mark_row f (8 * i) 8 1 v i) ==>
  !i. pow2 s * (i + 1) <= n ==> mark_span f (8 * (pow2 s * i)) (pow2 s) v i
proof
  apply num_induct
  { intro; rewrite [pow2_zero]
    have b "1 * i = i" { arith }
    have u "1 * (i + 1) <= n" { have x "pow2 0 * (i + 1) <= n" { assumption }; unfold_at x [pow2_zero]; assumption }
    rewrite [b]; apply mark_octet; apply h1; arith }
  { intro
    have c "pow2 (SUC n) * (i + 1) <= n'" { assumption }
    unfold_at c [pow2_suc]
    have l "pow2 n * (2 * i + 1) <= n'"
    { have e "2 * pow2 n * (i + 1) = pow2 n * (2 * i + 1) + pow2 n" { ring [] }; arith }
    have r "pow2 n * (2 * i + 1 + 1) <= n'"
    { have e "2 * pow2 n * (i + 1) = pow2 n * (2 * i + 1 + 1)" { ring [] }; arith }
    have left "8 * (2 * pow2 n * i) = 8 * (pow2 n * (2 * i))" { ring [] }
    have right "8 * (2 * pow2 n * i) + 8 * pow2 n = 8 * (pow2 n * (2 * i + 1))" { ring [] }
    rewrite [pow2_suc]; apply mark_span_pair
    { rewrite [left]; apply h1 "f" "v" "n'" >> assumption }
    { rewrite [right]; apply h1 "f" "v" "n'" >> assumption } }
qed

theorem mark_result: !s f v n m.
  f 0 = 0 ==> pow2 s = n ==> 8 * n = m ==>
  (!i. i < n ==> mark_row f (8 * i) 8 1 v i) ==>
  lane_at s v 0 0 = f m
proof
  intro
  have d "mark_span f (8 * (pow2 s * 0)) (pow2 s) v 0"
  { apply mark_gather "s" "f" "v" "n" { assumption } { rewrite [h2]; arith } }
  unfold_at d [mark_span_def, h2]
  have z "8 * (n * 0) = 0" { arith }
  unfold_at h5 [z, arith_add_0l, h3, h1, pow2_zero]
  unfold [lane_at_def]; rewrite [h2]; arith
qed

theorem mark_vector: !f p w a b v.
  mark_steps f p ==> w = 9241421688590303745 ==> b + 16 <= 64 ==>
  (!i. i < 16 ==> lane_at 0 a i 0 = (if p (b + i) then 255 else 0)) ==>
  (!i. i < 16 ==> lane_at 0 v i 0 = BAND (lane_at 0 (lane_spread 3 w 0 0) i 0) (lane_at 0 a i 0)) ==>
  mark_groups f b 1 8 2 v
proof
  intro; unfold [mark_groups_def]; intro
  apply mark_filter "f" "p" "w" "a" "b + 8 * i" "b" "8 * i"
  { assumption } { assumption } { arith }
  { have choices "i = 0 \/ i = 1" { arith }; cases choices >> { simp [h7] } }
  { arith } { assumption } { assumption }
qed

theorem mark_read: !f p s n m v.
  mark_steps f p ==> pow2 s = n ==> 8 * n = m ==>
  mark_groups f 0 8 1 n v ==> lane_at s v 0 0 = f m
proof
  intro; unfold_at h1 [mark_steps_def]; cases h1
  apply mark_result "s" "f" "v" "n" "m" { assumption } { assumption } { assumption }
  intro; unfold_at h4 [mark_groups_def]
  have row "mark_row f (0 + 8 * i) 8 1 v (1 * i)" { apply h4; assumption }
  have z "1 * i = i" { arith }
  unfold_at row [arith_add_0l, z]; assumption
qed
